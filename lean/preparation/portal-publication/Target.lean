import Mathlib

open scoped BigOperators ComplexConjugate

/-- The real trace pairing used in the source to identify the dual of u(n). -/
def LarotondaReyFlatness.pairing {n : ℕ} (N Y : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  -((Matrix.trace (N * Y)).re)

/-- The four defining conditions of an Ad-invariant Finsler norm. -/
def LarotondaReyFlatness.IsAdInvariantFinsler {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ → ℝ) : Prop :=
  F 0 = 0 ∧
  (∀ Y, Y ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ) → 0 ≤ F Y) ∧
  (∀ Y, Y ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ) → (F Y = 0 ↔ Y = 0)) ∧
  (∀ Y Z, Y ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ) → Z ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ) → F (Y + Z) ≤ F Y + F Z) ∧
  (∀ (r : ℝ) Y, 0 ≤ r → Y ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ) → F (r • Y) = r * F Y) ∧
  (∀ (U Y), U ∈ Matrix.unitaryGroup (Fin n) ℂ → Y ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ) →
    F (U * Y * star U) = F Y)

/-- The dual norm from the source's trace-duality definition. -/
noncomputable def LarotondaReyFlatness.dualNorm {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ → ℝ) (N : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ Y : Matrix (Fin n) (Fin n) ℂ, Y ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ) ∧ F Y ≤ 1 ∧ r = LarotondaReyFlatness.pairing N Y}

/-- A matrix representing a unit norming functional of V. -/
def LarotondaReyFlatness.IsNorming {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ → ℝ) (V N : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  N ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ) ∧ LarotondaReyFlatness.dualNorm F N = 1 ∧ LarotondaReyFlatness.pairing N V = F V

/-- A finite spectral-block decomposition V = i Σ v_j P_j. -/
structure LarotondaReyFlatness.SpectralData (n : ℕ) where
  blocks : ℕ
  positiveBlocks : 0 < blocks
  value : Fin blocks → ℝ
  projection : Fin blocks → Matrix (Fin n) (Fin n) ℂ
  V : Matrix (Fin n) (Fin n) ℂ
  distinct : ∀ i j, i ≠ j → value i ≠ value j
  selfAdjointProjection : ∀ i, star (projection i) = projection i
  idempotentProjection : ∀ i, projection i * projection i = projection i
  orthogonalProjection : ∀ i j, i ≠ j → projection i * projection j = 0
  nonzeroProjection : ∀ i, projection i ≠ 0
  completeProjection : ∑ i, projection i = 1
  decomposition : V = (Complex.I : ℂ) • ∑ i, (value i : ℂ) • projection i
  skewV : V ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ)

/-- The source's codiagonal part X_C = Σ_{j ≠ k} P_j X P_k. -/
noncomputable def LarotondaReyFlatness.codiagonal {n : ℕ} (D : LarotondaReyFlatness.SpectralData n) (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ j, ∑ k, if D.value j ≠ D.value k then D.projection j * X * D.projection k else 0

/-- Problem 3.13: the commutation condition for every norming N implies local
flatness of the straight commutator line. The existential clauses record
availability of a spectral decomposition and a unit norming matrix in the
archived ambient formulation. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n →
    ∀ F : Matrix (Fin n) (Fin n) ℂ → ℝ, LarotondaReyFlatness.IsAdInvariantFinsler F →
    ∀ V : Matrix (Fin n) (Fin n) ℂ, V ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ) →
      (∃ N : Matrix (Fin n) (Fin n) ℂ, LarotondaReyFlatness.IsNorming F V N) ∧
      (∃ D : LarotondaReyFlatness.SpectralData n, D.V = V) ∧
      ∀ D : LarotondaReyFlatness.SpectralData n, D.V = V →
      ∀ X : Matrix (Fin n) (Fin n) ℂ, X ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ) →
        (∀ N : Matrix (Fin n) (Fin n) ℂ, LarotondaReyFlatness.IsNorming F V N →
          N * LarotondaReyFlatness.codiagonal D X = LarotondaReyFlatness.codiagonal D X * N) →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ s : ℝ, |s| < δ →
            F (V + s • (X * V - V * X)) = F V
