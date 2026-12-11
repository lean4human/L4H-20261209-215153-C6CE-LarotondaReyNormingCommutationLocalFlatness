-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.HilbertOperators.LarotondaReyNormingFlatnessRefutation

/-- The frozen target uses its own copy of the spectral-data structure.
The two record conversions preserve every field of the upstream claim. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.HilbertOperators.LarotondaReyNormingFlatnessRefutation.result
  intro n hn F hF V hV
  obtain ⟨hNorming, ⟨D, hD⟩, hFlat⟩ := h n hn F hF V hV
  let upstreamD : D5.S3.HilbertOperators.LarotondaReyNormingFlatnessRefutation.SpectralData n := {
    blocks := D.blocks
    positiveBlocks := D.positiveBlocks
    value := D.value
    projection := D.projection
    V := D.V
    distinct := D.distinct
    selfAdjointProjection := D.selfAdjointProjection
    idempotentProjection := D.idempotentProjection
    orthogonalProjection := D.orthogonalProjection
    nonzeroProjection := D.nonzeroProjection
    completeProjection := D.completeProjection
    decomposition := D.decomposition
    skewV := D.skewV
  }
  refine ⟨hNorming, ⟨upstreamD, hD⟩, ?_⟩
  intro E hE X hX hComm
  let localE : LarotondaReyFlatness.SpectralData n := {
    blocks := E.blocks
    positiveBlocks := E.positiveBlocks
    value := E.value
    projection := E.projection
    V := E.V
    distinct := E.distinct
    selfAdjointProjection := E.selfAdjointProjection
    idempotentProjection := E.idempotentProjection
    orthogonalProjection := E.orthogonalProjection
    nonzeroProjection := E.nonzeroProjection
    completeProjection := E.completeProjection
    decomposition := E.decomposition
    skewV := E.skewV
  }
  exact hFlat localE hE X hX hComm
