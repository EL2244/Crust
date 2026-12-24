import LowerBounds.Copies.Pooled.Proof
/-! # The pooled count: the theorems -/
namespace LowerBounds.Copies.Pooled

/-- Sure counts add up under one key. -/
theorem sure : Sure := sure_holds

/-- A cap on the key bounds the sum of the mean lone counts. -/
theorem mean : Mean := mean_holds

/-- So does a cap that fails with a small chance, up to a term for that chance. -/
theorem meanBut : MeanBut := meanBut_holds

end LowerBounds.Copies.Pooled
