import Rime.Mldsa87.Proof.Bound.NumCert
namespace Rime.Mldsa87.Num
theorem table_passes : ∀ e ∈ table, e.Passes := by decide +kernel
theorem numbers : Numbers := fun e h => (table_passes e h).holds
end Rime.Mldsa87.Num
