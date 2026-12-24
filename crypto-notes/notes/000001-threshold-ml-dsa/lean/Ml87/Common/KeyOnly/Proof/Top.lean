import Ml87.Common.KeyOnly.Proof.Count
import Ml87.Common.KeyOnly.Statement
import Common.Hops.Statement.Boxes
import Ml87.Common.KeyOnly.Proof.Swap
import Common.Hops.Proof.BoxRedraw
import Common.Hops.Proof.BoxEnd
import Common.Hops.Proof.PassTop
import Common.Hops.Proof.PassOwn
import Common.Hops.Proof.LawVal
import Common.Hops.Proof.LawPlay
import Common.Hops.Proof.LawVia
-- A copy of `Common.KeyOnly.Proof.Top` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Programs that agree under each fixed oracle have the same chance under a lazy one -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Hop
open scoped ENNReal
theorem lazy_same {p : P Bool} {p' : P Prop} (h : ∀ g, fixed (V := fun _ => Out) g p true = fixed (V := fun _ => Out) g p' True) :
    (lazy (fun _ => unif Out) p (fun _ => none) true).toReal = Pr p' := by
  let _ : MeasurableSpace Out := ⊤
  have : DiscreteMeasurableSpace Out := ⟨fun _ => trivial⟩
  have e (q : PMF Bool) : avg q (fun b => if b = true then 1 else 0) = q true := by
    rw [← mean_ind_eq q true]; exact mean_congr _ fun b _ => by cases b <;> simp [ind]
  rw [Pr, Ladder.law_eq_lazy, ← e, ← Whole.avg_true, lazy_eq_integral, lazy_eq_integral]
  simp only [e, Whole.avg_true, h]
section Clash
end Clash

end Common.KeyOnly
