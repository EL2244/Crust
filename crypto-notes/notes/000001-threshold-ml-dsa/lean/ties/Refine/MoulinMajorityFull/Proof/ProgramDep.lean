import Refine.MoulinMajorityFull.Proof.CircuitPath
noncomputable section
namespace Refine.MoulinMajorityFull.Prog
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
variable {m : Prog} {x v masks : Wv}

theorem lane_congr {b : By} {kept : List Moulin.Fp} {k i : ℕ} {ys ys' : Ys} (hb : ∀ e ∈ b.reads k, ∀ j ≤ e, ys j = ys' j) (hi : i < k) :
    b.lane kept ys i = b.lane kept ys' i := by
  cases b with
  | num s => rfl
  | kept s f => rfl
  | shown f => exact hb (f + k - 1) (by simp [By.reads]; omega) _ (by omega)

theorem count_showLess (x y : Wv) (o : Option Wv) (masks : Wv) (mk : Option (Bool × ℕ)) :
    (m.showLess x y o masks mk).1 = (m.count, m.count + masks.len) ∧ (m.showLess x y o masks mk).2.count = m.count + masks.len := by
  unfold Prog.showLess
  cases o <;> simp [Prog.claim, Prog.count, Prog.combine, Prog.lanes, Prog.node]
end Refine.MoulinMajorityFull.Prog
