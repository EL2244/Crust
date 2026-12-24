import SeedEngine.Specified.Statement.Carry
import SeedEngine.Specified.Proof.JoinCalls
import Common.Tools.StatDist
/-! The ideal world of the whole claim and the plain ideal world. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Common

theorem beneathKeeps : BeneathKeeps := fun _ _ _ _ _ T F _ _ _ opens Z _ _ _ _ h => Join.keeps_beneath T F opens Z h

theorem goalPlain (plain : FromPlain) : GoalPlain := fun E _ Y S _ T X hX M C z hs hm I F _ _ opens Z _ N p m h =>
  (abs_apply_sub_le _ _ True).trans (plain E Y S X hX M C z hs hm I _ _ _ N p m (Join.keeps_beneath T F opens Z h))

theorem layerPrice : LayerPrice := fun E _ Y X z h N p m => by
  have a : 0 ≤ Setting.bound X { N with hashes := N.hashes + p + N.steps } z.k z.link := by
    unfold Setting.bound Setting.Profile.perCall Setting.perLink; positivity
  have b : 0 ≤ E.readCost { N with hashes := N.hashes + p + N.steps } m z.δ z.apart := by
    unfold Setting.readCost; positivity
  have c : (0 : ℝ) ≤ N.salts * (p + N.salts) / Fintype.card Y.Fresh := by positivity
  simp only [layerCost, price]
  have e (x : ℝ) : 6 * x / (Fintype.card E.Dg : ℝ) = 2 * (3 * x / Fintype.card E.Dg) := by ring
  rw [e]
  linarith

theorem handsOn : HandsOn := fun _ _ _ _ _ _ _ _ _ _ => rfl

end SeedEngine.Specified.Proof
