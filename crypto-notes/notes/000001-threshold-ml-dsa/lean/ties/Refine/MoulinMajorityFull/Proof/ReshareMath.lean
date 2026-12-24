import Refine.MoulinMajorityFull.Proof.Game.Field
import MoulinMajority.Proof.BytePack
open MoulinMajority.ResharingField
noncomputable section
namespace Refine.MoulinMajorityFull
open MoulinMajority MoulinMajority.Byte

theorem pack4_eq_iff (a b : Vals) : pack [(false, 16)] a = pack [(false, 16)] b ↔ ∀ i < 16, (a i).1 = (b i).1 := by
  have hs : Form.span [(false, 16)] = (16, 0) := by simp [Form.span, span]
  constructor
  · intro h i hi
    have e := pack_inj [(false, 16)] (cut (Form.span [(false, 16)]) a) (cut (Form.span [(false, 16)]) b)
      (by funext k; simp [cut]; constructor <;> intros <;> omega) (by funext k; simp [cut]; constructor <;> intros <;> omega) (by rw [pack_cut, pack_cut]; exact h)
    have := congrArg Prod.fst (congrFun e i)
    simpa [cut, hs, hi] using this
  · intro h
    exact pack_congr _ _ _ (fun i hi => h i (by simpa [hs] using hi)) (fun i hi => by simp [hs] at hi)

theorem pack8_eq_iff (a b : Vals) : pack [(true, 32)] a = pack [(true, 32)] b ↔ ∀ i < 32, (a i).2 = (b i).2 := by
  have hs : Form.span [(true, 32)] = (0, 32) := by simp [Form.span, span]
  constructor
  · intro h i hi
    have e := pack_inj [(true, 32)] (cut (Form.span [(true, 32)]) a) (cut (Form.span [(true, 32)]) b)
      (by funext k; simp [cut]; constructor <;> intros <;> omega) (by funext k; simp [cut]; constructor <;> intros <;> omega) (by rw [pack_cut, pack_cut]; exact h)
    have := congrArg Prod.snd (congrFun e i)
    simpa [cut, hs, hi] using this
  · intro h
    exact pack_congr _ _ _ (fun i hi => by simp [hs] at hi) (fun i hi => h i (by simpa [hs] using hi))

theorem wide_eq_iff (a b : Vals) : ResharingField.wide a = ResharingField.wide b ↔ (∀ i < 16, (a i).1 = (b i).1) ∧ ∀ i < 32, (a i).2 = (b i).2 := by
  simp only [ResharingField.wide, Prod.mk.injEq, valsP.symm.injective.eq_iff, valsq.symm.injective.eq_iff, funext_iff]
  exact and_congr ⟨fun h i hi => h ⟨i, hi⟩, fun h c => h c c.2⟩ ⟨fun h i hi => h ⟨i, hi⟩, fun h c => h c c.2⟩

end Refine.MoulinMajorityFull
