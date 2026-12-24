import Graupel.Proof.NoiseSlotCallRules
noncomputable section
namespace Graupel.Proof.Noise.Slots
open Graupel.Proof.Rows

variable [hF : Fact First]
theorem gives_liftSign {r x v} (hx : Has r x 14 1 1 v) : Gives r (liftSign x) fun c => ∃ y, Near 1 y v ∧
    ∀ z, y ^ 4 * (21 * y - 5 * y ^ 3) + (35 * y - 35 * y ^ 3) = 16 * z → Has r c 10 signFactor 4 z := by
  refine (gives_widen hx).bind fun e ⟨y, hy, he⟩ => (gives_mul he he le_rfl 0 _).bind fun e2 h2 =>
    (gives_mul h2 he le_rfl 0 _).bind fun e3 h3 => (gives_mul h2 h2 le_rfl 2 _).bind fun e4 h4 =>
    (gives_lincomb _ _ _ _ le_rfl).bind fun _ ha => (gives_rescale ha le_rfl 2).bind fun a ha =>
    (gives_lincomb _ _ _ _ le_rfl).bind fun _ hb => (gives_rescale hb le_rfl 2).bind fun b hb =>
    (gives_lincomb _ _ _ _ le_rfl).bind fun u hu =>
    (gives_mulSum _ _ _ _ _ _ le_rfl (by simp) (by simp [hu.factor])).bind fun c hc => .pure ⟨y, hy, fun z hz => ?_⟩
  have lift : r.val c = (16 : ZMod P4) • z := by
    simp [hc.val, h4.val, hu.val, hb.val, ha.val, he.val, h3.val, Algebra.smul_def, map_ofNat]
    linear_combination hz
  refine ((Has.self c).relabel (.of_eq ?_)).cast (by rw [hc.level, he.level]) ?_ rfl |>.power' hc.power
  · rw [lift, Units.val_mul, mul_smul, unitOf_coe (by norm_num), Nat.cast_ofNat]
  · simp [hc.factor, h4.factor, hb.factor, he.level, signFactor, div_eq_mul_inv, mul_comm]
theorem raised : Raised := fun r x σ hσ hx => (gives_liftSign hx).mono fun _ ⟨y, hy, h⟩ => h _ (funext fun s =>
  hF.out.2.1.2.2.1 (σ s.2) (y s) (hσ _) (by simpa [alike, whole] using near_iff.1 hy s))
end Graupel.Proof.Noise.Slots
