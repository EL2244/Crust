import MoulinCores.Witness.Wire.Controls

/-! # Controls: wires that are not tested, weights that are known ahead, and no pads

As in `Wire/Controls`, the oracles are fixed functions and each claim is an identity on one label. A zero blind takes its wire out of the test. -/
noncomputable section
namespace MoulinCores.Wire.Witness
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p} (g : (z : Table R) → z.Val) {C C' : Finset p.Party} {J : Job R} {ε : ℝ}

/-- What the coordinator computes after a Release on the view `v`. -/
def opened (C C' : Finset p.Party) (J : Job R) (a : Name) (v : View) : Vec 5 Fq :=
  unlocked (fun z => g (.hash z)) J.setting.crew {n | R.keeper J.setting.crew n ∉ C} a v
    (∑ j ∈ p.signers J.setting.crew \ C, sent g C C' J j (.release a v) + known C C' J (g (.hash (.weights a v))) (.release a v))
/-- The locks open on each view, true or false, on which the blinded wires are zero and the reported number passes. -/
theorem zero_wires (h : Fits C C' J ε) (a : Name) {v : View} (hb : Passes J v.mask) (z : ∀ t n, t ≠ .pass →
    (g (.secrets a v) t n).2 * R.wires (g (.hash (.weights a v))) J.fixed.lead v J.values 1 t = 0) : opened g C C' J a v = response C J v.chal := by
  obtain ⟨h1, h2, h3⟩ := sum_sent (g := g) h a v
  rw [opened, unlocked]
  generalize (∑ j ∈ p.signers J.setting.crew \ C, sent g C C' J j (.release a v) + known C C' J (g (.hash (.weights a v))) (.release a v) : Last R) = m
    at h1 h2 h3
  simp only [sum_added h, Prod.fst_sum, Prod.snd_sum, if_pos hb, add_zero] at h2 h3
  have k (t n) (ht : t ≠ .pass) : m.1 t n = keysOf g C' J a v n t := by rw [h1 t n ht, z t n ht, add_zero]
  have w (n) : wrapAt a v (R.keeper J.setting.crew n) (m.1 · n) = wrapAt a v (R.keeper J.setting.crew n) (keysOf g C' J a v n) := by
    simp only [wrapAt, k .top n (by simp), k .low n (by simp), k .mask n (by simp)]
  have w' (n) : (g (.hash (wrapAt a v (R.keeper J.setting.crew n) (m.1 · n))) : Fin (p.f + 1) → R.Λ .pass) =
      g (.hash (wrapAt a v (R.keeper J.setting.crew n) (keysOf g C' J a v n))) :=
    congrArg (fun x => (g (.hash (.wrap a v (R.keeper J.setting.crew n) x)) : Fin (p.f + 1) → R.Λ .pass)) (by injection w n)
  simp only [h3]
  refine sub_eq_of_eq_add (congrArg _ (sum_congr rfl fun n _ => Eq.symm ?_))
  refine congrArg (fun x => (g (.hash (.lock a v (R.keeper J.setting.crew n) x)) : Vec 5 Fq)) (funext fun t => ?_)
  by_cases ht : t = .pass
  · subst ht; rw [update_self, h2]
    exact sub_eq_of_eq_add (congrArg _ (congrFun (sum_congr rfl fun c _ => (w' c).symm) n))
  · rw [update_of_ne ht, k t n ht]
/-- The true view under a challenge. -/
def truth (J : Job R) (msg : Bytes) (c : Chal) (κ : Name) : View := { msg, top := J.fixed.arc, chal := c, low := J.low c, mask := J.masked c, kit := κ }
/-- One of two written numbers passes at each cell. -/
theorem some_passes (J : Job R) : ∃ D, Passes J D := by
  have v : ((prime / 2 : ℕ) : Fp).val = prime / 2 := ZMod.val_cast_of_lt (by decide)
  have lo : (31 : ℝ) ≤ 64 * (((prime / 2 : ℕ) : ℝ) / prime) ∧ 64 * (((prime / 2 : ℕ) : ℝ) / prime) ≤ 32 := by norm_num [prime]
  have a : firstCell p.k 0 + 31 ≤ firstCell p.k (prime / 2 : ℕ) ∧ firstCell p.k (prime / 2 : ℕ) ≤ firstCell p.k 0 + 32 := by
    simp only [firstCell, v, ZMod.val_zero, Nat.cast_zero, zero_div, zero_add, mul_add]
    exact ⟨by rw [← Int.ceil_add_ofNat]; exact Int.ceil_mono (by linarith [lo.1]), by rw [← Int.ceil_add_ofNat]; exact Int.ceil_mono (by linarith [lo.2])⟩
  by_cases b : Passes J 0
  exacts [⟨_, b⟩, ⟨(prime / 2 : ℕ), by simp only [Passes] at b ⊢; omega⟩]

/-- **With no test of `D`, the response shows whatever the true verdict is:** some reported number opens the locks. -/
theorem mask_unchecked (h : Fits C C' J ε) (a : Name) (msg c κ) (z : ∀ v n, (g (.secrets a v) .mask n).2 = 0) :
    ∃ D, opened g C C' J a { truth J msg c κ with mask := D } = response C J c := by
  obtain ⟨D, hD⟩ := some_passes J
  refine ⟨D, zero_wires g h a hD fun t n ht => ?_⟩
  have true' (t) (ht) := wires_true (J := J) (g (.hash (.weights a { truth J msg c κ with mask := D }))) (v := truth J msg c κ) ⟨rfl, rfl, rfl⟩ (t := t) ht
  cases t
  exacts [mul_eq_zero_of_right _ (true' .top ht), mul_eq_zero_of_right _ (true' .low ht), mul_eq_zero_of_left (z _ n) _, absurd rfl ht]
/-- **With no test of the top, a pass shows the response under each reported top.** -/
theorem top_unchecked (h : Fits C C' J ε) (a : Name) (msg c κ w) (z : ∀ v n, (g (.secrets a v) .top n).2 = 0) (hb : Passes J (J.masked c)) :
    opened g C C' J a { truth J msg c κ with top := w } = response C J c := by
  refine zero_wires g h a hb fun t n ht => ?_
  have true' (t) (ht) := wires_true (J := J) (g (.hash (.weights a { truth J msg c κ with top := w }))) (v := truth J msg c κ) ⟨rfl, rfl, rfl⟩ (t := t) ht
  cases t
  exacts [mul_eq_zero_of_left (z _ n) _, mul_eq_zero_of_right _ (true' .low ht), mul_eq_zero_of_right _ (true' .mask ht), absurd rfl ht]
/-- **With weights that do not read the view, a false low part passes.** The error reads the weights alone. -/
theorem known_weights (small : Fintype.card (R.Λ .low) < Fintype.card (Vec 6 Fq)) (χ : R.Weights) : ∃ δ : Vec 6 Fq, δ ≠ 0 ∧
    ∀ (g : (z : Table R) → z.Val) (C C' : Finset p.Party) (J : Job R) (a : Name) msg c κ, Fits C C' J ε → (∀ v, g (.hash (.weights a v)) = χ) →
      Passes J (J.masked c) → opened g C C' J a { truth J msg c κ with low := J.low c + δ } = response C J c := by
  obtain ⟨x, y, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x : Vec 6 Fq => ∑ i, R.weighLow χ i * R.upLow (x i)) small
  refine ⟨x - y, sub_ne_zero.2 ne, fun g C C' J a msg c κ h w hb => zero_wires g h a hb fun t n ht => mul_eq_zero_of_right _ ?_⟩
  have true' (t) (ht) := wires_true (J := J) χ (v := truth J msg c κ) ⟨rfl, rfl, rfl⟩ (t := t) ht
  rw [w]
  cases t
  case low =>
    change ∑ i, R.weighLow χ i * (J.values.low c i - R.upLow ((J.low c + (x - y)) i) * 1) = 0
    simp only [Sums.values_low, Pi.add_apply, Pi.sub_apply, map_add, map_sub, mul_one, sub_add_cancel_left, neg_sub, mul_sub, sum_sub_distrib, e, sub_self]
  case top => simpa only [Rings.wires, truth] using true' .top ht
  case mask => simpa only [Rings.wires, truth] using true' .mask ht
  case pass => exact absurd rfl ht
/-- **With no pads, a signer that is no keeper sends its own noise plus its weighted point of `c s₁` in the clear,** on each view and whatever the verdict is. -/
theorem no_pads (a : Name) (v : View) (z : g (.pads (.release a v)) = 0) {j : p.Party} (hj : ∀ n, R.keeper J.setting.crew n ≠ j) :
    (sent g C C' J j (.release a v)).2 = J.noise j + (R.weighted C' (p.signers J.setting.crew) j J.setting.holds J.values).shift v.chal := by
  simp only [sent, added, dif_neg (not_exists.2 hj), Prod.snd_zero, add_zero, inner, Label.gather, z, Pi.zero_apply, signed, neg_zero, ite_self, sum_const_zero]
  rfl

end MoulinCores.Wire.Witness
