import Refine.SeedEngine.Proof.Fields.Basis
/-! # The image of E in K -/
noncomputable section
namespace Refine.SeedEngine.Proof.Rings
open Finset

/-- The images of z as numbers. -/
def zetaBits (m : ℕ) : ℕ :=
  if m = 2 then 340282366920938463481821351509772796212
  else if m = 4 then 109072482010700536132406102959689826492544623306035606801708502662509687062018
  else 75943680744703893282124042299791758150665353616622703944193536686388486239190

theorem genPow_root : ∀ m ∈ [2, 4, 8], genPow ((if m = 8 then 5 else 1) * ((2 ^ 256 - 1) / (2 ^ m - 1))) = zetaBits m := by
  decide +kernel

theorem Degree.mem {m : ℕ} (h : Degree m) : m ∈ [2, 4, 8] := by simpa [Degree] using h

theorem zeta_root_eq {m : ℕ} (h : Degree m) : zeta m = digits gen (zetaBits m) := by
  rw [zeta, ← digits_genPow, genPow_root m (Degree.mem h)]

theorem _root_.Refine.SeedEngine.Proof.zeta_eq : zeta 2 = digits gen 340282366920938463481821351509772796212 ∧
    zeta 4 = digits gen 109072482010700536132406102959689826492544623306035606801708502662509687062018 ∧
    zeta 8 = digits gen 75943680744703893282124042299791758150665353616622703944193536686388486239190 :=
  ⟨zeta_root_eq (.inl rfl), zeta_root_eq (.inr (.inl rfl)), zeta_root_eq (.inr (.inr rfl))⟩

/-- The sum of the powers of Z over the bits that are set in b, on numbers. -/
def valueAt (Z b : ℕ) : ℕ := overBits (fun acc t => Nat.xor (mulBits 256 modK acc Z) t) b 0

theorem digits_valueAt (Z b : ℕ) : digits gen (valueAt Z b) = digits (digits gen Z) b := by
  refine overBits_spec (fun k acc => digits gen acc = digits (digits gen Z) k) _ ?_ b 0 (by simp)
  intro k acc t ht p
  show digits gen (mulBits 256 modK acc Z ^^^ t) = _
  have e := digits_add (digits gen Z) (k := 1) (a := t) (by omega) k
  rw [pow_one, pow_one] at e
  rw [digits_xor, digits_mulBits digits_modK, e, p]
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  all_goals simp; ring

/-- The modulus of E, one bit for each term. -/
def modE (m : ℕ) : ℕ := lowTerms m + 2 ^ m * 1

theorem valueAt_root : ∀ m ∈ [2, 4, 8], valueAt (zetaBits m) (modE m) = 0 ∧ lowTerms m < 2 ^ m := by decide +kernel

theorem digits_modE {m : ℕ} (h : Degree m) : digits (zeta m) (modE m) = 0 := by
  rw [zeta_root_eq h, ← digits_valueAt, (valueAt_root m (Degree.mem h)).1, digits_zero]

theorem _root_.Refine.SeedEngine.Proof.zeta_root {m : ℕ} (h : Degree m) : zeta m ^ m = inE m (lowTerms m) := by
  have e := digits_modE h
  rw [modE, digits_add _ (valueAt_root m (Degree.mem h)).2, digits_one, mul_one, CharTwo.add_eq_zero] at e
  exact e.symm

/-- The product and the powers in E on numbers. -/
def mulE (m a b : ℕ) : ℕ := mulBits m (modE m) a b
def powE (m a e : ℕ) : ℕ := powBy (mulBits m (modE m)) a e

theorem inE_mulE {m : ℕ} (h : Degree m) (a b : ℕ) : inE m (mulE m a b) = inE m a * inE m b := digits_mulBits (digits_modE h) m a b
theorem inE_powE {m : ℕ} (h : Degree m) (a e : ℕ) : inE m (powE m a e) = inE m a ^ e := digits_powBits (digits_modE h) m a e

theorem table_E : ∀ m ∈ [2, 4, 8], ∀ a < 2 ^ m, red m (modE m) (2 * a) < 2 ^ m ∧ powE m a (2 ^ m) = a ∧
    powE m a (2 ^ m - 2) < 2 ^ m ∧ (a ≠ 0 → mulE m a (powE m a (2 ^ m - 2)) = 1) := by decide +kernel

theorem mulE_lt {m a : ℕ} (h : Degree m) (ha : a < 2 ^ m) (b : ℕ) : mulE m a b < 2 ^ m :=
  mulBits_lt (fun c hc => (table_E m (Degree.mem h) c hc).1) ha b

theorem inE_mul_inv {m a : ℕ} (h : Degree m) (ha : a < 2 ^ m) (h0 : a ≠ 0) : inE m a * inE m (powE m a (2 ^ m - 2)) = 1 := by
  rw [← inE_mulE h, (table_E m (Degree.mem h) a ha).2.2.2 h0, inE, digits_one]

theorem isUnit_inE {m a : ℕ} (h : Degree m) (ha : a < 2 ^ m) (h0 : a ≠ 0) : IsUnit (inE m a) :=
  IsUnit.of_mul_eq_one _ (inE_mul_inv h ha h0)

theorem _root_.Refine.SeedEngine.Proof.inE_inj {m a b : ℕ} (h : Degree m) (ha : a < 2 ^ m) (hb : b < 2 ^ m) (e : inE m a = inE m b) : a = b :=
  bits_inj (fun _ hc e => by_contra fun h0 => (isUnit_inE h hc h0).ne_zero e) ha hb e

theorem _root_.Refine.SeedEngine.Proof.coords_inE {m a : ℕ} (h : Degree m) (ha : a < 2 ^ m) : coords m (inE m a) = a := by
  have := Classical.epsilon_spec (p := fun c => c < 2 ^ m ∧ inE m c = inE m a) ⟨a, ha, rfl⟩
  exact inE_inj h this.1 ha this.2

theorem _root_.Refine.SeedEngine.Proof.pow_card_E {m a : ℕ} (h : Degree m) (ha : a < 2 ^ m) : inE m a ^ 2 ^ m = inE m a := by
  rw [← inE_powE h, (table_E m (Degree.mem h) a ha).2.1]

theorem inE_xor (m a b : ℕ) : inE m (a ^^^ b) = inE m a + inE m b := digits_xor _ a b

theorem inverse_inE {m a : ℕ} (h : Degree m) (ha : a < 2 ^ m) : ∃ c < 2 ^ m, Ring.inverse (inE m a) = inE m c := by
  by_cases h0 : a = 0
  · exact ⟨0, Nat.two_pow_pos m, by simp [h0, inE]⟩
  · refine ⟨_, (table_E m (Degree.mem h) a ha).2.2.1, ?_⟩
    rw [← Ring.inverse_mul_cancel_left (inE m a) (inE m (powE m a (2 ^ m - 2))) (isUnit_inE h ha h0), inE_mul_inv h ha h0, mul_one]

/-- Sums of powers of the image of z under the degree fix their bits. -/
theorem bits_of_sum {m : ℕ} (h : Degree m) {f g : ℕ → Bool}
    (e : ∑ c ∈ range m, ((f c).toNat : K) * zeta m ^ c = ∑ c ∈ range m, ((g c).toNat : K) * zeta m ^ c) : ∀ c < m, f c = g c := by
  have read (f : ℕ → Bool) : inE m (Nat.ofBits fun c : Fin m => f c) = ∑ c ∈ range m, ((f c).toNat : K) * zeta m ^ c := by
    rw [inE, digits_eq _ (Nat.ofBits_lt_two_pow _)]
    exact sum_congr rfl fun c hc => by rw [Nat.testBit_ofBits_lt _ _ (mem_range.1 hc)]
  have := inE_inj h (Nat.ofBits_lt_two_pow _) (Nat.ofBits_lt_two_pow _) ((read f).trans (e.trans (read g).symm))
  intro c hc
  have e := congrArg (·.testBit c) this
  simpa only [Nat.testBit_ofBits_lt _ _ hc] using e

end Refine.SeedEngine.Proof.Rings
