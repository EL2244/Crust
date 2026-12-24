import Mathlib.Tactic
import Sylvanite.Proof.Impl.FpMont
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {L : Usize} {p : ℕ} {c : fp.FpCtx L} {a b : fp.Fp L} {x y : ZMod p}

theorem POk.neZero {n : ℕ} (h : POk n p) : NeZero p := ⟨by have := h.gt; omega⟩

theorem cast_inj_of_lt {u v : ℕ} (hu : u < p) (hv : v < p) (h : (u : ZMod p) = v) : u = v := by
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at this

theorem Fp.Rep.lv_iff (hc : FpCtx.WF c p) (ha : Fp.Rep p a x) (hb : Fp.Rep p b y) :
    lv a.v = lv b.v ↔ x = y := by
  constructor
  · intro h
    exact hc.mont.ok.cancel _ (ha.eq.symm.trans (h ▸ hb.eq))
  · rintro rfl
    exact cast_inj_of_lt ha.lt hb.lt (ha.eq.trans hb.eq.symm)

/-- csub with limbs P of value p maps a value below 2p to one below p with the same residue. The specs that follow give
the field operations of a context. -/
theorem csub_mod {P : Array U32 L} (hP : Norm P) (he : lv P = p) (v : Array U32 L) (hv : Norm v)
    (h : lv v < 2 * p) : fp.csub P v ⦃ r => Norm r ∧ lv r < p ∧ (lv r : ZMod p) = lv v ⦄ := by
  subst he
  apply WP.spec_mono (fp_csub_spec P v hP hv h)
  rintro r ⟨h1, h2, h3⟩
  exact ⟨h1, h2, by rw [h3]; simp⟩

@[step] theorem fp_zero_spec (hc : FpCtx.WF c p) : c.zero ⦃ r => Fp.Rep p r 0 ⦄ := by
  have := hc.mont.ok.gt
  unfold fp.FpCtx.zero
  simp only [WP.spec_ok]
  exact ⟨norm_zero, by rw [lv_zero]; omega, by rw [lv_zero]; simp⟩

@[step] theorem fp_add_spec (hc : FpCtx.WF c p) (ha : Fp.Rep p a x) (hb : Fp.Rep p b y) :
    c.add a b ⦃ r => Fp.Rep p r (x + y) ⦄ := by
  unfold fp.FpCtx.add
  have := hc.mont.ok.lt; have := ha.lt; have := hb.lt
  step with add_limbs_spec a.v b.v ha.norm hb.norm (by omega) as ⟨s, h1, h2⟩
  step with csub_mod hc.mont.norm hc.mont.eq s h1 (by omega) as ⟨r, r1, r2, r3⟩
  exact ⟨r1, r2, by rw [r3, h2, Nat.cast_add, ha.eq, hb.eq]; ring⟩

@[step] theorem fp_neg_spec (hc : FpCtx.WF c p) (ha : Fp.Rep p a x) :
    c.neg a ⦃ r => Fp.Rep p r (-x) ⦄ := by
  unfold fp.FpCtx.neg
  have := hc.mont.ok.gt; have := ha.lt; have e := hc.mont.eq
  step with sub_borrow_spec c.p a.v hc.mont.norm ha.norm as ⟨d, k, h1, h2, h3⟩
  rw [if_neg (by omega)] at h2
  rw [h2, zero_mul, add_zero, e] at h3
  step with csub_mod hc.mont.norm hc.mont.eq d h1 (by omega) as ⟨r, r1, r2, r3⟩
  refine ⟨r1, r2, ?_⟩
  have := congrArg (Nat.cast : ℕ → ZMod p) h3
  rw [Nat.cast_add, ha.eq, ZMod.natCast_self] at this
  rw [r3]; linear_combination this

@[step] theorem fp_mul_spec (hc : FpCtx.WF c p) (ha : Fp.Rep p a x) (hb : Fp.Rep p b y) :
    c.mul a b ⦃ r => Fp.Rep p r (x * y) ⦄ := by
  unfold fp.FpCtx.mul
  step with mont_spec hc.mont a.v b.v ha.norm hb.norm hb.lt as ⟨r, r1, r2, r3⟩
  refine ⟨r1, r2, hc.mont.ok.cancel (29 * L.val) ?_⟩
  rw [r3, ha.eq, hb.eq]; ring

@[step] theorem fp_sqr_spec (hc : FpCtx.WF c p) (ha : Fp.Rep p a x) :
    c.sqr a ⦃ r => Fp.Rep p r (x ^ 2) ⦄ := by
  unfold fp.FpCtx.sqr
  rw [sq]; exact fp_mul_spec hc ha ha

@[step] theorem fp_select_spec (bit : U64) (h : bit.val ≤ 1) :
    c.select bit a b ⦃ r => r = if bit.val = 1 then a else b ⦄ := by
  unfold fp.FpCtx.select
  step as ⟨i, hi⟩
  have e : i.val = bit.val := by
    rw [hi, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  step with fp_pick_spec i a.v b.v (by omega) as ⟨r, hr⟩
  rw [hr, e]; split_ifs <;> rfl

@[step] theorem fp_eq_spec (hc : FpCtx.WF c p) (ha : Fp.Rep p a x) (hb : Fp.Rep p b y) :
    c.eq a b ⦃ r => r.val = if x = y then 1 else 0 ⦄ := by
  unfold fp.FpCtx.eq
  step with sub_borrow_spec a.v b.v ha.norm hb.norm as ⟨d, k, h1, h2, h3⟩
  step with sub_borrow_spec b.v a.v hb.norm ha.norm as ⟨d', k', h1', h2', h3'⟩
  have hk : k.val + k'.val ≤ 1 ∧ (k.val + k'.val = 0 ↔ lv a.v = lv b.v) := by
    split_ifs at h2 h2' <;> omega
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by decide)]
  have := ha.lv_iff hc hb
  split_ifs with h
  · have := hk.2.2 (this.2 h); omega
  · have : ¬ (k.val + k'.val = 0) := fun e => h (this.1 (hk.2.1 e))
    omega

@[step] theorem fp_is_zero_spec (hc : FpCtx.WF c p) (ha : Fp.Rep p a x) :
    c.is_zero a ⦃ r => r.val = if x = 0 then 1 else 0 ⦄ := by
  unfold fp.FpCtx.is_zero
  step with fp_zero_spec hc as ⟨z, hz⟩
  exact fp_eq_spec hc ha hz

theorem fp_unit_spec (h : 0 < L.val) :
    fp.mul_add (Array.repeat L 0#u32) 1#u64 1#u64 ⦃ r => Norm r ∧ lv r = 1 ⦄ := by
  have : 1 < 2 ^ (29 * L.val) := Nat.one_lt_two_pow (by omega)
  apply WP.spec_mono (mul_add_spec _ 1#u64 1#u64 norm_zero (by simp) (by simp) (by simpa [lv_zero]))
  rintro r ⟨h1, h2⟩
  exact ⟨h1, by simpa [lv_zero] using h2⟩

@[step] theorem fp_plain_spec (hc : FpCtx.WF c p) (ha : Fp.Rep p a x) :
    c.plain a ⦃ r => Norm r ∧ lv r = x.val ⦄ := by
  unfold fp.FpCtx.plain
  have := hc.mont.ok.lo; have := hc.mont.ok.gt; have := hc.mont.ok.neZero
  step with fp_unit_spec (L := L) (by omega) as ⟨u, u1, u2⟩
  apply WP.spec_mono (mont_spec hc.mont a.v u ha.norm u1 (by omega))
  rintro r ⟨r1, r2, r3⟩
  refine ⟨r1, ?_⟩
  have : (lv r : ZMod p) = x := hc.mont.ok.cancel (29 * L.val) (by rw [r3, u2, ha.eq]; simp)
  rw [← this, ZMod.val_cast_of_lt r2]

/-- Multiplying plain limbs by the constant r gives the Montgomery form. -/
theorem to_mont (hc : FpCtx.WF c p) (v : Array U32 L) (hv : Norm v) :
    fp.mont c.p c.ninv v c.r.v ⦃ r => Fp.Rep p { v := r } (lv v) ⦄ := by
  apply WP.spec_mono (mont_spec hc.mont v c.r.v hv hc.r.norm hc.r.lt)
  rintro r ⟨r1, r2, r3⟩
  exact ⟨r1, r2, hc.mont.ok.cancel (29 * L.val) (by rw [r3, hc.r.eq]; ring)⟩

end Sylvanite.Impl
