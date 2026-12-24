import Sylvanite.Proof.Impl.NizkProjByte
import Sylvanite.Gen.NizkProj
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk
variable {q : ℕ} {z : zq.Zq}

theorem pj_q_facts (h : Zq.WF z q) : q % 2 = 1 ∧ q < 2 ^ 48 := by
  rcases h.ok with ⟨a, _, b⟩ | ⟨a, _, b⟩ <;> omega

theorem pj_zb_le (h : Zq.WF z q) {b : ℕ} (h2 : 2 ^ b ≤ q) : b < 48 :=
  (Nat.pow_lt_pow_iff_right (by decide)).1 (lt_of_le_of_lt h2 (pj_q_facts h).2)

theorem pj_half_spec (h : Zq.WF z q) (zb : U32) (h1 : 1 ≤ zb.val) (h2 : 2 ^ zb.val ≤ q) :
    (zb - 1#u32 : Result U32) ⦃ i => i.val = zb.val - 1 ∧ i.val < 64 ⦄ := by
  have := pj_zb_le h h2
  step as ⟨i, hi⟩
  omega

theorem pj_shl_spec (i : U32) (hi : i.val < 64) : (1#u64 <<< i : Result U64) ⦃ w => w.val = 2 ^ i.val ⦄ := by
  step as ⟨w, hw, _⟩
  rw [hw, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
  have : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
  rw [this]; exact Nat.pow_lt_pow_right (by decide) hi

@[step] theorem z_shift_spec (h : Zq.WF z q) (zb : U32) (v : Slice U64) {n f} (h1 : 1 ≤ zb.val) (h2 : 2 ^ zb.val ≤ q)
    (hv : IsVec q n v.val f) :
    nizk_proj.z_shift z zb v ⦃ o => IsVec q n o.val fun i => f i + 2 ^ (zb.val - 1) ⦄ := by
  unfold nizk_proj.z_shift
  step with pj_half_spec h zb h1 h2 as ⟨i, hi, hi'⟩
  step with pj_shl_spec i hi' as ⟨w, hw⟩
  rw [hi] at hw
  have hwq : w.val < q := by
    rw [hw]; exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega)) h2
  have hl := hv.len
  unfold nizk_proj.z_shift_loop
  apply loop.spec_decr_nat (fun (p : VecU × Usize) => n - p.2.val)
    (fun p => p.2.val ≤ n ∧ IsVec q p.2.val p.1.val fun i => f i + 2 ^ (zb.val - 1))
  · rintro ⟨o, j⟩ ⟨a1, a2⟩
    dsimp only at a1 a2 ⊢
    unfold nizk_proj.z_shift_loop.body
    dsimp only
    split
    · have hj : j.val < n := by scalar_tac
      step with idx_spec as ⟨x, hx⟩
      have bx : x.val < q := hx ▸ hv.bd _ (by omega)
      step with add_spec h as ⟨t, ht, ht'⟩
      have := a2.len
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, hj1]
      refine a2.psnoc ht ?_
      rw [ht', hw, hx, ← hv.val _ hj]; push_cast; rfl
    · simp only [WP.spec_ok]
      have : j.val = n := by scalar_tac
      exact this ▸ a2
  · exact ⟨Nat.zero_le _, IsVec.pnil _⟩

@[step] theorem z_unshift_spec (h : Zq.WF z q) (zb : U32) (u : Slice U64) {n f} (h1 : 1 ≤ zb.val) (h2 : 2 ^ zb.val ≤ q)
    (hu : IsVec q n u.val f) :
    nizk_proj.z_unshift z zb u ⦃ o => IsVec q n o.val fun i => f i - 2 ^ (zb.val - 1) ⦄ := by
  unfold nizk_proj.z_unshift
  step with pj_half_spec h zb h1 h2 as ⟨i, hi, hi'⟩
  step with pj_shl_spec i hi' as ⟨w, hw⟩
  rw [hi] at hw
  have hwq : w.val < q := by
    rw [hw]; exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega)) h2
  have hl := hu.len
  unfold nizk_proj.z_unshift_loop
  apply loop.spec_decr_nat (fun (p : VecU × Usize) => n - p.2.val)
    (fun p => p.2.val ≤ n ∧ IsVec q p.2.val p.1.val fun i => f i - 2 ^ (zb.val - 1))
  · rintro ⟨o, j⟩ ⟨a1, a2⟩
    dsimp only at a1 a2 ⊢
    unfold nizk_proj.z_unshift_loop.body
    dsimp only
    split
    · have hj : j.val < n := by scalar_tac
      step with idx_spec as ⟨x, hx⟩
      have bx : x.val < q := hx ▸ hu.bd _ (by omega)
      step with sub_spec h as ⟨t, ht, ht'⟩
      have := a2.len
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, hj1]
      refine a2.psnoc ht ?_
      rw [ht', hw, hx, ← hu.val _ hj]; push_cast; rfl
    · simp only [WP.spec_ok]
      have : j.val = n := by scalar_tac
      exact this ▸ a2
  · exact ⟨Nat.zero_le _, IsVec.pnil _⟩

/-- The centred lift of `u - H` lies in `[-H, H)` exactly when `u < 2H`, and is then `u - H`. -/
theorem pj_centre {u H : ℕ} (hq : q % 2 = 1) (hu : u < q) (hH : 2 * H ≤ q) :
    ((-(H : ℤ) ≤ ((u : ZMod q) - H).valMinAbs ∧ ((u : ZMod q) - H).valMinAbs < H) ↔ u < 2 * H) ∧
      (u < 2 * H → ((u : ZMod q) - H).valMinAbs = (u : ℤ) - H) := by
  have : NeZero q := ⟨by omega⟩
  have key : u < 2 * H → ((u : ZMod q) - H).valMinAbs = (u : ℤ) - H := fun h => by
    rw [ZMod.valMinAbs_spec]
    refine ⟨by push_cast; rfl, ?_⟩
    constructor <;> omega
  refine ⟨⟨fun ⟨a, b⟩ => ?_, fun h => by rw [key h]; omega⟩, key⟩
  have e : ((((u : ZMod q) - H).valMinAbs + H : ℤ) : ZMod q) = ((u : ℤ) : ZMod q) := by
    push_cast; ring
  rw [ZMod.intCast_eq_intCast_iff, Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at e
  omega

theorem pj_z_ok_loop (zb : U32) (u : Slice U64) (w : U64) (hz : zb.val < 64) (hw : w.val < 2 ^ 48)
    (hn : u.val.length ≤ 2 ^ 10) (hu : Bd (2 ^ 48) u.val) :
    nizk_proj.z_ok_loop zb u w 0#u64 0#u128 0#usize ⦃ hi s =>
      (hi.val = 0 ↔ ∀ j < u.val.length, u.val[j]!.val < 2 ^ zb.val) ∧
      (s.val : ℤ) = ∑ j ∈ range u.val.length, ((u.val[j]!.val : ℤ) - w.val) ^ 2 ∧ s.val < 2 ^ 120 ⦄ := by
  unfold nizk_proj.z_ok_loop
  apply loop.spec_decr_nat (fun (p : U64 × U128 × Usize) => u.val.length - p.2.2.val)
    (fun p => p.2.2.val ≤ u.val.length ∧ (p.1.val = 0 ↔ ∀ j < p.2.2.val, u.val[j]!.val < 2 ^ zb.val) ∧
      (p.2.1.val : ℤ) = ∑ j ∈ range p.2.2.val, ((u.val[j]!.val : ℤ) - w.val) ^ 2 ∧
      p.2.1.val ≤ p.2.2.val * 2 ^ 97)
  · rintro ⟨hi, s, j⟩ ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4 ⊢
    unfold nizk_proj.z_ok_loop.body
    dsimp only
    split
    · have hj : j.val < u.val.length := by scalar_tac
      step with idx_spec as ⟨v, hv⟩
      have bv : v.val < 2 ^ 48 := hv ▸ hu _ hj
      have m1 : v.val * v.val < 2 ^ 48 * 2 ^ 48 := Nat.mul_lt_mul'' bv bv
      have m2 : w.val * w.val < 2 ^ 48 * 2 ^ 48 := Nat.mul_lt_mul'' hw hw
      have m3 : v.val * w.val < 2 ^ 48 * 2 ^ 48 := Nat.mul_lt_mul'' bv hw
      have m4 : 2 * (v.val * w.val) ≤ v.val * v.val + w.val * w.val := by nlinarith [sq_nonneg ((v.val : ℤ) - w.val)]
      have c1 : (UScalar.cast .U128 v).val = v.val := by simp
      have c2 : (UScalar.cast .U128 w).val = w.val := by simp
      step as ⟨i2, hi2, _⟩
      step as ⟨h1, hh1, _⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      have e3 : i3.val = v.val := hi3 ▸ c1
      have e4 : i4.val = v.val := hi4 ▸ c1
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      have e6 : i6.val = w.val := hi6 ▸ c2
      have e7 : i7.val = w.val := hi7 ▸ c2
      step as ⟨i8, hi8⟩
      rw [e3, e4] at hi5; rw [e6, e7] at hi8
      step as ⟨i9, hi9⟩
      step as ⟨i10, hi10⟩
      have e10 : i10.val = v.val := hi10 ▸ c1
      step as ⟨i11, hi11⟩
      step as ⟨i12, hi12⟩
      have e12 : i12.val = w.val := hi12 ▸ c2
      have m5 : i11.val * i12.val = 2 * (v.val * w.val) := by rw [hi11, e10, e12]; ring
      step as ⟨i13, hi13⟩
      rw [m5] at hi13
      step as ⟨i14, hi14⟩
      have m6 : j.val * 2 ^ 97 ≤ 2 ^ 10 * 2 ^ 97 := Nat.mul_le_mul_right _ (by omega)
      step as ⟨s1, hs1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, ?_, by rw [hj1, Nat.succ_mul]; omega, by omega⟩
      · rw [hh1, UScalar.val_or, Nat.or_eq_zero_iff, a2, hi2, hj1, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_zero_iff_lt (by positivity), Nat.forall_lt_succ_right, hv]
      · rw [hj1, sum_range_succ, ← a3, ← hv, hs1]
        have : (i14.val : ℤ) = v.val * v.val + w.val * w.val - 2 * (v.val * w.val) := by
          rw [hi14, hi9, hi5, hi8, hi13, Nat.cast_sub m4]; push_cast; ring
        push_cast; rw [this]; ring
    · simp only [WP.spec_ok]
      have : j.val = u.val.length := by scalar_tac
      exact ⟨this ▸ a2, this ▸ a3, by omega⟩
  · simp

@[step] theorem nexceeds_spec (s b : U128) (hs : s.val < 2 ^ 120) :
    nizk_proj.exceeds s b ⦃ r => r.val = 0 ↔ s.val ≤ b.val ⦄ := by
  unfold nizk_proj.exceeds
  step as ⟨t, ht, _⟩
  have e : t.val = 2 ^ 120 := by rw [ht]; simp [U128.size, U128.numBits]
  have : ∃ c : U128, (if b > t then Result.ok t else Result.ok b) = Result.ok c ∧ c.val = min b.val (2 ^ 120) := by
    split
    · exact ⟨t, rfl, by scalar_tac⟩
    · exact ⟨b, rfl, by scalar_tac⟩
  obtain ⟨c, hc, hc'⟩ := this
  rw [hc, bind_tc_ok]
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5, _⟩
  step as ⟨i6, h6⟩
  step as ⟨r, hr⟩
  rw [hr, h6, UScalar.cast_val_eq, h5, Nat.shiftRight_eq_div_pow]
  simp only [UScalarTy.numBits]
  omega

theorem z_ok_spec (h : Zq.WF z q) (zb : U32) (zsq : U128) (u : Slice U64) {n f} (h1 : 1 ≤ zb.val) (h2 : 2 ^ zb.val ≤ q)
    (hn : n ≤ 2 ^ 10) (hu : IsVec q n u.val f) :
    nizk_proj.z_ok zb zsq u ⦃ b => (b = true ↔ ZOk zb.val zsq.val n fun i => f i - 2 ^ (zb.val - 1)) ∧
      (b = true → IsShift zb.val n u.val fun i => f i - 2 ^ (zb.val - 1)) ⦄ := by
  unfold nizk_proj.z_ok
  obtain ⟨hq, hq'⟩ := pj_q_facts h
  have hz := pj_zb_le h h2
  step with pj_half_spec h zb h1 h2 as ⟨i, hi, hi'⟩
  step with pj_shl_spec i hi' as ⟨w, hw⟩
  rw [hi] at hw
  have h2w : 2 * w.val = 2 ^ zb.val := by rw [hw, ← pow_succ']; congr 1; omega
  have hl := hu.len
  step with pj_z_ok_loop zb u w (by omega) (by omega) (by omega) (hu.bd.mono hq'.le) as ⟨a, s, ha, hs, hs'⟩
  step as ⟨x, hx⟩
  step as ⟨y, hy, _⟩
  step as ⟨b, hb⟩
  rw [hl] at ha hs
  have hf : ∀ j < n, f j - 2 ^ (zb.val - 1) = (u.val[j]!.val : ZMod q) - w.val := fun j hj => by
    rw [hw, ← hu.val j hj]; push_cast; rfl
  have hH : (2 : ℤ) ^ (zb.val - 1) = w.val := by rw [hw]; push_cast; rfl
  have hc := fun j (hj : j < n) => pj_centre hq (hu.bd j (hl ▸ hj)) (h2w ▸ h2 : 2 * w.val ≤ q)
  have hb' : b = true ↔ (∀ j < n, u.val[j]!.val < 2 * w.val) ∧ s.val ≤ zsq.val := by
    rw [hb, h2w, ← ha, ← hx, ← Nat.or_eq_zero_iff, ← UScalar.val_or, ← hy, decide_eq_true_eq]
    exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
  have hsum : (∀ j < n, u.val[j]!.val < 2 * w.val) →
      ∑ j ∈ range n, (f j - 2 ^ (zb.val - 1)).valMinAbs ^ 2 = (s.val : ℤ) := fun hr => by
    rw [hs]; exact sum_congr rfl fun j hj => by
      have hj := mem_range.1 hj
      rw [hf j hj, (hc j hj).2 (hr j hj)]
  refine ⟨?_, fun e => ?_⟩
  · rw [hb', ZOk, hH]
    have : (∀ j < n, -(w.val : ℤ) ≤ (f j - 2 ^ (zb.val - 1)).valMinAbs ∧
        (f j - 2 ^ (zb.val - 1)).valMinAbs < w.val) ↔ ∀ j < n, u.val[j]!.val < 2 * w.val :=
      forall₂_congr fun j hj => by rw [hf j hj]; exact (hc j hj).1
    rw [this]
    exact and_congr_right fun hr => by rw [hsum hr]; exact Nat.cast_le.symm
  · have hr := (hb'.1 e).1
    refine ⟨hl, fun j hj => h2w ▸ hr j (hl ▸ hj), fun j hj => ?_⟩
    rw [hf j hj, (hc j hj).2 (hr j hj), hH]; ring

end Sylvanite.Impl
