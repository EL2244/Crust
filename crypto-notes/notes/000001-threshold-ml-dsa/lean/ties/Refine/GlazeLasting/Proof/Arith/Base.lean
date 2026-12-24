import Refine.GlazeLasting.Statement.Arith
import Refine.MoulinUnaided.Proof.Ring.Int192
import Rust.Std.Spec
/-! # Words, masks and the last step of each reduction -/
noncomputable section
namespace Refine.GlazeLasting.Arith.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open MoulinUnaided.Ring (big three lt64)

theorem limb_val : zq.LIMB.val = 44 := by simp [zq.LIMB]
theorem fold_val : zq.FOLD.val = 10239 := by simp [zq.FOLD]
@[step] theorem low_spec : zq.LOW ⦃ r => r.val = 2 ^ 44 - 1 ⦄ := by
  unfold zq.LOW; have := limb_val; step*; simp_all [U64.size, U64.numBits]
theorem wadd (a b : U64) : (core.num.U64.wrapping_add a b).val = (a.val + b.val) % 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem wsub (a b : U64) : (core.num.U64.wrapping_sub a b).val = (a.val + (2 ^ 64 - b.val)) % 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem wmul (a b : U64) : (core.num.U64.wrapping_mul a b).val = (a.val * b.val) % 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem wadd' (a b : U128) : (core.num.U128.wrapping_add a b).val = (a.val + b.val) % 2 ^ 128 := by simp [U128.size, U128.numBits]
theorem wmul' (a b : U128) : (core.num.U128.wrapping_mul a b).val = (a.val * b.val) % 2 ^ 128 := by simp [U128.size, U128.numBits]
theorem to64 {ty} (a : UScalar ty) : (UScalar.cast .U64 a).val = a.val % 2 ^ 64 := UScalar.cast_val_eq _ _
theorem to32 {ty} (a : UScalar ty) : (UScalar.cast .U32 a).val = a.val % 2 ^ 32 := UScalar.cast_val_eq _ _
theorem to8 {ty} (a : UScalar ty) : (UScalar.cast .U8 a).val = a.val % 2 ^ 8 := UScalar.cast_val_eq _ _
theorem to128 (a : U64) : (UScalar.cast .U128 a).val = a.val := by simp
theorem lt128 (a : U128) : a.val < 2 ^ 128 := by scalar_tac
theorem Q_val : Q = 2 ^ 132 - 10239 := rfl
/-- A choice under a mask of all ones or of zeros. -/
theorem pick {m : ℕ} (x y : ℕ) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (t : ℕ) (ht : t ≤ 1) (h : m = (2 ^ 64 - t) % 2 ^ 64) :
    x ^^^ (m &&& (x ^^^ y)) = if t = 1 then y else x := by
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · simp [h]
  · rw [h, show (2 ^ 64 - 1) % 2 ^ 64 = 2 ^ 64 - 1 by norm_num, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hx hy), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, if_pos rfl]
theorem isZ_make {a b c : U64} {n : ℕ} (ha : a.val < 2 ^ 44) (hb : b.val < 2 ^ 44) (hc : c.val < 2 ^ 44)
    (h : a.val + 2 ^ 44 * b.val + 2 ^ 88 * c.val = n % Q) : IsZ (Array.make 3#usize [a, b, c]) (n : ℕ) := by
  refine ⟨by simp; omega, ?_⟩
  rw [ZMod.val_natCast, ← h]; simp [limbs]
theorem IsZ.parts {x u} (h : IsZ x u) : ∃ a b c : U64, x = Array.make 3#usize [a, b, c] ∧ a.val < 2 ^ 44 ∧ b.val < 2 ^ 44 ∧ c.val < 2 ^ 44 ∧
    a.val + 2 ^ 44 * b.val + 2 ^ 88 * c.val = u.val ∧ u.val < 2 ^ 132 - 10239 := by
  obtain ⟨a, b, c, rfl⟩ := three x
  obtain ⟨h1, h2⟩ := h
  simp only [Array.make_val, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h1
  exact ⟨a, b, c, rfl, h1.1, h1.2.1, h1.2.2, by simpa [limbs] using h2, ZMod.val_lt u⟩

theorem get_set {α} [Inhabited α] (l : List α) (i j : ℕ) (x : α) (h : i < l.length) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  split
  · next c => subst c; simp [h]
  · next c => simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
theorem mod64 {a : ℕ} (h : a < 2 ^ 64) : a % 2 ^ 64 = a := Nat.mod_eq_of_lt h
theorem mod32 {a : ℕ} (h : a < 2 ^ 32) : a % 2 ^ 32 = a := Nat.mod_eq_of_lt h
theorem mod128 {a : ℕ} (h : a < 2 ^ 128) : a % 2 ^ 128 = a := Nat.mod_eq_of_lt h
theorem settle_nat {a b c A B C m : ℕ} (ha : a < 2 ^ 44) (hb : b < 2 ^ 44) (hc : c < 2 ^ 45) (h : a + 2 ^ 44 * b + 2 ^ 88 * c < 2 * (2 ^ 132 - 10239))
    (hA : A = (a + 10239) % 2 ^ 64) (hB : B = (b + A / 2 ^ 44) % 2 ^ 64) (hC : C = (c + B / 2 ^ 44) % 2 ^ 64) (hm : m = (2 ^ 64 - C / 2 ^ 44) % 2 ^ 64)
    {x y z : ℕ} (hx : x = a ^^^ (m &&& (a ^^^ A % 2 ^ 44))) (hy : y = b ^^^ (m &&& (b ^^^ B % 2 ^ 44))) (hz : z = c ^^^ (m &&& (c ^^^ C % 2 ^ 44))) :
    x < 2 ^ 44 ∧ y < 2 ^ 44 ∧ z < 2 ^ 44 ∧ x + 2 ^ 44 * y + 2 ^ 88 * z = (a + 2 ^ 44 * b + 2 ^ 88 * c) % Q := by
  have eA : A = a + 10239 := by omega
  have eB : B = b + A / 2 ^ 44 := by omega
  have eC : C = c + B / 2 ^ 44 := by omega
  have t : C / 2 ^ 44 ≤ 1 := by omega
  rw [pick _ _ (by omega) (by omega) _ t hm] at hx hy hz
  clear hA hB hC hm
  rw [Q_val]
  split_ifs at hx hy hz <;> omega
theorem settle_spec (a b c : U64) (ha : a.val < 2 ^ 44) (hb : b.val < 2 ^ 44) (hc : c.val < 2 ^ 45)
    (h : a.val + 2 ^ 44 * b.val + 2 ^ 88 * c.val < 2 * (2 ^ 132 - 10239)) :
    zq.settle (Array.make 3#usize [a, b, c]) ⦃ r => IsZ r (a.val + 2 ^ 44 * b.val + 2 ^ 88 * c.val : ℕ) ⦄ := by
  unfold zq.settle
  have := limb_val; have := fold_val
  step*
  simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst_vars
  have := settle_nat ha hb hc h rfl rfl rfl rfl (x := i13.val) (y := i20.val) (z := i27.val) ?_ ?_ ?_
  · exact isZ_make this.1 this.2.1 this.2.2.1 this.2.2.2
  all_goals simp only [UScalar.val_and, UScalar.val_xor, wadd, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, *]
theorem cast_eq {m n k l : ℕ} (h : m + k * (2 ^ 132 - 10239) = n + l * (2 ^ 132 - 10239)) : (m : ZQ) = (n : ZQ) := by
  have := congrArg (Nat.cast : ℕ → ZQ) h
  rw [← Q_val] at this
  simpa using this
theorem fold_nat {a b c b1 c1 a1 b2 c2 a2 b3 : ℕ} (ha : a < 2 ^ 126) (hb : b < 2 ^ 126) (hc : c < 2 ^ 126)
    (h1 : b1 = (b + a / 2 ^ 44) % 2 ^ 128) (h2 : c1 = (c + b1 / 2 ^ 44) % 2 ^ 128)
    (h3 : a1 = (a % 2 ^ 64 % 2 ^ 44 + c1 / 2 ^ 44 * 10239 % 2 ^ 128) % 2 ^ 128) (h4 : b2 = (b1 % 2 ^ 64 % 2 ^ 44 + a1 / 2 ^ 44) % 2 ^ 128)
    (h5 : c2 = (c1 % 2 ^ 64 % 2 ^ 44 + b2 / 2 ^ 44 % 2 ^ 64) % 2 ^ 64) (h6 : a2 = (a1 % 2 ^ 64 % 2 ^ 44 + c2 / 2 ^ 44 * 10239 % 2 ^ 64) % 2 ^ 64)
    (h7 : b3 = (b2 % 2 ^ 64 % 2 ^ 44 + a2 / 2 ^ 44) % 2 ^ 64) {x y z : ℕ} (hx : x = a2 % 2 ^ 44) (hy : y = b3 % 2 ^ 44)
    (hz : z = (c2 % 2 ^ 44 + b3 / 2 ^ 44) % 2 ^ 64) :
    x < 2 ^ 44 ∧ y < 2 ^ 44 ∧ z < 2 ^ 45 ∧ x + 2 ^ 44 * y + 2 ^ 88 * z < 2 * (2 ^ 132 - 10239) ∧
      ((x + 2 ^ 44 * y + 2 ^ 88 * z : ℕ) : ZQ) = (a + 2 ^ 44 * b + 2 ^ 88 * c : ℕ) := by
  have m (n : ℕ) : n % 2 ^ 64 % 2 ^ 44 = n % 2 ^ 44 := Nat.mod_mod_of_dvd _ (by norm_num)
  rw [m] at h3 h4 h5 h6 h7
  have s (n : ℕ) : n = 2 ^ 44 * (n / 2 ^ 44) + n % 2 ^ 44 ∧ n % 2 ^ 44 < 2 ^ 44 := ⟨(Nat.div_add_mod _ _).symm, Nat.mod_lt _ (by norm_num)⟩
  have sa := s a; have sb1 := s b1; have sc1 := s c1; have sa1 := s a1; have sb2 := s b2; have sc2 := s c2; have sa2 := s a2; have sb3 := s b3
  generalize a / 2 ^ 44 = qa, b1 / 2 ^ 44 = qb1, c1 / 2 ^ 44 = qc1, a1 / 2 ^ 44 = qa1, b2 / 2 ^ 44 = qb2, c2 / 2 ^ 44 = qc2, a2 / 2 ^ 44 = qa2,
    b3 / 2 ^ 44 = qb3, a % 2 ^ 44 = ra, b1 % 2 ^ 44 = rb1, c1 % 2 ^ 44 = rc1, a1 % 2 ^ 44 = ra1, b2 % 2 ^ 44 = rb2, c2 % 2 ^ 44 = rc2,
    a2 % 2 ^ 44 = ra2, b3 % 2 ^ 44 = rb3 at *
  rw [Nat.mod_eq_of_lt (by clear * - sa ha hb; omega)] at h1
  have p0 : qb1 < 2 ^ 83 := by clear * - sa sb1 ha hb h1; omega
  rw [Nat.mod_eq_of_lt (by clear * - p0 hc; omega)] at h2
  have p1 : qc1 < 2 ^ 83 := by clear * - p0 hc h2 sc1; omega
  rw [Nat.mod_eq_of_lt (a := qc1 * 10239) (by clear * - p1; omega), Nat.mod_eq_of_lt (by clear * - p1 sa; omega)] at h3
  have p2 : qa1 < 2 ^ 54 := by clear * - p1 sa h3 sa1; omega
  rw [Nat.mod_eq_of_lt (by clear * - p2 sb1; omega)] at h4
  have p3 : qb2 < 2 ^ 11 := by clear * - p2 sb1 h4 sb2; omega
  rw [Nat.mod_eq_of_lt (a := qb2) (by clear * - p3; omega), Nat.mod_eq_of_lt (by clear * - p3 sc1; omega)] at h5
  have p4 : qc2 ≤ 1 := by clear * - p3 sc1 h5 sc2; omega
  rw [Nat.mod_eq_of_lt (a := qc2 * 10239) (by clear * - p4; omega), Nat.mod_eq_of_lt (by clear * - p4 sa1; omega)] at h6
  have p5 : qa2 ≤ 1 := by clear * - p4 sa1 h6 sa2; omega
  rw [Nat.mod_eq_of_lt (by clear * - p5 sb2; omega)] at h7
  have p6 : qb3 ≤ 1 := by clear * - p5 sb2 h7 sb3; omega
  rw [Nat.mod_eq_of_lt (by clear * - p6 sc2; omega)] at hz
  refine ⟨hx ▸ sa2.2, hy ▸ sb3.2, by clear * - hz p6 sc2; omega, ?_, cast_eq (k := qc1 + qc2) (l := 0) ?_⟩
  · clear * - hx hy hz h5 h6 h7 p3 p4 sa1 sb2 sc1 sc2 sa2 sb3; omega
  · clear s m ha hb hc p0 p1 p2 p3 p4 p5 p6; omega
@[step] theorem fold_spec (a b c : U128) (ha : a.val < 2 ^ 126) (hb : b.val < 2 ^ 126) (hc : c.val < 2 ^ 126) :
    zq.fold a b c ⦃ r => IsZ r (a.val + 2 ^ 44 * b.val + 2 ^ 88 * c.val : ℕ) ⦄ := by
  unfold zq.fold
  have := limb_val; have := fold_val
  step*
  have := fold_nat ha hb hc rfl rfl rfl rfl rfl rfl rfl (x := i29.val) (y := i31.val) (z := i35.val) ?_ ?_ ?_
  · exact spec_mono (settle_spec _ _ _ this.1 this.2.1 this.2.2.1 this.2.2.2.1) fun r hr => this.2.2.2.2 ▸ hr
  all_goals simp only [UScalar.val_and, wadd, wadd', wmul, wmul', to64, to128, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, *]
end Refine.GlazeLasting.Arith.Own
