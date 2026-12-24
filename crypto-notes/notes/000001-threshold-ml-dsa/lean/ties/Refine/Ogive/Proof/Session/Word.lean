import Refine.Ogive.Proof.Session.Test
/-! # The word of a stage of three signers -/
noncomputable section
namespace Refine.Ogive.Sess
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
variable [X : ogive.Ext] {φ : Fns} {y : coordinator.Coordinator} {c : Coordinator} {x : session.Session} {s : Session}
open Finset (range)

omit X in
theorem stairs (n : ℕ) : 2 * ∑ j ∈ range n, (n - j) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ', Finset.sum_congr rfl fun j _ => Nat.add_sub_add_right n 1 j, Nat.mul_add, ih]
    simp only [Nat.sub_zero]; ring
omit X in
theorem room (ρ : Row) {n k : ℕ} (h : k < n) :
    2 * n * ρ.bits + (ρ.G + 1) * (∑ j ∈ range k, (n - j)) + (n - k) * (ρ.G + 1) ≤ ρ.replyBits n := by
  have e : (ρ.G + 1) * n * (n + 1) / 2 = (ρ.G + 1) * ∑ j ∈ range n, (n - j) := by
    rw [Nat.mul_assoc, ← stairs, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by decide)]
  have : ∑ j ∈ range (k + 1), (n - j) ≤ ∑ j ∈ range n, (n - j) := Finset.sum_le_sum_of_subset (Finset.range_mono h)
  rw [Finset.sum_range_succ] at this
  have := Nat.mul_le_mul_left (ρ.G + 1) this
  rw [Row.replyBits, e]
  nlinarith
omit X in
theorem reply_small {ρ : Row} (h : ρ ∈ rows) {n : ℕ} (hn : n ≤ 64) : ρ.replyBits n ≤ 2 ^ 20 := by
  obtain ⟨-, h1, h2, -⟩ := Row.G_le h
  have : (ρ.G + 1) * n * (n + 1) ≤ 129 * 64 * 65 := by gcongr <;> omega
  have : 2 * n * ρ.bits ≤ 2 * 64 * 7 := by gcongr
  unfold Row.replyBits; omega
omit X in
theorem spans (b : ℕ) {n k : ℕ} (h : k < n) : b * k + b ≤ n * b ∧ b * (n + k) + b ≤ 2 * n * b ∧ 2 * n * b = n * b + n * b := by
  refine ⟨by nlinarith, by nlinarith, by ring⟩
omit X in
theorem spans' (m : ℕ) {o G : ℕ} (h : o < G) : m * o + m ≤ m * (G + 1) ∧ m * G + m = m * (G + 1) := ⟨by nlinarith, by ring⟩
omit X in
theorem cast_usize {ty : UScalarTy} (v : UScalar ty) (h : v.val < 2 ^ 32) : (UScalar.cast .Usize v).val = v.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt ?_
  rcases System.Platform.numBits_eq with e | e <;> simp only [UScalarTy.numBits, e] <;> omega
/-- The entry that place p picks at place k, less its pad. -/
def term (r : List Bytes) (ρ : Row) (n p k : ℕ) : ℕ :=
  Session.entryOf r ρ n p k (Session.value r ρ n ((p + 1) % 3) k) ^^^ Session.entryOf r ρ n p k ρ.G
omit X in
theorem term_lt (r : List Bytes) (ρ : Row) {n p k : ℕ} (h : k < n) : term r ρ n p k < 2 ^ n := by
  have (a : ℕ) : Session.entryOf r ρ n p k a < 2 ^ n := by
    rw [Session.entryOf, Nat.shiftLeft_eq, show 2 ^ n = 2 ^ (n - k) * 2 ^ k by rw [← pow_add]; congr 1; omega]
    exact Nat.mul_lt_mul_of_pos_right (field_lt ..) (by positivity)
  exact Nat.xor_lt_two_pow (this _) (this _)
theorem word_inner {ρ : Row} (hρ : ρ ∈ rows) (replies : Slice (alloc.vec.Vec U8)) (n size width p a : Usize) (hn : n.val ≤ 64)
    (hr : Shaped replies 3 ((ρ.replyBits n.val + 7) / 8)) (hG : size.val = ρ.G) (hw : width.val = ρ.bits) (hp : p.val < 3)
    (leader holder : alloc.vec.Vec U8) (h1 : leader = replies.val[(p.val + 1) % 3]!) (h2 : holder = replies.val[(p.val + 2) % 3]!)
    (ha : a.val = 2 * n.val * ρ.bits) (w : U64) (lacked : pack.Bits) (hl : IsBits lacked (n.val * ρ.bits) []) :
    session.Session.word_loop0_loop0 ⟨0#usize, n⟩ replies n size width w p leader holder a lacked ⦃ w' b =>
      w'.val = (upTo n.val (term (owned replies.val) ρ n.val p.val)).foldl (· ^^^ ·) w.val ∧
      bytes b.bytes.val = pack ρ.bits (upTo n.val (Session.value (owned replies.val) ρ n.val ((p.val + 1) % 3))) ⦄ := by
  have := usize_big
  have sm := reply_small hρ hn
  obtain ⟨g0, g1, g2, -⟩ := Row.G_le hρ
  have eG : ρ.G = 2 ^ ρ.bits := rfl
  have l1 : leader.val.length = (ρ.replyBits n.val + 7) / 8 := h1 ▸ hr.2 _ (by omega)
  have l2 : holder.val.length = (ρ.replyBits n.val + 7) / 8 := h2 ▸ hr.2 _ (by omega)
  have b1 : bytes leader.val = (owned replies.val)[(p.val + 1) % 3]! := by rw [h1, owned_get _ (by rw [hr.1]; omega)]
  have b2 : bytes holder.val = (owned replies.val)[((p.val + 1) % 3 + 1) % 3]! := by
    rw [h2, owned_get _ (by rw [hr.1]; omega), show ((p.val + 1) % 3 + 1) % 3 = (p.val + 2) % 3 by omega]
  generalize hR : owned replies.val = R at *
  unfold session.Session.word_loop0_loop0
  refine index_loop _ (fun k (z : U64 × Usize × pack.Bits) => z.1.val = (upTo k (term R ρ n.val p.val)).foldl (· ^^^ ·) w.val ∧
    z.2.1.val = 2 * n.val * ρ.bits + (ρ.G + 1) * (∑ j ∈ range k, (n.val - j)) ∧
    IsBits z.2.2 (n.val * ρ.bits) ((upTo k (Session.value R ρ n.val ((p.val + 1) % 3))).flatMap (lowBits ρ.bits)))
    _ _ _ _ (by simp) ⟨rfl, by simpa using ha, hl⟩ ?_ ?_
  · rintro k it it' ⟨wd, fr, lk⟩ hk e ⟨e1, e2, e3⟩
    dsimp only at e1 e2 e3
    have rm := room ρ hk
    obtain ⟨m1, m2, m0⟩ := spans ρ.bits hk
    unfold session.Session.word_loop0_loop0.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (umul _ _ (ρ.bits * k.val) (by rw [hw]) (by omega)) fun i hi => ?_
    refine spec_bind (bits_at_spec _ i width (by omega) (by simp only [Slice.length, deref_val]; omega) (by omega)) fun i1 hi1 => ?_
    rw [deref_val, b1, hi, hw] at hi1
    have f1 := hi1 ▸ field_lt R[(p.val + 1) % 3]! (ρ.bits * k.val) ρ.bits
    have c2 : (UScalar.cast .U64 size).val = ρ.G := by rw [usize_cast_u64, hG]
    step as ⟨veiled, hv⟩
    step as ⟨i3, hi3⟩
    refine spec_bind (umul _ _ (ρ.bits * (n.val + k.val)) (by rw [hw, hi3]) (by omega)) fun i4 hi4 => ?_
    refine spec_bind (bits_at_spec _ i4 width (by omega) (by simp only [Slice.length, deref_val]; omega) (by omega)) fun i5 hi5 => ?_
    rw [deref_val, b2, hi4, hw] at hi5
    have f5 := hi5 ▸ field_lt R[((p.val + 1) % 3 + 1) % 3]! (ρ.bits * (n.val + k.val)) ρ.bits
    step as ⟨i6, hi6⟩
    have c7 : (UScalar.cast .Usize i6).val = i6.val := cast_usize _ (by omega)
    step as ⟨o, ho⟩
    have eo : o.val = Session.value R ρ n.val ((p.val + 1) % 3) k.val := by
      rw [ho, c7, hi6, hv, c2, hG, Session.value, subMod, ← hi1, ← hi5]
    have lo : o.val < ρ.G := by rw [ho, hG]; exact Nat.mod_lt _ (by omega)
    have ll : ((upTo k.val (Session.value R ρ n.val ((p.val + 1) % 3))).flatMap (lowBits ρ.bits)).length = ρ.bits * k.val := by
      simp [List.length_flatMap, upTo, Function.comp_def, Nat.mul_comm]
    refine spec_bind (put_spec e3 _ width (by omega) (by omega)) fun lk1 hlk => ?_
    rw [usize_cast_u64, hw, eo] at hlk
    obtain ⟨m3, m4⟩ := spans' (n.val - k.val) lo
    refine spec_bind (reply_spec hr p hp) fun v ⟨lv, ev⟩ => ?_
    step as ⟨i9, hi9⟩
    refine spec_bind (umul _ _ ((n.val - k.val) * o.val) (by rw [hi9]) (by omega)) fun i10 hi10 => ?_
    step as ⟨i11, hi11⟩
    step as ⟨i12, hi12⟩
    refine spec_bind (bits_at_spec _ i11 i12 (by omega) (by simp only [Slice.length, deref_val]; omega) (by omega)) fun row hrow => ?_
    refine spec_bind (reply_spec hr p hp) fun v1 ⟨lv1, ev1⟩ => ?_
    step as ⟨i13, hi13⟩
    refine spec_bind (umul _ _ ((n.val - k.val) * ρ.G) (by rw [hi13, hG]) (by omega)) fun i14 hi14 => ?_
    step as ⟨i15, hi15⟩
    step as ⟨i16, hi16⟩
    refine spec_bind (bits_at_spec _ i15 i16 (by omega) (by simp only [Slice.length, deref_val]; omega) (by omega)) fun pad hpad => ?_
    step as ⟨i19, hi19⟩
    step as ⟨i20, hi20⟩
    step as ⟨i21, hi21⟩
    refine spec_bind (umul _ _ ((n.val - k.val) * (ρ.G + 1)) (by rw [hi20, hi21, hG]) (by omega)) fun i22 hi22 => ?_
    step as ⟨f', hf'⟩
    have et : (row.val ^^^ pad.val) <<< k.val = term R ρ n.val p.val k.val := by
      rw [term, Session.entryOf, Session.entryOf, ← Nat.shiftLeft_xor_distrib, hrow, hpad, deref_val, deref_val, ev, ev1, hR, hi11, hi15,
        hi12, hi16, hi10, hi14, e2, eo]
    have lt := term_lt R ρ (p := p.val) hk
    have : 2 ^ n.val ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hn
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · rw [upTo_succ, List.foldl_concat, ← e1, ← et]
      have : i19.val = (row.val ^^^ pad.val) <<< k.val := by
        rw [hi19, UScalar.val_xor, et]; exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega)
      rw [← this]; simp
    · rw [Finset.sum_range_succ, hf', e2, hi22]; ring
    · rw [upTo_succ, List.flatMap_append, List.flatMap_singleton]; exact hlk
  · rintro it it' ⟨wd, fr, lk⟩ e ⟨e1, -, e3⟩
    unfold session.Session.word_loop0_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, e1, e3.full ?_⟩
    simp [List.length_flatMap, upTo, Function.comp_def]
end Refine.Ogive.Sess
