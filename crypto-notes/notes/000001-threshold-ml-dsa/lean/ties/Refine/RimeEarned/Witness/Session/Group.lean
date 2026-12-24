import Refine.RimeEarned.Witness.Plain.Desk
import Refine.RimeEarned.Witness.Outside
import Refine.RimeEarned.Proof.Rows
import Refine.RimeEarned.Proof.Group
import Refine.RimeEarned.Proof.Pack
import Refine.RimeEarned.Proof.FixedSet.Held
/-! # The group and its seventeen parties -/
noncomputable section
namespace Refine.RimeEarned.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Plain
open Refine.Mldsa (Poly AllRed rq vq IsMatrix)
set_option maxRecDepth 100000

def grp : Group := ⟨ten, Z 64, Z 64, .replicate _ (zero _), Z 2592, Z 64, 0, List.replicate 17 (zero _)⟩
def party (i : ℕ) : Signer := ⟨grp, i, Z 32, fun _ => [], fun _ => some ⟨0, 0⟩⟩
theorem toy_sized : Sized toy := ⟨fun _ => by simp [toy], fun _ _ _ _ _ h => by simp [toy] at h, fun _ => by simp [toy],
  fun _ _ => by simp [toy], fun _ _ => by simp [toy]⟩
theorem ten_mem : ten ∈ rows := List.getElem_mem _
theorem at_copies {T : Type} [Inhabited T] {n i : ℕ} (x : T) (h : i < n) : (List.replicate n x)[i]! = x := by simp [h]
theorem members_eq : ∀ l < 17, (grp.ρ.members 131071)[l]! = l + 1 ∧ l + 1 ∈ grp.ρ.members 131071 := by decide +kernel
theorem quorum : grp.ρ.Quorum 131071 := ⟨by decide +kernel, by decide +kernel⟩
variable [rime_earned.Ext]

/-! ## On the specification -/
theorem bare : Bare grp where
  toFair := fair
  gid := rfl
  A := rfl
  pk := rfl
  images _ h := at_copies _ h
  lenA := encA_length ten_mem (List.length_replicate ..)
  decA := decA_encA ten_mem ⟨List.length_replicate .., fun p _ => by
    have := ((rows_sizes _ ten_mem).grid (p % grp.ρ.nP)).1
    rw [at_zeros]; exact lt_of_lt_of_le (by norm_num) (Nat.mul_le_mul_left 16 this)⟩
  lenB := encB_length ten_mem (List.length_replicate ..)
  decB := decB_encB ten_mem ⟨List.length_replicate .., fun e h => by rw [List.eq_of_mem_replicate h]; decide⟩
theorem party_ok {l : ℕ} (hl : l < 17) : Party (party (l + 1)) 131071 := ⟨bare, quorum, (members_eq l hl).2, rfl⟩
theorem ask_short (k : ℕ) (hk : 3 ≤ k) : (ask grp k).length < 2 ^ 31 := by
  have l : grp.ρ.lenB ≤ 256 := (rows_sizes _ ten_mem).len.2
  have t : grp.ρ.T = 17 := rfl
  rw [ask_length]
  unfold body
  split <;> simp only [List.length_append, Z_length, five_length, bare.lenB, List.length_cons, List.length_nil] <;> omega
theorem reply_short (k : ℕ) : (reply grp k).length ≤ 2 ^ 32 - 1 := by
  have l : grp.ρ.lenA ≤ 2432 ∧ grp.ρ.lenB ≤ 256 := (rows_sizes _ ten_mem).len
  have := answer_length
  unfold reply rest
  split <;> simp only [List.length_append, Z_length, five_length, bare.lenA, bare.lenB, List.length_cons, List.length_nil] <;> omega

/-! ## In the code's types -/
omit [rime_earned.Ext] in section
def none32 : Poly := Array.repeat 256#usize 0#u32
theorem none32_at {j : ℕ} (h : j < 256) : none32.val[j]! = 0#u32 := by rw [none32, Array.repeat_val]; exact at_copies _ h
theorem copies_zero {n m : ℕ} (h : n ≤ m) : AllRed (List.replicate m none32) n ∧ vq (List.replicate m none32) n = zero n := by
  refine ⟨⟨by simpa, fun i hi j hj => ?_⟩, Vector.ext fun i hi => Vector.ext fun j hj => ?_⟩
  · rw [at_copies _ (by omega), none32_at hj]; decide
  · simp only [vq, rq, Vector.getElem_ofFn, Vector.getElem_replicate]; rw [at_copies _ (by omega), none32_at hj]; rfl
theorem holds_zero (n : ℕ) : Holds n (List.replicate n (Array.repeat 256#usize 0#i32)) 0 := ⟨by simp, fun p hp => by
  rw [at_copies _ (by omega), Array.repeat_val, at_copies (n := (256#usize).val) _ (Nat.mod_lt p (by norm_num) : p % 256 < 256)]; rfl⟩
end
/-- The group of zeros at a row, with n bytes of key and m images. -/
theorem zero_group (r : U8) {ρ : Row} (h : Row.find r.val = some ρ) {n m : ℕ} (hn : n = ρ.P.pkLen ∧ n ≤ 2592)
    (hm : m = if ρ.kind = .fixed then ρ.T else 0) :
    ∃ x, IsGroup x ⟨ρ, Z 64, Z 64, .replicate _ (zero _), Z n, Z 64, 0, List.replicate m (zero _)⟩ := by
  obtain ⟨r, -, hr⟩ := spec_imp_exists (find_spec r)
  obtain ⟨x, hx⟩ : ∃ x, IsRow x ρ := by
    rw [h] at hr
    cases hr with | some h => exact ⟨_, h⟩
  obtain ⟨l, -, el⟩ := spec_imp_exists (l1_spec hx)
  obtain ⟨k, -, ek⟩ := spec_imp_exists (k2_spec hx)
  have sk := hx.sizes.shape
  have sT := hx.sizes.T
  let a : mldsa.ring.Matrix := ⟨k, l, Array.repeat 8#usize (Array.repeat 7#usize none32)⟩
  have ha {P : Params} (e : P = ρ.P) : IsMatrix a (.replicate P.k (zero P.l)) := e ▸ ⟨ek, el, show ρ.k ≤ 8 by omega, show ρ.l ≤ 7 by omega, fun r => by
    simp only [a, Array.repeat_val, Fin.getElem_fin, Vector.getElem_replicate]
    rw [at_copies (n := (8#usize).val) _ (r.isLt.trans_le (show ρ.k ≤ 8 by omega)), Array.repeat_val]; exact copies_zero (show ρ.l ≤ 7 by omega)⟩
  have ln : (Z n).length ≤ Usize.max := big (by rw [Z_length]; omega)
  have e64 : bytes (toArray 64#usize (Z 64)).val = Z 64 := toArray_bytes (Z_length _)
  obtain ⟨o, -, k1, k2⟩ := spec_imp_exists (Mldsa.with_matrix_spec x.set (toSlice (Z n)) a (toArray 64#usize (Z 64)))
  obtain ⟨key, rfl⟩ := Option.isSome_iff_exists.1 (k1.2 (by
    rw [← bytes_length, toSlice_bytes ln, Z_length, hx.set]; exact ⟨hn.1, ek, el⟩))
  obtain ⟨s1, s2, s3⟩ := k2 key rfl
  replace s3 := s3 _ (ha hx.set)
  rw [toSlice_bytes ln, e64] at s3
  obtain ⟨w, g0, ew, e0⟩ := wide_returns hx
  obtain ⟨c, hc⟩ := coarse_returns hx
  obtain ⟨f, hf⟩ := fine_returns hx
  obtain ⟨p, hp⟩ := planes_returns hx
  obtain ⟨t, ht⟩ := tables_returns
  obtain ⟨d, hd⟩ := admit_returns hx
  obtain ⟨mv, hv, -⟩ := spec_imp_exists (moves_spec x.listed (hx.listed ▸ hx.sizes.pick.2.2.2.1))
  have v {T : Type} (y : T) : (vecOf (List.replicate ρ.k y)).val = List.replicate ρ.k y := vecOf_val (by simp; omega)
  have z : (Vector.replicate ρ.k (zero ρ.l)).map (intt ·[1]!) = zero ρ.k := by rw [Vector.map_replicate, zero_at, intt_O]
  obtain ⟨s, es⟩ := seal_exists ⟨x, toArray _ (Z 64), toArray _ (Z 64), a, vecOf (List.replicate ρ.k none32), toVec (Z n), toArray _ (Z 64),
    vecOf (List.replicate ρ.k (Array.repeat 256#usize 0#i32)), vecOf (List.replicate m (vecOf (List.replicate ρ.k none32))),
    key, g0, c, f, p, t, d, mv, 0#u64⟩ (show k.val ≤ 8 by omega) (show l.val ≤ 7 by omega)
    (by simp only [alloc.vec.Vec.length, v, List.length_replicate]; omega) (by simp only [alloc.vec.Vec.length, v, List.length_replicate]; omega)
  refine ⟨⟨x, toArray _ (Z 64), toArray _ (Z 64), a, vecOf (List.replicate ρ.k none32), toVec (Z n), toArray _ (Z 64),
    vecOf (List.replicate ρ.k (Array.repeat 256#usize 0#i32)), vecOf (List.replicate m (vecOf (List.replicate ρ.k none32))),
    key, g0, c, f, p, t, d, mv, s⟩, hx, ⟨e64, e64, toVec_bytes ln, e64⟩, ⟨ha rfl, ?_⟩, ⟨s1, s3.1, s2 ▸ ha rfl, s3.2.2⟩,
    ⟨?_, fun _ _ => by simp⟩, ⟨List.length_replicate.trans hm, ?_⟩, ⟨by rw [ew, bind_tc_ok, e0], hc, hf, ht, hd, hp, hv⟩, es⟩
  · simp only [alloc.vec.Vec.length, v]
    exact ⟨List.length_replicate, (copies_zero le_rfl).1, (copies_zero le_rfl).2.trans z.symm⟩
  · simp only [v]; exact holds_zero _
  · rw [vecOf_val (by rw [List.length_replicate, hm]; split <;> omega)]
    refine List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_replicate, alloc.vec.Vec.length, v]
    exact ⟨List.length_replicate, copies_zero le_rfl⟩
theorem group_exists : ∃ x, IsGroup x grp := zero_group 10#u8 rfl (by decide +kernel) rfl
theorem signer_fixed {φ} (C : Computes φ) {x} (h : IsGroup x grp) {l : ℕ} (hl : l < 17) : ∃ j y, IsSigner ⟨x, j, .Fixed y⟩ (party (l + 1)) := by
  let v := vecOf (List.replicate 15 (Array.repeat 256#usize 0#i32))
  have ev : v.val = List.replicate 15 (Array.repeat 256#usize 0#i32) := vecOf_val (by simp)
  obtain ⟨⟨k, e1⟩, s, e2⟩ := FixedSet.digests_return C h.row ⟨BitVec.ofNat _ (l + 1)⟩ (toArray _ (Z 32)) v.deref
    (by simp only [Slice.length, deref_val, ev, List.length_replicate]; norm_num)
  let y : fixed_set.recover.Piece := ⟨toArray _ (Z 32), v, k, s⟩
  have hy : Holds (ten.l + ten.k) y.x.val 0 := by
    show Holds 15 v.val 0
    rw [ev]; exact holds_zero _
  have kind : x.row.kind = .Fixed := by have : RimeEarned.kind x.row.kind = .fixed := h.row.kind; revert this; cases x.row.kind <;> simp [RimeEarned.kind]
  obtain ⟨ok1, ok2⟩ := FixedSet.sealed_piece (x := y) kind e1 e2
  refine ⟨⟨BitVec.ofNat _ (l + 1)⟩, y, h, ⟨Nat.mod_eq_of_lt (show l + 1 < 2 ^ 16 by omega), show 1 ≤ l + 1 by omega,
    show l + 1 < 1 + 17 by omega⟩, (spec_ok _).2 (toArray_bytes (Z_length _)), fun c => absurd rfl c, fun _ _ _ => ?_, ok1⟩
  rw [ok2]
  exact spec_bind (FixedSet.form_spec h.row y hy fun _ _ => by simp) fun f hf => (spec_ok _).2 hf
theorem signer_exists {φ} (C : Computes φ) {x} (h : IsGroup x grp) {l : ℕ} (hl : l < 17) : ∃ p, IsSigner p (party (l + 1)) :=
  let ⟨_, _, h⟩ := signer_fixed C h hl; ⟨_, h⟩
end Refine.RimeEarned.Witness
