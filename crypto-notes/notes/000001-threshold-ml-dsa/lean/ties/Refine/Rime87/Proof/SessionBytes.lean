import Refine.Rime87.Proof.Wire
import Refine.Rime87.Proof.Lists
/-! # The byte strings of a session: lists of digests and packed cells -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Common Rime.Mldsa87.Encoding Rust

/-! ## Strings of one length in a row -/
section
variable {ι : Type} {m : ℕ}
theorem row_length (l : List ι) (f : ι → B m) : (l.flatMap fun j => (f j).bytes).length = m * l.length := by
  simpa [List.flatMap_map] using flatMap_bytes_length (l.map f)
theorem row_slot (l : List ι) (f : ι → B m) {k : ℕ} {j : ι} (h : l[k]? = some j) :
    ((l.flatMap fun j => (f j).bytes).drop (m * k)).take m = (f j).bytes := by
  have := drop_flatMap (l.map f) k
  rw [List.flatMap_map] at this
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [this, List.drop_eq_getElem_cons (by simpa using hk), List.flatMap_cons, List.take_left' (length_B _), List.getElem_map]
/-- Each string of the right length is such a row. -/
theorem row_of [DecidableEq ι] (l : List ι) (hl : l.Nodup) (y : Bytes) (hy : y.length = m * l.length) :
    (l.flatMap fun j => B.bytes (fix m (y.drop (m * l.idxOf j)))) = y := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [List.length_eq_zero_iff.1 (by simpa using hy : y.length = 0)]; simp [B.bytes]
  refine Eq.trans ?_ (flatMap_chunks y hy)
  rw [chunks, hy, Nat.mul_div_cancel_left _ hm, ← List.flatMap_map (fun j => fix m (y.drop (m * l.idxOf j))) B.bytes]
  congr 1
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  simp [hl.idxOf_getElem]
end
theorem members_eq {n : ℕ} (S : Finset (Fin n)) (d : Fin n → Dig) : members S (d ·) = (listOf S).flatMap fun j => (d j).bytes := by
  rw [members, listOf, ← flatMap_filter]
  congr 1; funext j; by_cases h : j ∈ S <;> simp [h]

/-! ## Cells at ten bits a value -/
theorem bits_one : bits 1 = 10 := by decide
theorem wrap_lt (x : ZMod (2 ^ bits 1)) : x.val < 2 ^ 10 := bits_one ▸ ZMod.val_lt x
@[simp] theorem wrapBytes_length (x : Wrap 1) : (wrapBytes x).length = 2560 := by simp [wrapBytes, bitPack_length, bits_one]
theorem field_shift (o : Stream) (a b m i : ℕ) : o.field a b (8 * m + i) = o.field (a + b * m) b i := by
  unfold Stream.field
  rw [show b * (8 * m + i) = b * i + 8 * (b * m) by ring, Nat.add_mul_div_left _ _ (by norm_num), Nat.add_mul_mod_self_left,
    show a + (b * i / 8 + b * m) = a + b * m + b * i / 8 by ring]
abbrev _root_.Rime.Mldsa87.Encoding.Stream.wrap (o : Stream) (t a : ℕ) : Wrap t := wrapAt o t a
theorem wrap_val (o : Stream) (a : ℕ) (i) : (o.wrap 1 a i).val = o.field a 10 i := by
  rw [Stream.wrap, wrapAt, ZMod.val_natCast, Nat.mod_eq_of_lt (field_lt ..), bits_one]
variable {K : ℕ}
theorem wraps_row (x : Fin K → Wrap 1) : wraps x = (List.finRange K).flatMap fun k => B.bytes (fix 2560 (wrapBytes (x k))) := by
  simp only [bytes_fix_self _ (wrapBytes_length _), wraps, List.ofFn_eq_map, List.flatMap_map]; rfl
@[simp] theorem wraps_length (x : Fin K → Wrap 1) : (wraps x).length = 2560 * K := by rw [wraps_row, row_length]; simp
theorem field_wraps (x : Fin K → Wrap 1) (k : Fin K) (i : Fin (8 * 256)) : (streamOf (wraps x)).field (2560 * k) 10 i = (x k i).val := by
  have e : ((wraps x).drop (2560 * k)).take 2560 = wrapBytes (x k) := by
    rw [wraps_row, row_slot _ _ (j := k) (by simp), bytes_fix_self _ (wrapBytes_length _)]
  rw [field_congr (o' := streamOf (wrapBytes (x k))) (a' := 0) (n := 256) (by norm_num) i.isLt fun p hp => by
    rw [← e]; simp [streamOf, List.getD_eq_getElem?_getD, show p < 2560 from hp]]
  exact field_bitPack (n := 256) (by norm_num) (fun i => (x k i).val) (fun i => wrap_lt _) i
/-- One packing of all values gives the cells of all attempts. -/
theorem bitPack_wraps (x : Fin K → Wrap 1) (f : ℕ → ℕ) (h : ∀ (k : Fin K) (i : Fin (8 * 256)), f (2048 * k + i) = (x k i).val)
    {n : ℕ} (hn : n = 8 * (256 * K)) : bitPack 10 (fun i : Fin n => f i) = wraps x := by
  subst hn
  rw [← bitPack_field (n := 256 * K) (b := 10) (by norm_num) (wraps x) (by rw [wraps_length]; ring)]
  congr 1; funext i
  have := i.isLt
  have e := h ⟨i / 2048, by omega⟩ ⟨i % 2048, by omega⟩
  rw [← field_wraps, Nat.div_add_mod] at e
  rw [e]; dsimp only
  conv_rhs => rw [show i.val = 8 * (256 * (i / 2048)) + i % 2048 by omega, field_shift]
  congr 1; ring
/-- Each string of the right length holds cells. -/
theorem wraps_of (y : Bytes) (hy : y.length = 2560 * K) : wraps (fun k : Fin K => (streamOf y).wrap 1 (2560 * k)) = y := by
  rw [← bitPack_wraps _ (fun i => (streamOf y).field 0 10 i) (fun k i => ?_) rfl]
  · exact bitPack_field (n := 256 * K) (by norm_num) y (by rw [hy]; ring)
  · rw [wrap_val, show 2048 * k.val + i.val = 8 * (256 * k) + i by ring, field_shift]; congr 1; ring
theorem wraps_inj {x y : Fin K → Wrap 1} (h : wraps x = wraps y) : x = y :=
  funext fun k => funext fun i => ZMod.val_injective _ (by rw [← field_wraps, h, field_wraps])
/-- The cells that a stream holds after its first 64 bytes. -/
theorem field_first (o : Stream) (k : Fin K) (i : Fin (8 * 256)) :
    (streamOf (o.cut 0 (64 + 2560 * K)).bytes).field (64 + 2560 * k) 10 i = (o.wrap 1 (64 + 256 * bits 1 * k) i).val := by
  rw [wrap_val, bits_one]
  refine field_congr (n := 256) (by norm_num) i.isLt fun p hp => ?_
  have : 2560 * (k.val + 1) ≤ 2560 * K := Nat.mul_le_mul_left _ k.isLt
  rw [streamOf, getD_B (o.cut 0 (64 + 2560 * K)) ⟨64 + 2560 * k + p, by omega⟩]; simp [Stream.cut]
theorem field_drop (y : Bytes) (a c b i : ℕ) : (streamOf (y.drop a)).field c b i = (streamOf y).field (a + c) b i := by
  simp [Stream.field, streamOf, List.getD_eq_getElem?_getD, add_assoc]
theorem field_take (y : Bytes) {b n i : ℕ} (hb : b ≤ 25) (hi : i < 8 * n) : (streamOf (y.take (b * n))).field 0 b i = (streamOf y).field 0 b i :=
  field_congr hb hi fun p hp => by simp [streamOf, List.getD_eq_getElem?_getD, hp]
end Rime.Mldsa87.MaskedForm.Tie
