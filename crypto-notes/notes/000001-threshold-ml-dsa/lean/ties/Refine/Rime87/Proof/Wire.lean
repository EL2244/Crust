import Refine.Rime87.Proof.Lists
import Refine.Rime87.Proof.PackMath
/-! # Strings of fixed lengths, lists of them and packed images -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Finset Common Rime.Mldsa87.Encoding Rust

@[simp] theorem length_B {n : ℕ} (x : B n) : x.bytes.length = n := by simp [B.bytes]
theorem getD_B {n : ℕ} (x : B n) (i : Fin n) : x.bytes.getD i 0 = x i := by
  simp [B.bytes, List.getD_eq_getElem?_getD]
@[simp] theorem fix_append {n : ℕ} (x : B n) (y : Bytes) : fix n (x.bytes ++ y) = x := by
  funext i; rw [fix, List.getD_append _ _ _ _ (by simp), getD_B]
@[simp] theorem fix_B {n : ℕ} (x : B n) : fix n x.bytes = x := by simpa using fix_append x []
theorem bytes_fix {n : ℕ} (b : Bytes) (h : n ≤ b.length) : B.bytes (fix n b) = b.take n := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  have : i < b.length := by simp at h1; omega
  simp [B.bytes, fix, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
theorem bytes_fix_self {n : ℕ} (b : Bytes) (h : b.length = n) : B.bytes (fix n b) = b := by
  rw [bytes_fix b h.ge, List.take_of_length_le h.le]
theorem fix_of_take {n m : ℕ} (b : Bytes) (h : n ≤ m) : fix n (b.take m) = fix n b := by
  funext i
  have : i.val < m := by omega
  simp [fix, List.getD_eq_getElem?_getD, this]
theorem fix_append_left {n : ℕ} (b c : Bytes) (h : n ≤ b.length) : fix n (b ++ c) = fix n b := by
  funext i; rw [fix, fix, List.getD_append _ _ _ _ (by omega)]
theorem inj_B {n : ℕ} {x y : B n} : x.bytes = y.bytes ↔ x = y :=
  ⟨fun h => by rw [← fix_B x, h, fix_B], fun h => by rw [h]⟩
theorem fix_eq_iff {n : ℕ} {b : Bytes} (h : b.length = n) (x : B n) : fix n b = x ↔ b = x.bytes :=
  ⟨fun e => by rw [← e, bytes_fix_self b h], fun e => by rw [e, fix_B]⟩
theorem bytes_fixed {n : ℕ} (l : List Aeneas.Std.U8) (h : l.length = n) : B.bytes (fixed n l) = bytes l := ofFn_fixed n l h

/-! ## Lists of strings -/
/-- The whole runs of m bytes. -/
def chunks (m : ℕ) (b : Bytes) : List (B m) := (List.range (b.length / m)).map fun k => fix m (b.drop (m * k))
theorem chunks_length (m : ℕ) (b : Bytes) : (chunks m b).length = b.length / m := by simp [chunks]
theorem flatMap_bytes_length {m : ℕ} (l : List (B m)) : (l.flatMap B.bytes).length = m * l.length := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.flatMap_cons, List.length_append, length_B, ih, List.length_cons]; ring
theorem chunks_get {m : ℕ} (b : Bytes) (k : ℕ) (h : k < b.length / m) : (chunks m b)[k]? = some (fix m (b.drop (m * k))) := by
  simp [chunks, h]
theorem chunks_cons {m : ℕ} (hm : 0 < m) (b : Bytes) (h : m ≤ b.length) : chunks m b = fix m b :: chunks m (b.drop m) := by
  have e : b.length / m = (b.length - m) / m + 1 := by rw [← Nat.add_div_right _ hm, Nat.sub_add_cancel h]
  simp only [chunks, List.length_drop, e, List.range_succ_eq_map, List.map_cons, List.map_map, mul_zero, List.drop_zero]
  congr 1; apply List.map_congr_left; intro k _
  simp only [Function.comp, List.drop_drop, Nat.succ_eq_add_one]; congr 2; ring
theorem chunks_flatMap {m : ℕ} (hm : 0 < m) (l : List (B m)) : chunks m (l.flatMap B.bytes) = l := by
  induction l with
  | nil => simp [chunks]
  | cons x l ih =>
    rw [List.flatMap_cons, chunks_cons hm _ (by simp), fix_append, List.drop_left' (by simp), ih]
theorem flatMap_chunks {m n : ℕ} (b : Bytes) (h : b.length = m * n) : (chunks m b).flatMap B.bytes = b := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : b = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    simp [this, chunks]
  induction n generalizing b with
  | zero => have : b = [] := List.eq_nil_of_length_eq_zero (by simpa using h); simp [this, chunks]
  | succ n ih =>
    have hl : m ≤ b.length := by rw [h]; nlinarith
    rw [chunks_cons hm b hl, List.flatMap_cons, ih (b.drop m) (by rw [List.length_drop, h]; ring_nf; omega),
      bytes_fix b hl, List.take_append_drop]
theorem keys_eq (b : Bytes) : Rime.keys b = chunks 32 b := by
  unfold Rime.keys chunks
  apply List.map_congr_left; intro k _; funext i
  simp [fix, List.getD_eq_getElem?_getD]
theorem drop_flatMap {m : ℕ} (l : List (B m)) (k : ℕ) : (l.flatMap B.bytes).drop (m * k) = (l.drop k).flatMap B.bytes := by
  induction l generalizing k with
  | nil => simp
  | cons x l ih =>
    cases k with
    | zero => simp
    | succ k => rw [List.flatMap_cons, mul_add, mul_one, add_comm, ← List.drop_drop, List.drop_left' (by simp), ih, List.drop_succ_cons]

/-! ## Numbers -/
@[simp] theorem length_le16 (x : ℕ) : (le16 x).length = 2 := rfl
theorem le16_eq (x : ℕ) : le16 x = Rust.le 2 x := by simp [le16, Rust.le, List.range_succ]
theorem le64_eq (x : ℕ) : le64 x = Rust.le 8 x := rfl

/-! ## Images at 23 bits a value -/
@[simp] theorem wide_length (x : Wide) : (wide x).length = 5888 := by simp [wide, bitPack_length]
theorem wide_val (o : Stream) (a : ℕ) (i) : (o.wide a i).val = o.field a 23 i := Nat.mod_eq_of_lt (field_lt o a 23 i)
theorem wide_congr {o o' : Stream} {a a' : ℕ} (h : ∀ p < 5888, o (a + p) = o' (a' + p)) : o.wide a = o'.wide a' :=
  funext fun i => Fin.ext (by rw [wide_val, wide_val]; exact field_congr (n := 256) (by norm_num) i.isLt h)
theorem wide_drop (b : Bytes) (a c : ℕ) : (streamOf (b.drop a)).wide c = (streamOf b).wide (a + c) :=
  wide_congr fun p _ => by simp [streamOf, List.getD_eq_getElem?_getD, add_assoc]
theorem wide_front (x : Wide) (z : Bytes) : (streamOf (wide x ++ z)).wide 0 = x := by
  rw [wide_congr (o' := streamOf (wide x)) (a' := 0) fun p hp => by
    simp only [streamOf, zero_add]; rw [List.getD_append _ _ _ _ (by simpa using hp)]]
  funext i; apply Fin.ext; rw [wide_val]
  exact field_bitPack (n := 256) (by norm_num) (fun i => (x i).val) (fun i => (x i).isLt) i
theorem wide_streamOf (x : Wide) (y z : Bytes) : (streamOf (y ++ wide x ++ z)).wide y.length = x := by
  have := wide_drop (y ++ wide x ++ z) y.length 0
  rw [add_zero] at this
  rw [← this, List.append_assoc, List.drop_left, wide_front]
theorem wide_read (b : Bytes) (a : ℕ) (h : a + 5888 ≤ b.length) : wide ((streamOf b).wide a) = (b.drop a).take 5888 := by
  have hl : ((b.drop a).take 5888).length = 23 * 256 := by simp; omega
  rw [← bitPack_field (n := 256) (by norm_num) _ hl, wide]
  congr 1; funext i; rw [wide_val]
  refine field_congr (n := 256) (by norm_num) i.isLt fun p hp => ?_
  simp [streamOf, List.getD_eq_getElem?_getD, show p < 5888 from hp]
theorem wide_inj {x y : Wide} (h : wide x = wide y) : x = y := by
  have := wide_front x []; rw [h, wide_front] at this; exact this.symm
theorem xorBytes_length (x y : Bytes) : (xorBytes x y).length = min x.length y.length := by simp [xorBytes]
theorem xorBytes_getD {x y : Bytes} (h : x.length = y.length) (p : ℕ) :
    ((xorBytes x y).getD p 0).val = (x.getD p 0).val ^^^ (y.getD p 0).val := by
  by_cases hp : p < x.length
  · have hq : p < y.length := h ▸ hp
    have : (x[p].val ^^^ y[p].val) < 256 := Nat.xor_lt_two_pow (n := 8) x[p].isLt y[p].isLt
    simp [xorBytes, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hq,
      Fin.ofNat, Nat.mod_eq_of_lt this]
  · have hq : ¬ p < y.length := h ▸ hp
    simp [xorBytes, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_none (not_lt.1 hp),
      List.getElem?_eq_none (not_lt.1 hq)]
/-- A xor of the bytes is a xor of the values. -/
theorem wide_xor (x y : Wide) : wide (Wide.xor x y) = xorBytes (wide x) (wide y) := by
  have hl : (xorBytes (wide x) (wide y)).length = 5888 := by simp [xorBytes_length]
  have := wide_read (xorBytes (wide x) (wide y)) 0 (by omega)
  rw [List.drop_zero, List.take_of_length_le hl.le] at this
  rw [← this]; refine congrArg wide (funext fun i => Fin.ext ?_)
  have ex := congrArg (fun v : Wide => (v i).val) (wide_front x []); have ey := congrArg (fun v : Wide => (v i).val) (wide_front y [])
  simp only [List.append_nil, wide_val] at ex ey
  rw [wide_val]; show (x i).val ^^^ (y i).val = _
  rw [← ex, ← ey]
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < 23
  · rw [Nat.testBit_xor, field_bit _ _ _ _ (by norm_num) hj, field_bit _ _ _ _ (by norm_num) hj, field_bit _ _ _ _ (by norm_num) hj,
      streamOf, streamOf, streamOf, xorBytes_getD (by simp), Nat.testBit_xor]
  · rw [Nat.testBit_xor, high_bit (field_lt ..) hj, high_bit (field_lt ..) hj, high_bit (field_lt ..) hj]; rfl
theorem xorBytes_append {a b c d : Bytes} (h : a.length = c.length) : xorBytes (a ++ b) (c ++ d) = xorBytes a c ++ xorBytes b d := by
  simp [xorBytes, List.zipWith_append h]
theorem bytes_xor {n : ℕ} (x y : B n) : (xor x y).bytes = xorBytes x.bytes y.bytes := by
  apply List.ext_getElem (by simp [xorBytes_length])
  intro i h1 h2
  have : (x ⟨i, by simpa using h1⟩).val ^^^ (y ⟨i, by simpa using h1⟩).val < 256 := Nat.xor_lt_two_pow (n := 8) (x _).isLt (y _).isLt
  apply Fin.ext
  simp [B.bytes, xorBytes, Rime.xor, Fin.ofNat, Nat.mod_eq_of_lt this]
theorem flatMap_zipWith {m : ℕ} (x y : List (B m)) :
    (List.zipWith xor x y).flatMap B.bytes = xorBytes (x.flatMap B.bytes) (y.flatMap B.bytes) := by
  induction x generalizing y with
  | nil => simp [xorBytes]
  | cons a x ih =>
    cases y with
    | nil => simp [xorBytes]
    | cons c y => simp only [List.zipWith_cons_cons, List.flatMap_cons, ih, bytes_xor]; rw [xorBytes_append (by simp)]
theorem flat_hide (x : List Key) {n : ℕ} (pad : Fin n → Key) (_h : x.length ≤ n) :
    flat (List.zipWith xor x (List.ofFn pad)) = xorBytes (flat x) (flat (List.ofFn pad)) := flatMap_zipWith _ _
theorem xorBytes_twice : ∀ x y : Bytes, x.length ≤ y.length → xorBytes (xorBytes x y) y = x
  | [], _, _ => rfl
  | a :: x, b :: y, h => by
    have := xorBytes_twice x y (by simpa using h)
    simp only [xorBytes, List.zipWith_cons_cons] at this ⊢
    rw [this]; congr 1; apply Fin.ext
    have h2 : a.val ^^^ b.val < 256 := Nat.xor_lt_two_pow (n := 8) a.2 b.2
    simp [Fin.ofNat, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt a.2]
theorem xorBytes_take (x y : Bytes) : xorBytes x (y.take x.length) = xorBytes x y := by
  apply List.ext_getElem <;> simp [xorBytes]
theorem xorBytes_comm (x y : Bytes) : xorBytes x y = xorBytes y x := by
  unfold xorBytes; rw [List.zipWith_comm]; simp only [Nat.xor_comm]
theorem keys_flat (l : List Key) : keys (flat l) = l := (keys_eq _).trans (chunks_flatMap (by decide) l)
theorem flat_length (l : List Key) : (flat l).length = 32 * l.length := flatMap_bytes_length l
theorem digs_length (l : List Dig) : (digs l).length = 64 * l.length := flatMap_bytes_length l
theorem read_of (v : Vec 8 Fq) : Wide.read (Wide.of v) = some v := by
  have h (i) : (Wide.of v i).val = (v i).val := Nat.mod_eq_of_lt ((ZMod.val_lt _).trans (by decide))
  rw [Wide.read, if_pos fun i => h i ▸ ZMod.val_lt _]; congr 1; funext i; simp [h]
theorem of_read {x : Wide} {v : Vec 8 Fq} (h : Wide.read x = some v) : Wide.of v = x := by
  unfold Wide.read at h
  split at h
  · rename_i hx
    cases h; funext i; apply Fin.ext
    simp [Wide.of, ZMod.val_natCast, Nat.mod_eq_of_lt (hx i)]
  · cases h
/-- The first bytes of a stream. -/
theorem cut_take (o : Stream) {m n : ℕ} (h : m ≤ n) : (o.cut 0 n).bytes.take m = (o.cut 0 m).bytes :=
  List.ext_getElem (by simp [h]) fun k _ _ => by simp [B.bytes, Stream.cut]
theorem cut_drop (o : Stream) (a m n : ℕ) : (o.cut a (m + n)).bytes.drop m = (o.cut (a + m) n).bytes :=
  List.ext_getElem (by simp) fun k _ _ => by simp [B.bytes, Stream.cut, add_assoc]
theorem cut_add (o : Stream) (a m n : ℕ) : (o.cut a (m + n)).bytes = (o.cut a m).bytes ++ (o.cut (a + m) n).bytes := by
  rw [← cut_drop, ← List.take_append_drop m (o.cut a (m + n)).bytes]
  congr 1
  · exact List.ext_getElem (by simp) fun k _ _ => by simp [B.bytes, Stream.cut]
  · simp
theorem wide_cut (o : Stream) (a : ℕ) : wide (o.wide a) = (o.cut a 5888).bytes := by
  have hl := length_B (o.cut a 5888)
  have := wide_read (o.cut a 5888).bytes 0 (by omega)
  rw [List.drop_zero, List.take_of_length_le hl.le] at this
  refine Eq.trans (congrArg wide ?_) this
  refine wide_congr fun p hp => ?_
  rw [zero_add, streamOf]; exact (getD_B (o.cut a 5888) ⟨p, hp⟩).symm
/-- A stream read as a head and images. -/
theorem cut_images (o : Stream) (a : ℕ) : ∀ m : ℕ,
    (List.ofFn fun k : Fin m => o.wide (a + 5888 * k)).flatMap wide = (o.cut a (5888 * m)).bytes
  | 0 => by simp [B.bytes]
  | m + 1 => by
    rw [List.ofFn_succ', List.concat_eq_append, List.flatMap_append, Nat.mul_succ, cut_add]
    simp only [Fin.val_castSucc, Fin.val_last, cut_images o a m, List.flatMap_cons, List.flatMap_nil, List.append_nil, wide_cut]
/-- A stream read as keys. -/
theorem cut_keys (o : Stream) : ∀ m : ℕ, flat (List.ofFn fun k : Fin m => o.cut (32 * k) 32) = (o.cut 0 (32 * m)).bytes
  | 0 => by simp [B.bytes, flat]
  | m + 1 => by
    have := cut_keys o m
    rw [List.ofFn_succ', List.concat_eq_append, flat, List.flatMap_append, Nat.mul_succ, cut_add]
    simp only [Fin.val_castSucc, Fin.val_last, flat] at this ⊢
    simp [this]
theorem flatMap_wide_length (l : List Wide) : (l.flatMap wide).length = 5888 * l.length := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.flatMap_cons, List.length_append, wide_length, ih, List.length_cons]; ring
theorem flatMap_wide_xor (x y : List Wide) :
    (List.zipWith Wide.xor x y).flatMap wide = xorBytes (x.flatMap wide) (y.flatMap wide) := by
  induction x generalizing y with
  | nil => simp [xorBytes]
  | cons a x ih =>
    cases y with
    | nil => simp [xorBytes]
    | cons c y => simp only [List.zipWith_cons_cons, List.flatMap_cons, ih, wide_xor]; rw [xorBytes_append (by simp)]
theorem drop_flatMap_wide (l : List Wide) (k : ℕ) : (l.flatMap wide).drop (5888 * k) = (l.drop k).flatMap wide := by
  induction l generalizing k with
  | nil => simp
  | cons x l ih =>
    cases k with
    | zero => simp
    | succ k => rw [List.flatMap_cons, mul_add, mul_one, add_comm, ← List.drop_drop, List.drop_left' (by simp), ih, List.drop_succ_cons]
end Rime.Mldsa87.MaskedForm.Tie
