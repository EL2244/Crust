import Refine.SeedEngine.Statement.Plan
import Refine.SeedEngine.Proof.Wire
import Refine.SeedEngine.Proof.Fields
import Refine.SeedEngine.Proof.Fq.Base
import Refine.SeedEngine.Proof.Small.Field
/-! # Byte forms are canonical, and sums can be formed on them -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Codes
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof
open Common (Bytes)

theorem le_number (b : Bytes) : le b.length (number b) = b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number b) / 256 = number b by omega, ih]
    congr 1
    exact Fin.ext (by simp [Fin.ofNat])
theorem split_succ (w c n : ℕ) : split w (c + 1) n = n % 2 ^ w :: split w c (n / 2 ^ w) := by
  simp only [split, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero, pow_zero, Nat.div_one, List.cons.injEq, true_and]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one, pow_add, Nat.div_div_eq_div_mul, Nat.mul_comm]
theorem ofDigits_split (w c : ℕ) {n : ℕ} (h : n < 2 ^ (w * c)) : Nat.ofDigits (2 ^ w) (split w c n) = n := by
  induction c generalizing n with
  | zero => simp [split] at h ⊢; omega
  | succ c ih =>
    rw [split_succ, Nat.ofDigits_cons, ih, Nat.mod_add_div]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), ← pow_add]
    exact h
theorem split_ofDigits {w : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < 2 ^ w) : split w l.length (Nat.ofDigits (2 ^ w) l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := h x (by simp)
    rw [List.length_cons, split_succ, Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hx, Nat.zero_add, ih fun y hy => h y (by simp [hy])]
theorem split_lt (w c n : ℕ) : ∀ x ∈ split w c n, x < 2 ^ w := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact Nat.mod_lt _ (Nat.two_pow_pos w)
@[simp] theorem split_length (w c n : ℕ) : (split w c n).length = c := by simp [split]
@[simp] theorem pack_length (w : ℕ) (l : List ℕ) : (pack w l).length = (l.length * w + 7) / 8 := by simp [pack]
theorem unpack_some {w c b l} (h : unpack w c b = some l) :
    b.length = (c * w + 7) / 8 ∧ l.length = c ∧ (∀ x ∈ l, x < 2 ^ w) ∧ pack w l = b := by
  unfold unpack at h
  split at h
  · rename_i e
    cases h
    exact ⟨e.1, by simp, split_lt _ _ _, by rw [pack, ofDigits_split _ _ e.2, split_length, ← e.1, le_number]⟩
  · cases h
theorem unpack_pack {w : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < 2 ^ w) : unpack w l.length (pack w l) = some l := by
  have lt := Put.ofDigits_lt h
  have e : number (pack w l) = Nat.ofDigits (2 ^ w) l := by
    rw [pack, number_le, Nat.mod_eq_of_lt]
    rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]
    exact lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_comm w]; omega))
  rw [unpack, if_pos ⟨by simp, e ▸ lt⟩, e, split_ofDigits h]
theorem unpackQ_some {c b l} (h : unpackQ c b = some l) :
    b.length = (c * 23 + 7) / 8 ∧ l.length = c ∧ (∀ x ∈ l, x < q) ∧ pack 23 l = b := by
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨a, b, -, d⟩ := unpack_some h1
  exact ⟨a, b, by simpa using h2, d⟩
theorem unpackQ_pack {l : List ℕ} (h : ∀ x ∈ l, x < q) : unpackQ l.length (pack 23 l) = some l := by
  rw [unpackQ, unpack_pack fun x hx => (h x hx).trans (by norm_num)]
  simpa [Option.filter] using h
theorem unpackBits_some {c b n} (h : unpackBits c b = some n) : b.length = (c + 7) / 8 ∧ n < 2 ^ c ∧ n = number b := by
  unfold unpackBits at h
  split at h
  · rename_i e; cases h; exact ⟨e.1, e.2, rfl⟩
  · cases h

theorem pr_of_bit {m : ℕ} (h : Degree m) (b : Bool) : pr m (bitK b) = b := by
  have := h.bounds.1
  have two : 1 < 2 ^ m := Nat.one_lt_two_pow (by omega)
  cases b
  · have := coords_inE h (a := 0) (by omega)
    simp only [inE, digits_zero] at this
    simp [pr, bitK, this]
  · have := coords_inE h two
    simp only [inE, digits_one] at this
    simp [pr, bitK, this]
theorem bits_split (c n : ℕ) : (List.range c).map (fun i => (n.testBit i).toNat) = split 1 c n :=
  List.map_congr_left fun i _ => by simp [Nat.toNat_testBit]
theorem encode_bitsOf {m : ℕ} (h : Degree m) {c n : ℕ} (hn : n < 2 ^ c) : encode m .Bit (bitsOf c n) = le ((c + 7) / 8) n := by
  simp only [encode, bitsOf, Vec.ks, List.map_map, Function.comp_def, pr_of_bit h]
  rw [bits_split, pack, ofDigits_split 1 c (by simpa using hn)]
  simp
theorem residuesOf_eq (l : List ℕ) : residuesOf l = .q (l.map (Nat.cast : ℕ → Fq)) := by
  simp [residuesOf, ← List.map_eq_flatMap]
theorem encode_residuesOf (m : ℕ) {l : List ℕ} (h : ∀ x ∈ l, x < q) : encode m .Residue (residuesOf l) = pack 23 l := by
  simp only [encode, residuesOf_eq, Vec.qs, List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun x hx => ZMod.val_cast_of_lt (h x hx)
theorem chunks {α : Type} (n c : ℕ) (b : List α) (h : b.length = n * c) :
    ((List.range c).flatMap fun i => (b.drop (n * i)).take n) = b := by
  induction c generalizing b with
  | zero => simp at h ⊢; exact h
  | succ c ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have := ih (b.drop n) (by rw [List.length_drop, h, Nat.mul_succ]; omega)
    simp only [List.drop_drop] at this
    simp only [Nat.mul_zero, List.drop_zero, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one, Nat.add_comm (n * _) n, this]
    exact List.take_append_drop n b
theorem chunk_length {α : Type} {n c i : ℕ} {b : List α} (h : b.length = n * c) (hi : i < c) : ((b.drop (n * i)).take n).length = n := by
  have : n * (i + 1) ≤ n * c := Nat.mul_le_mul_left _ hi
  rw [List.length_take, List.length_drop, h]
  rw [Nat.mul_succ] at this
  omega
theorem kBytes_kOf {b : Bytes} (h : b.length = 32) : kBytes (kOf b) = b := by
  have := number_lt b
  rw [h] at this
  rw [kOf, Rings.kBytes_digits (by simpa using this), ← h, le_number]
theorem mapM_some {α β : Type} {f : α → Option β} {l : List α} {r : List β} :
    l.mapM f = some r ↔ l.map f = r.map some := by
  induction l generalizing r with
  | nil => cases r <;> simp
  | cons a l ih =>
    rw [List.mapM_cons]
    cases r with
    | nil => cases f a <;> cases l.mapM f <;> simp
    | cons b r =>
      rw [List.map_cons, List.map_cons, List.cons.injEq, ← ih]
      cases f a <;> cases l.mapM f <;> simp
theorem chunk_flatten {α : Type} {n : ℕ} {L : List (List α)} (h : ∀ x ∈ L, x.length = n) {i : ℕ} (hi : i < L.length) :
    (L.flatten.drop (n * i)).take n = L[i] := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x L ih =>
    have hx := h x (by simp)
    cases i with
    | zero => simp [← hx]
    | succ i =>
      rw [List.flatten_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' hx]
      simpa using ih (fun y hy => h y (by simp [hy])) (by simpa using hi)
theorem flatten_length {α : Type} {n : ℕ} {L : List (List α)} (h : ∀ x ∈ L, x.length = n) : L.flatten.length = n * L.length := by
  induction L with
  | nil => simp
  | cons x L ih => rw [List.flatten_cons, List.length_append, h x (by simp), ih fun y hy => h y (by simp [hy]), List.length_cons]; ring

/-- The words that unpackRing gives. -/
theorem unpackRing_some {whole c b l} (h : unpackRing whole c b = some l) :
    l.length = (if whole then 11 * c else c) ∧ (∀ x ∈ l, x < q) ∧ packRing whole l = b := by
  cases whole
  · exact (unpackQ_some h).2
  · simp only [unpackRing, if_true] at h
    split at h
    swap
    · cases h
    rename_i hb
    obtain ⟨L, e, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [mapM_some] at e
    have lL : L.length = c := by simpa using (congrArg List.length e).symm
    have at' : ∀ i (hi : i < L.length), unpackQ 11 ((b.drop (32 * i)).take 32) = some L[i] := fun i hi => by
      have := congrArg (·[i]?) e
      simpa [hi, lL ▸ hi] using this
    have l11 : ∀ x ∈ L, x.length = 11 := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact (unpackQ_some (at' i hi)).2.1
    have ll := flatten_length l11
    refine ⟨by simp only [if_true, ll, lL], fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, hx⟩ := List.mem_flatten.1 hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      exact (unpackQ_some (at' i hi)).2.2.1 x hx
    · rw [packRing, if_pos rfl, ll, Nat.mul_div_cancel_left _ (by norm_num), lL]
      conv_rhs => rw [← chunks 32 c b hb]
      refine List.flatMap_congr fun i hi => ?_
      have hi : i < L.length := by simpa [lL] using hi
      rw [chunk_flatten l11 hi, (unpackQ_some (at' i hi)).2.2.2]
theorem unpackRing_packRing {whole : Bool} {c : ℕ} {l : List ℕ} (hl : l.length = if whole then 11 * c else c) (h : ∀ x ∈ l, x < q) :
    unpackRing whole c (packRing whole l) = some l := by
  cases whole
  · simp only [Bool.false_eq_true, if_false] at hl
    subst hl
    exact unpackQ_pack h
  · simp only [if_true] at hl
    have l32 : ∀ x ∈ (List.range c).map fun i => pack 23 ((l.drop (11 * i)).take 11), x.length = 32 := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      rw [pack_length, chunk_length hl (List.mem_range.1 hi)]
    simp only [unpackRing, packRing, if_true, hl, Nat.mul_div_cancel_left _ (show 0 < 11 by norm_num), List.flatMap_def]
    rw [if_pos (by simpa using flatten_length l32)]
    refine Option.map_eq_some_iff.2 ⟨(List.range c).map fun i => (l.drop (11 * i)).take 11, mapM_some.2 ?_, ?_⟩
    · rw [List.map_map]
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi
      rw [chunk_flatten l32 (by simpa using hi)]
      have := unpackQ_pack (l := (l.drop (11 * i)).take 11) fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
      rw [chunk_length hl hi] at this
      simpa using this
    · rw [← List.flatMap_def, chunks 11 c l hl]

/-- The vector of some residues, or of the elements of F with these coefficients. -/
def ofWords (whole : Bool) (c : ℕ) (l : List ℕ) : Vec :=
  if whole then .f ((List.range c).map fun i => fOf ((l.drop (11 * i)).take 11)) else residuesOf l
theorem decode_residue (c b) : decode .Residue c b = (unpackRing false c b).map (ofWords false c) := rfl
theorem decode_F (c b) : decode .F c b = (unpackRing true c b).map (ofWords true c) := rfl
theorem encode_F (m : ℕ) {c : ℕ} {l : List ℕ} (hl : l.length = 11 * c) (h : ∀ x ∈ l, x < q) :
    encode m .F (ofWords true c l) = packRing true l := by
  simp only [encode, ofWords, if_true, Vec.fs, packRing, hl, Nat.mul_div_cancel_left _ (show 0 < 11 by norm_num), List.flatMap_map]
  refine List.flatMap_congr fun i hi => ?_
  rw [fBytes, Rings.fCoeffs_fOf (chunk_length hl (List.mem_range.1 hi)) fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))]

/-- **Byte forms are canonical.** -/
theorem encode_decode {m : ℕ} (hm : Degree m) {ring : Ring} (hr : PlainRing ring) {c b v} (h : decode ring c b = some v) :
    encode m ring v = b := by
  rcases hr with rfl | rfl | rfl | rfl
  · obtain ⟨n, e, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h1, h2, rfl⟩ := unpackBits_some e
    rw [encode_bitsOf hm h2, ← h1, le_number]
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [encode_residuesOf m (unpackQ_some e).2.2.1, (unpackQ_some e).2.2.2]
  · simp only [decode] at h
    split at h
    · rename_i hb
      cases h
      simp only [encode, Vec.ks, List.flatMap_map]
      conv_rhs => rw [← chunks 32 c b hb]
      exact List.flatMap_congr fun i hi => kBytes_kOf (chunk_length hb (List.mem_range.1 hi))
    · cases h
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 (decode_F c b ▸ h)
    obtain ⟨h1, h2, h3⟩ := unpackRing_some e
    rw [encode_F m h1 h2, h3]
theorem length_of_decode {ring : Ring} (hr : PlainRing ring) {c b v} (h : decode ring c b = some v) : b.length = ringBytes ring c := by
  rcases hr with rfl | rfl | rfl | rfl
  · obtain ⟨n, e, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (unpackBits_some e).1
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (unpackQ_some e).1
  · simp only [decode] at h
    split at h
    · assumption
    · cases h
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 (decode_F c b ▸ h)
    simp only [unpackRing, if_true] at e
    split at e
    · assumption
    · cases e

/-! ## Sums -/
theorem number_xor {a b : Bytes} (h : a.length = b.length) : number (xorBytes a b) = number a ^^^ number b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [xorBytes, number]
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      have := ih (b := b) (by simpa using h)
      have lt : x.val ^^^ y.val < 2 ^ 8 := Nat.xor_lt_two_pow x.isLt y.isLt
      rw [xorBytes, List.zipWith_cons_cons, ← xorBytes, number_cons, number_cons, number_cons, this]
      show (x.val ^^^ y.val) % 256 + _ = _
      rw [Nat.mod_eq_of_lt (show x.val ^^^ y.val < 256 from lt)]
      have key (u v : ℕ) (hu : u < 2 ^ 8) (i : ℕ) : (u + 256 * v).testBit i = if i < 8 then u.testBit i else v.testBit (i - 8) := by
        rw [Nat.add_comm]; exact Nat.testBit_two_pow_mul_add v hu i
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_xor, key _ _ lt, key _ _ x.isLt, key _ _ y.isLt]
      split <;> rw [Nat.testBit_xor]
theorem xorBytes_length {a b : Bytes} (h : a.length = b.length) : (xorBytes a b).length = a.length := by simp [xorBytes, h]
theorem bitK_add (a b : Bool) : bitK (a ^^ b) = bitK a + bitK b := by
  cases a <;> cases b <;> simp [bitK, CharTwo.add_self_eq_zero]
theorem zip_range {α : Type} (f : α → α → α) (c : ℕ) (g h : ℕ → α) :
    List.zipWith f ((List.range c).map g) ((List.range c).map h) = (List.range c).map fun i => f (g i) (h i) := by
  rw [List.zipWith_map, List.zipWith_self]
theorem decode_xor {ring : Ring} (hr : ring = .Bit ∨ ring = .K) {c a b x y} (ha : decode ring c a = some x) (hb : decode ring c b = some y) :
    decode ring c (xorBytes a b) = some (x.add y) := by
  have pr : PlainRing ring := by rcases hr with rfl | rfl <;> simp [PlainRing]
  have l : a.length = b.length := (length_of_decode pr ha).trans (length_of_decode pr hb).symm
  rcases hr with rfl | rfl
  · obtain ⟨n, e, rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨n', e', rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨h1, h2, rfl⟩ := unpackBits_some e
    obtain ⟨-, h3, rfl⟩ := unpackBits_some e'
    simp only [decode, unpackBits, number_xor l, xorBytes_length l]
    rw [if_pos ⟨h1, Nat.xor_lt_two_pow h2 h3⟩]
    simp only [Option.map_some, bitsOf, Vec.add, zip_range, Nat.testBit_xor, bitK_add]
  · have la := length_of_decode pr ha
    simp only [ringBytes] at la
    simp only [decode, xorBytes_length l, ← l, la, if_true, Option.some.injEq] at ha hb ⊢
    subst ha hb
    simp only [Vec.add, zip_range, Vec.k.injEq]
    refine List.map_congr_left fun i _ => ?_
    rw [kOf, kOf, kOf, ← digits_xor, ← number_xor (by simp [l])]
    simp only [xorBytes, List.drop_zipWith, List.take_zipWith]
theorem number_replicate (n : ℕ) : number (List.replicate n 0) = 0 := number_zeros [] n
theorem decode_zeros {ring : Ring} (hr : ring = .Bit ∨ ring = .K) (c : ℕ) :
    decode ring c (List.replicate (ringBytes ring c) 0) = some (.zero ring c) := by
  rcases hr with rfl | rfl
  · simp [decode, unpackBits, number_replicate, ringBytes, bitsOf, bitK, Vec.zero, List.map_const']
  · simp [decode, ringBytes, Vec.zero, kOf, number_replicate, List.map_const']
/-- The sum of words modulo q. -/
def addWords (a b : List ℕ) : List ℕ := List.zipWith (fun x y => (x + y) % q) a b
theorem fOf_add {a b : List ℕ} (h : a.length = b.length) : fOf (addWords a b) = fOf a + fOf b := by
  rw [Residue.fOf_eq, Residue.fOf_eq, Residue.fOf_eq, ← h, ← Finset.sum_add_distrib, show (addWords a b).length = a.length by simp [addWords, h]]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have : (addWords a b)[i]! = (a[i]! + b[i]!) % q := by simp [addWords, hi, h ▸ hi]
  rw [this, Residue.cast_mod_q]; push_cast; ring
theorem ofWords_add (whole : Bool) (c : ℕ) {a b : List ℕ} (h : a.length = b.length) :
    ofWords whole c (addWords a b) = (ofWords whole c a).add (ofWords whole c b) := by
  cases whole
  · simp [ofWords, residuesOf_eq, Vec.add, addWords, List.map_zipWith, List.zipWith_map]
  · simp only [ofWords, if_true, Vec.add, zip_range, Vec.f.injEq]
    refine List.map_congr_left fun i _ => ?_
    rw [← fOf_add (by simp [h])]
    simp only [addWords, List.drop_zipWith, List.take_zipWith]
theorem fOf_zeros (n : ℕ) : fOf (List.replicate n 0) = 0 := by
  rw [Residue.fOf_eq]
  exact Finset.sum_eq_zero fun i hi => by simp at hi; simp [hi]
theorem ofWords_zeros (whole : Bool) (c : ℕ) :
    ofWords whole c (List.replicate (if whole then 11 * c else c) 0) = .zero (if whole then .F else .Residue) c := by
  cases whole
  · simp [ofWords, residuesOf_eq, Vec.zero]
  · simp [ofWords, Vec.zero, fOf_zeros, List.map_const']
theorem zero_add_decode {ring : Ring} (hr : PlainRing ring) {c b v} (h : decode ring c b = some v) : (Vec.zero ring c).add v = v := by
  have z {R : Type} [AddMonoid R] (l : List R) : List.zipWith (· + ·) (List.replicate l.length 0) l = l := by
    induction l with
    | nil => rfl
    | cons x l ih => simp [List.replicate_succ, ih]
  rcases hr with rfl | rfl | rfl | rfl
  · obtain ⟨n, e, rfl⟩ := Option.map_eq_some_iff.1 h
    simpa [bitsOf, Vec.zero, Vec.add] using z ((List.range c).map fun i => bitK (n.testBit i))
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 h
    simpa [residuesOf_eq, Vec.zero, Vec.add, (unpackQ_some e).2.1] using z (l.map (Nat.cast : ℕ → Fq))
  · simp only [decode] at h
    split at h
    · cases h
      simpa [Vec.zero, Vec.add] using z ((List.range c).map fun i => kOf ((b.drop (32 * i)).take 32))
    · cases h
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 h
    simpa [Vec.zero, Vec.add] using z ((List.range c).map fun i => fOf ((l.drop (11 * i)).take 11))

end Refine.SeedEngine.Batch.Proof.Codes
