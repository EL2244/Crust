import Refine.SeedEngine.Proof.Terms.Pieces
import Refine.SeedEngine.Statement.Parts
import Refine.SeedEngine.Proof.Plan.Codes
import Refine.SeedEngine.Proof.Prime
import Refine.SeedEngine.Proof.Short
/-! # The byte forms of parts -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
namespace Parts
open Terms
variable {m c : ℕ} {v : Vec}

theorem ofDigits_bits (n c : ℕ) : Nat.ofDigits 2 ((List.range c).map fun i => (n.testBit i).toNat) = n % 2 ^ c := by
  induction c with
  | zero => simp [Nat.mod_one]
  | succ c ih =>
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih, Nat.mod_pow_succ]
    simp [Nat.toNat_testBit]
theorem encode_bitsOf (h : Degree m) (n : ℕ) : encode m .Bit (bitsOf c n) = le ((c + 7) / 8) (n % 2 ^ c) := by
  simp only [encode, bitsOf, Vec.ks, List.map_map, Function.comp_def, pr_bit h, pack, List.length_map, List.length_range, Nat.mul_one,
    pow_one, ofDigits_bits]
theorem number_append (a b : Bytes) : number (a ++ b) = number a + 256 ^ a.length * number b := by
  simp [Rust.number, Nat.ofDigits_append]
theorem pow_bytes (n : ℕ) : 256 ^ n = 2 ^ (8 * n) := by rw [pow_mul]; norm_num
/-- Bits that fill their bytes. -/
theorem le_whole {b : Bytes} (hb : b.length = (c + 7) / 8) (h : c % 8 = 0) : le ((c + 7) / 8) (number b % 2 ^ c) = b := by
  have := number_lt b
  rw [pow_bytes, show 8 * b.length = c by omega] at this
  rw [Nat.mod_eq_of_lt this, ← hb, le_number]
/-- Bits that end within their last byte. -/
theorem le_cut {b : Bytes} {x y : Fin 256} (hb : b.length = c / 8) (h : c % 8 ≠ 0) (e : y.val = x.val % 2 ^ (c % 8)) :
    le ((c + 7) / 8) (number (b ++ [x]) % 2 ^ c) = b ++ [y] := by
  have := number_lt b
  have p : 2 ^ c = 256 ^ b.length * 2 ^ (c % 8) := by
    rw [pow_bytes, ← pow_add]; congr 1; omega
  have : number (b ++ [x]) % 2 ^ c = number (b ++ [y]) := by
    rw [number_append, number_append, p, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by positivity),
      Nat.mod_eq_of_lt this, Nat.div_eq_of_lt this]
    simp [number, e]
  rw [this, show (c + 7) / 8 = (b ++ [y]).length by simp; omega, le_number]

theorem encode_wholeK {b : Bytes} (hb : b.length = 32 * c) : encode m .K (wholeK c b) = b := by
  rw [encode, wholeK, Vec.ks, List.flatMap_map, List.flatMap_congr fun i hi => kBytes_kOf (chunk_length hb (List.mem_range.1 hi)),
    flatMap_chunks, ← hb, List.take_length]
theorem encode_residuesOf {l : List ℕ} (hl : ∀ x ∈ l, x < q) : encode m .Residue (residuesOf l) = packRing false l := by
  rw [residuesOf_eq, encode, Vec.qs, List.map_map, 
    List.map_congr_left (f := ZMod.val ∘ fun x : ℕ => (x : Fq)) (g := id) fun x hx => ZMod.val_cast_of_lt (hl x hx), List.map_id]
  rfl
theorem encode_wholeF {l : List ℕ} (h : l.length = 11 * c) (hl : ∀ x ∈ l, x < q) : encode m .F (wholeF c l) = packRing true l := by
  rw [packRing, if_pos rfl, h, Nat.mul_div_cancel_left _ (by norm_num)]
  show ((List.range c).map _).flatMap fBytes = _
  rw [List.flatMap_map]
  refine List.flatMap_congr fun i hi => ?_
  rw [fBytes, Rings.fCoeffs_fOf (chunk_length h (List.mem_range.1 hi)) fun y hy => hl y (List.mem_of_mem_drop (List.mem_of_mem_take hy))]

/-! ## Words one by one -/
theorem xor_of_cells {x y b : List U8} (h1 : y.length = x.length) (lb : b.length = x.length)
    (h : ∀ j < x.length, (y[j]!).val = (x[j]!).val ^^^ (b[j]!).val) : bytes y = xorBytes (bytes x) (bytes b) := by
  refine List.ext_getElem (by simp [xorBytes, h1, lb]) fun j j1 j2 => Fin.ext ?_
  have hj : j < x.length := by simpa [h1] using j1
  have := h j hj
  rw [getElem!_pos y _ (by omega), getElem!_pos x _ hj, getElem!_pos b _ (by omega)] at this
  have lt : (y[j]).val < 256 := UScalar.hBounds _
  simp only [xorBytes, bytes, List.getElem_map, List.getElem_zipWith, byte_val, Fin.val_ofNat, ← this]
  exact (Nat.mod_eq_of_lt lt).symm
theorem moved_of_cells {x y b : List U32} (plus : Bool) (h1 : y.length = x.length) (lb : b.length = x.length) (rb : Red b)
    (h : ∀ j < x.length, IsQ y[j]! (res x[j]! + if plus then res b[j]! else -res b[j]!)) : nats y = moved q plus (nats x) (nats b) := by
  refine List.ext_getElem (by simp [moved, h1, lb]) fun j j1 j2 => ?_
  have hj : j < x.length := by simpa [h1] using j1
  have := h j hj
  rw [getElem!_pos y _ (by omega), getElem!_pos x _ hj, getElem!_pos b _ (by omega)] at this
  simp only [moved, nats, List.getElem_map, List.getElem_zipWith]
  refine Rings.cast_q_inj this.1 (Nat.mod_lt _ (by decide)) ?_
  rw [cast_move (ZMod.natCast_self q) plus _ (rb _ (List.getElem_mem _))]
  exact this.2

/-- The same modulo any M, for words that hold the sum or the difference of their values. -/
theorem moved_of_vals {ty} {M : ℕ} {x y : List (UScalar ty)} {l : List ℕ} (plus : Bool) (h1 : y.length = x.length) (lb : l.length = x.length)
    (rb : ∀ a ∈ l, a < M) (h : ∀ j < x.length, (y[j]!).val < M ∧
      (((y[j]!).val : ℕ) : ZMod M) = ((x[j]!).val : ℕ) + if plus then ((l[j]! : ℕ) : ZMod M) else -(l[j]! : ℕ)) :
    nats y = moved M plus (nats x) l := by
  refine List.ext_getElem (by simp [moved, h1, lb]) fun j j1 j2 => ?_
  have hj : j < x.length := by simpa [h1] using j1
  obtain ⟨lt, e⟩ := h j hj
  rw [getElem!_pos y _ (by omega), getElem!_pos x _ hj, getElem!_pos l _ (by omega)] at *
  have b := rb _ (List.getElem_mem (show j < l.length by omega))
  simp only [moved, nats, List.getElem_map, List.getElem_zipWith]
  rw [← Nat.mod_eq_of_lt lt]
  refine (ZMod.natCast_eq_natCast_iff' _ _ M).1 (e.trans ?_)
  cases plus
  · simp only [Bool.false_eq_true, if_false, Nat.cast_add, Nat.cast_sub b.le, ZMod.natCast_self, zero_sub]
  · simp

/-! ## One element of each ring -/
theorem nextVecs_drop {t : Tape} {rings : List Ring} {i j : ℕ} {l : List Vec} (hi : i < rings.length)
    (h : nextVecs t j (rings.drop i) = some l) :
    ∃ pad j' l', nextVec t j rings[i]! 1 = some (pad, j') ∧ l = pad :: l' ∧ nextVecs t j' (rings.drop (i + 1)) = some l' := by
  rw [List.drop_eq_getElem_cons hi, nextVecs] at h
  obtain ⟨⟨pad, j'⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨l', e', rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨pad, j', l', by rwa [getElem!_pos rings i hi], rfl, e'⟩
theorem nextVecs_length {t : Tape} {rings : List Ring} {j : ℕ} {l : List Vec} (h : nextVecs t j rings = some l) : l.length = rings.length := by
  induction rings generalizing j l with
  | nil => obtain rfl := Option.some.inj h; rfl
  | cons a rings ih =>
    obtain ⟨pad, j', l', -, rfl, e⟩ := nextVecs_drop (rings := a :: rings) (i := 0) (by simp) h
    simp [ih e]
/-- Minus one element from its 32 bytes. -/
def minus (ring : Ring) (b : Bytes) : Option Bytes := (decode ring 1 b).map fun v => encode 0 ring v.neg
theorem minus_k {b : Bytes} (h : b.length = 32) : minus .K b = some b := by
  simp [minus, decode, h, Vec.neg, encode, Vec.ks, negK, List.take_of_length_le h.le, kBytes_kOf h]
theorem minus_f {b : Bytes} (h : b.length = 32) : minus .F b = (unpackQ 11 b).map fun l => fBytes (-fOf l) := by
  rcases e : unpackQ 11 b with _ | l
  · simp [minus, decode, unpackRing, h, List.take_of_length_le h.le, e]
  · simp [minus, decode, unpackRing, h, List.take_of_length_le h.le, e, Vec.neg, encode, Vec.fs,
      List.take_of_length_le (Take.unpackQ_length e).le]
theorem moved_zeros (n k : ℕ) : (moved (2 ^ 64) false (List.replicate 256 0) (split n 256 k)).length = 256 := by
  rw [moved, List.length_zipWith, List.length_replicate, Codes.split_length, min_self]
theorem minus_l {n : Usize} (h1 : 1 ≤ n.val) {b : Bytes} (h : b.length = 32 * n.val) : minus (.L n) b =
    some (pack n.val ((moved (2 ^ 64) false (List.replicate 256 0) (split n.val 256 (number b))).map (· % 2 ^ n.val))) ∨ 64 < n.val := by
  refine (Nat.lt_or_ge 64 n.val).symm.imp_left fun hn => ?_
  have lt := number_lt b
  rw [pow_bytes, h, show 8 * (32 * n.val) = n.val * (256 * 1) by ring] at lt
  have e : unpack n.val (256 * 1) b = some (split n.val 256 (number b)) := by rw [unpack, if_pos ⟨by omega, lt⟩]
  simp only [minus, decode, e, Option.map_some, Option.some.injEq]
  rw [← Codes.encode_wholeL (m := 0) (c := 1) n h1 (moved_zeros _ _)]
  refine congrArg (encode 0 (.L n) <| .two n.val ·) ?_
  simp only [wholeL, List.range_one, List.map_cons, List.map_nil, List.cons.injEq, and_true, along, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha : a < 256 := Finset.mem_range.1 ha
  have small : (split n.val 256 (number b))[a]'(by simpa using ha) < 2 ^ 64 :=
    (Codes.split_lt _ _ _ _ (List.getElem_mem _)).trans_le (Nat.pow_le_pow_right (by norm_num) hn)
  rw [Nat.mul_zero, Nat.zero_add, getElem!_pos (moved ..) a (ha.trans_eq (moved_zeros _ _).symm), getElem!_pos (split ..) a (by simpa using ha)]
  simp only [moved, List.getElem_zipWith, List.getElem_replicate, Bool.false_eq_true, if_false, Nat.zero_add]
  rw [cast_mod_pow (two_pow_L hn), Nat.cast_sub small.le, Nat.cast_pow, Nat.cast_ofNat, two_pow_L hn, zero_sub, neg_mul]
theorem minus_six {b : Bytes} (h : b.length = 37) : minus .Six b = (unpackP 6 b).map fun l => sixBytes (-sixFrom l) := by
  rcases e : unpackP 6 b with _ | l
  · simp [minus, decode, unpackPrimes, h, List.take_of_length_le h.le, e]
  · simp [minus, decode, unpackPrimes, h, List.take_of_length_le h.le, e, Vec.neg, encode, Vec.sixes, wholeSix]
theorem minus_p26 (b : Bytes) : minus .P26 b = (unpackS 26 b).map fun l => pack 10 (pCoeffs (-pOf l)) := by
  rcases e : unpackS 26 b with _ | l
  · simp [minus, decode, e]
  · simp [minus, decode, e, Vec.neg, encode, Vec.ts, pList, List.take_of_length_le (Codes.unpackS_some e).2.1.le]
theorem minus_large6 (b : Bytes) : minus .Large6 b = (Large.unpackP 6 b).map fun l => Large.sixBytes (-Large.sixFrom l) := by
  rcases e : Large.unpackP 6 b with _ | l
  · simp [minus, decode, e]
  · simp [minus, decode, e, Vec.neg, encode, Vec.large6s, wholeLarge, Large.sixBytes]

end Parts
end Refine.SeedEngine.Batch.Proof
