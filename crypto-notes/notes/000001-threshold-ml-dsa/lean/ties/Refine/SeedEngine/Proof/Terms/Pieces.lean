import Refine.SeedEngine.Proof.Terms.Base
import Refine.SeedEngine.Proof.Pads
import Refine.SeedEngine.Proof.PadsPrimes
import Refine.SeedEngine.Proof.Prime.Bytes
import Refine.SeedEngine.Proof.Plan.Codes
import Refine.SeedEngine.Proof.Large
/-! # Parts as vectors -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)
namespace Terms
variable {m c : ℕ}

/-! ## Lists in runs of one length -/
theorem chunk_flatMap {α β : Type} (f : α → List β) (k : ℕ) (x : List α) (h : ∀ a ∈ x, (f a).length = k) (i : ℕ) (hi : i < x.length) :
    ((x.flatMap f).drop (k * i)).take k = f x[i] := by
  induction x generalizing i with
  | nil => simp at hi
  | cons a x ih =>
    have ha := h a List.mem_cons_self
    rw [List.flatMap_cons]
    cases i with
    | zero => simp [← ha]
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' ha]
      exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) i (by simpa using hi)
theorem length_flatMap {α β : Type} (f : α → List β) (k : ℕ) (x : List α) (h : ∀ a ∈ x, (f a).length = k) :
    (x.flatMap f).length = k * x.length := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb), List.length_cons]
    ring
theorem flatMap_chunks {β : Type} (k c : ℕ) (b : List β) : ((List.range c).flatMap fun i => (b.drop (k * i)).take k) = b.take (k * c) := by
  induction c with
  | zero => simp
  | succ c ih => rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.take_add]; simp
theorem chunk_length {β : Type} {k c i : ℕ} {b : List β} (h : b.length = k * c) (hi : i < c) : ((b.drop (k * i)).take k).length = k := by
  have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ] at this
  rw [List.length_take, List.length_drop]; omega

/-! ## Bytes -/
theorem le_number (b : Bytes) : le b.length (number b) = b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt this, Nat.zero_add, ih]
    congr 1
    exact Fin.ext (by simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this])
theorem number_xor {a b : Bytes} (h : a.length = b.length) : number (xorBytes a b) = number a ^^^ number b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [xorBytes, number]
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      have hx : x.val < 2 ^ 8 := x.isLt
      have hy : y.val < 2 ^ 8 := y.isLt
      have hz := Nat.xor_lt_two_pow hx hy
      rw [xorBytes, List.zipWith_cons_cons, number_cons, number_cons, number_cons, ← xorBytes, ih (by simpa using h), Fin.val_ofNat,
        Nat.mod_eq_of_lt hz]
      refine Nat.eq_of_testBit_eq fun j => ?_
      show ((x.val ^^^ y.val) + 2 ^ 8 * _).testBit j = ((x.val + 2 ^ 8 * _) ^^^ (y.val + 2 ^ 8 * _)).testBit j
      rw [Nat.testBit_xor, Nat.add_comm, Nat.add_comm x.val, Nat.add_comm y.val,
        Nat.testBit_two_pow_mul_add _ hz, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy]
      split <;> rw [Nat.testBit_xor]
theorem digits_onto (y : K) : ∃ n < 2 ^ 256, digits gen n = y := by
  have hi : Function.Injective fun n : Fin (2 ^ 256) => digits gen n.val := fun a b e => Fin.ext (digits_gen_inj a.isLt b.isLt e)
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [Rings.card_K]; positivity)
  obtain ⟨n, hn⟩ := (hi.bijective_of_nat_card_le (by rw [Rings.card_K, Nat.card_fin])).2 y
  exact ⟨n.val, n.isLt, hn⟩
theorem kBytes_length (y : K) : (kBytes y).length = 32 := le_length ..
theorem kOf_kBytes (y : K) : kOf (kBytes y) = y := by
  obtain ⟨n, hn, rfl⟩ := digits_onto y
  rw [Rings.kBytes_digits hn, kOf, number_le, Nat.mod_eq_of_lt (by rwa [show 256 = 2 ^ 8 by norm_num, ← pow_mul])]
theorem kBytes_kOf {b : Bytes} (h : b.length = 32) : kBytes (kOf b) = b := by
  have := number_lt b
  rw [h, show 256 = 2 ^ 8 by norm_num, ← pow_mul] at this
  rw [kOf, Rings.kBytes_digits this, ← h, le_number]
theorem kOf_xor {a b : Bytes} (h : a.length = b.length) : kOf (xorBytes a b) = kOf a + kOf b := by
  rw [kOf, number_xor h, digits_xor]; rfl

theorem residuesOf_eq (l : List ℕ) : residuesOf l = .q (l.map fun x : ℕ => (x : Fq)) := by
  induction l <;> simp_all [residuesOf]

/-! ## Parts from the words of the code -/
theorem isPart_words {l x} {b : alloc.vec.Vec U8} (h : Planes m 1 c l x) (e : bytes b.val = le ((c + 7) / 8) (wide l)) :
    IsPart .Bit c (.Bytes b) (.k x) := by
  refine ⟨by simpa using congrArg List.length e, ?_⟩
  rw [e, number_le, h.eq, bitsOf, show 256 = 2 ^ 8 by norm_num, ← pow_mul]
  refine congrArg Vec.k (List.map_congr_left fun i hi => ?_)
  have := List.mem_range.1 hi
  rw [pt_one, Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and, bit]
theorem isPart_k {x : List K} {b : alloc.vec.Vec U8} (h : x.length = c) (e : bytes b.val = x.flatMap kBytes) :
    IsPart .K c (.Bytes b) (.k x) := by
  refine ⟨by rw [← bytes_length, e, length_flatMap _ 32 _ fun a _ => kBytes_length a, h], congrArg Vec.k ?_⟩
  refine List.ext_getElem (by simpa using h) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, e, chunk_flatMap _ 32 _ (fun a _ => kBytes_length a) i h1, kOf_kBytes]
theorem isPart_q {l : alloc.vec.Vec U32} (h : l.val.length = c) (r : Red l.val) : IsPart .Residue c (.Values l) (.q (l.val.map res)) :=
  ⟨h, r, by rw [residuesOf_eq, nats, List.map_map]; rfl⟩
theorem isPart_f {x : List fq.F} {l : alloc.vec.Vec U32} (h : x.length = c) (r : RedF x) (e : l.val = x.flatMap (·.val)) :
    IsPart .F c (.Values l) (.f (elsF x)) := by
  have hl : ∀ a ∈ x, (a : fq.F).val.length = 11 := fun a _ => a.property
  refine ⟨by rw [e, length_flatMap _ 11 _ hl, h], fun y hy => ?_, congrArg Vec.f ?_⟩
  · obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 (e ▸ hy)
    exact r a ha y hy
  · refine List.ext_getElem (by simpa [elsF] using h) fun i h1 h2 => ?_
    have hi : i < x.length := by simpa [elsF] using h1
    rw [List.getElem_map, List.getElem_range, nats, ← List.map_drop, ← List.map_take, e, chunk_flatMap _ 11 _ hl i hi]
    simp [elsF, elF, nats]
theorem isPart_z {n : Usize} {l : alloc.vec.Vec U64} (h : l.val.length = c) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 41) :
    IsPart (.Z n) c (.Wide l n) (.two n.val ((nats l.val).map Nat.cast)) := ⟨h, ⟨rfl, h1, h2⟩, (Codes.numbersOf_eq ..).symm⟩
theorem isPart_l {n : Usize} {l : alloc.vec.Vec U64} {x : List (Lam n.val)} (h : x.length = c) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 41)
    (e : nats l.val = x.flatMap (coordsL n.val)) : IsPart (.L n) c (.Wide l n) (.two n.val x) := by
  have hl : ∀ a ∈ x, (coordsL n.val a).length = 256 := fun a _ => (coordsL_spec a).1
  refine ⟨by rw [← nats_length, e, length_flatMap _ 256 _ hl, h], ⟨rfl, h1, h2⟩, congrArg (Vec.two n.val) ?_⟩
  refine List.ext_getElem (by simpa [wholeL] using h) fun i k1 k2 => ?_
  simp only [wholeL, List.getElem_map, List.getElem_range]
  rw [← readAt_self x[i], readAt, ← chunk_flatMap _ 256 _ hl i k1, e]
  exact along_congr _ fun a ha => by simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, ha]
theorem isPart_p {l : alloc.vec.Vec U64} (h : l.val.length = c) (r : RedP l.val) : IsPart .P c (.Primes l) (.big (l.val.map resP)) :=
  ⟨h, r, rfl⟩
theorem isPart_six {l : alloc.vec.Vec U64} {x : List Six} (h : x.length = c) (e : nats l.val = x.flatMap sixCoeffs) :
    IsPart .Six c (.Primes l) (.six x) := by
  have hl : ∀ a ∈ x, (sixCoeffs a).length = 6 := fun a _ => (sixCoeffs_spec a).1
  refine ⟨by rw [← nats_length, e, length_flatMap _ 6 _ hl, h], redP_of_nats fun y hy => ?_, congrArg Vec.six ?_⟩
  · obtain ⟨a, -, hy⟩ := List.mem_flatMap.1 (e ▸ hy)
    exact (sixCoeffs_spec a).2.1 y hy
  · refine List.ext_getElem (by simpa using h) fun i k1 k2 => ?_
    rw [List.getElem_map, List.getElem_range, ← Codes.sixFrom_take, e, chunk_flatMap _ 6 _ hl i k1, (sixCoeffs_spec _).2.2]
theorem isPart_large6 {l : alloc.vec.Vec U64} {x : List Large.Six} (h : x.length = c) (e : nats l.val = x.flatMap Large.sixCoeffs) :
    IsPart .Large6 c (.Large l) (.large6 x) := by
  have hl : ∀ a ∈ x, (Large.sixCoeffs a).length = 6 := fun a _ => (Large.sixCoeffs_spec a).1
  refine ⟨by rw [← nats_length, e, length_flatMap _ 6 _ hl, h], Large.redP_of_nats fun y hy => ?_, congrArg Vec.large6 ?_⟩
  · obtain ⟨a, -, hy⟩ := List.mem_flatMap.1 (e ▸ hy)
    exact (Large.sixCoeffs_spec a).2.1 y hy
  · refine List.ext_getElem (by simpa using h) fun i k1 k2 => ?_
    rw [List.getElem_map, List.getElem_range, ← Codes.largeFrom_take, e, chunk_flatMap _ 6 _ hl i k1, (Large.sixCoeffs_spec _).2.2]

/-! ## Moves by a pad -/
theorem move_k (plus : Bool) (x y : List K) : (Vec.k x).move plus (.k y) = .k (List.zipWith (· + ·) x y) := by
  cases plus <;> simp [Vec.move, Vec.sub, Vec.add, Vec.neg, negK]
theorem cast_move {R : Type} [CommRing R] (hq : ((q : ℕ) : R) = 0) (plus : Bool) (a : ℕ) {b : ℕ} (hb : b < q) :
    (((if plus then a + b else a + (q - b)) % q : ℕ) : R) = a + if plus then (b : R) else -b := by
  have mod : ∀ n : ℕ, ((n % q : ℕ) : R) = n := fun n => by
    conv_rhs => rw [← Nat.mod_add_div n q]
    rw [Nat.cast_add, Nat.cast_mul, hq, zero_mul, add_zero]
  rw [mod]
  cases plus
  · simp only [Bool.false_eq_true, if_false, Nat.cast_add, Nat.cast_sub hb.le, hq, zero_sub]
  · simp
theorem q_F : ((q : ℕ) : F) = 0 := by rw [← Residue.inF_nat, ZMod.natCast_self]; exact map_zero _
theorem moved_length (plus : Bool) {x l : List ℕ} (h : l.length = x.length) : (moved q plus x l).length = x.length := by simp [moved, h]
theorem moved_lt (plus : Bool) (x l : List ℕ) : ∀ y ∈ moved q plus x l, y < q := by
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  simp only [moved, List.getElem_zipWith]
  exact Nat.mod_lt _ (by decide)
theorem move_q (plus : Bool) {x l : List ℕ} (hl : ∀ y ∈ l, y < q) :
    residuesOf (moved q plus x l) = (residuesOf x).move plus (residuesOf l) := by
  have : (moved q plus x l).map (fun y : ℕ => (y : Fq)) =
      List.zipWith (fun a b : ℕ => (a : Fq) + if plus then (b : Fq) else -b) x l := by
    refine List.ext_getElem (by simp [moved]) fun i h1 h2 => ?_
    simp only [moved, List.getElem_map, List.getElem_zipWith]
    exact cast_move (ZMod.natCast_self q) plus _ (hl _ (List.getElem_mem _))
  rw [residuesOf_eq, this]
  cases plus <;> simp [residuesOf_eq, Vec.move, Vec.sub, Vec.add, Vec.neg, List.zipWith_map]
theorem fOf_moved (plus : Bool) {x l : List ℕ} (h : l.length = x.length) (hl : ∀ y ∈ l, y < q) :
    fOf (moved q plus x l) = fOf x + if plus then fOf l else -fOf l := by
  have : ∀ i ∈ Finset.range x.length, ((moved q plus x l).getD i 0 : F) * genF ^ i =
      (x.getD i 0 : F) * genF ^ i + if plus then (l.getD i 0 : F) * genF ^ i else -((l.getD i 0 : F) * genF ^ i) := fun i hi => by
    have hi := Finset.mem_range.1 hi
    rw [List.getD_eq_getElem _ _ (by rwa [moved_length plus h]), List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (h ▸ hi)]
    simp only [moved, List.getElem_zipWith]
    rw [cast_move q_F plus _ (hl _ (List.getElem_mem _))]
    split <;> ring
  rw [Rings.fOf_eq, Rings.fOf_eq, Rings.fOf_eq, moved_length plus h, h, Finset.sum_congr rfl this, Finset.sum_add_distrib]
  cases plus <;> simp
theorem move_f (plus : Bool) {x l : List ℕ} (h : l.length = x.length) (hl : ∀ y ∈ l, y < q) :
    wholeF c (moved q plus x l) = (wholeF c x).move plus (wholeF c l) := by
  have : ∀ i, fOf (((moved q plus x l).drop (11 * i)).take 11) = fOf ((x.drop (11 * i)).take 11) +
      if plus then fOf ((l.drop (11 * i)).take 11) else -fOf ((l.drop (11 * i)).take 11) := fun i => by
    rw [moved, List.drop_zipWith, List.take_zipWith, ← moved,
      fOf_moved plus (by simp [h]) fun y hy => hl y (List.mem_of_mem_drop (List.mem_of_mem_take hy))]
  cases plus <;> simp [wholeF, this, Vec.move, Vec.sub, Vec.add, Vec.neg, List.zipWith_map, List.zipWith_self]

/-! ## Moves modulo any number -/
section
variable {R : Type} [CommRing R] {M : ℕ} (plus : Bool) {x l : List ℕ}
/-- a + b or a - b. -/
def pm (plus : Bool) (a b : R) : R := a + if plus then b else -b
theorem moved_len (h : l.length = x.length) : (moved M plus x l).length = x.length := by simp [moved, h]
theorem moved_under (hM : 0 < M) (x l : List ℕ) : ∀ y ∈ moved M plus x l, y < M := by
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  simp only [moved, List.getElem_zipWith]
  exact Nat.mod_lt _ hM
theorem moved_get (hM : ((M : ℕ) : R) = 0) (h : l.length = x.length) (hl : ∀ y ∈ l, y < M) (j : ℕ) :
    (((moved M plus x l)[j]! : ℕ) : R) = pm plus ((x[j]! : ℕ) : R) (l[j]! : ℕ) := by
  by_cases c : j < x.length
  · have mod : ∀ n : ℕ, ((n % M : ℕ) : R) = n := fun n => by
      conv_rhs => rw [← Nat.mod_add_div n M]
      rw [Nat.cast_add, Nat.cast_mul, hM, zero_mul, add_zero]
    have := (hl _ (List.getElem_mem (h ▸ c))).le
    rw [getElem!_pos _ j (by rwa [moved_len plus h]), getElem!_pos x j c, getElem!_pos l j (h ▸ c)]
    simp only [moved, List.getElem_zipWith, mod, pm]
    cases plus
    · simp only [Bool.false_eq_true, if_false, Nat.cast_add, Nat.cast_sub this, hM, zero_sub]
    · simp
  · rw [getElem!_neg _ j (by rwa [moved_len plus h]), getElem!_neg x j c, getElem!_neg l j (h ▸ c)]
    cases plus <;> simp [pm]
theorem casts_moved (hM : ((M : ℕ) : R) = 0) (h : l.length = x.length) (hl : ∀ y ∈ l, y < M) :
    (moved M plus x l).map Nat.cast = List.zipWith (pm plus) (x.map (Nat.cast : ℕ → R)) (l.map Nat.cast) := by
  refine List.ext_getElem (by simp [moved]) fun j h1 h2 => ?_
  have c : j < x.length := by simpa [moved, h] using h1
  have := moved_get plus hM h hl j
  rw [getElem!_pos _ j (by rwa [moved_len plus h]), getElem!_pos x j c, getElem!_pos l j (h ▸ c)] at this
  simpa only [List.getElem_map, List.getElem_zipWith] using this
/-- c elements from d coefficients each. -/
def rows (z : R) (d c : ℕ) (l : List ℕ) : List R := (List.range c).map fun i => along z d fun a => l[d * i + a]!
theorem rows_moved (hM : ((M : ℕ) : R) = 0) (h : l.length = x.length) (hl : ∀ y ∈ l, y < M) (z : R) (d c : ℕ) :
    rows z d c (moved M plus x l) = List.zipWith (pm plus) (rows z d c x) (rows z d c l) := by
  rw [rows, rows, rows, Codes.zip_range]
  refine List.map_congr_left fun i _ => ?_
  simp only [along, moved_get plus hM h hl, pm]
  cases plus <;> simp [add_mul, Finset.sum_add_distrib]
theorem zip_pm (a b : List R) : List.zipWith (pm plus) a b =
    if plus then List.zipWith (· + ·) a b else List.zipWith (· + ·) a (b.map (- ·)) := by
  cases plus
  · rw [if_neg Bool.false_ne_true, List.zipWith_map_right]; rfl
  · rfl
end
theorem wholeSix_rows (l : List ℕ) : wholeSix c l = .six (rows genS 6 c l) :=
  congrArg Vec.six (List.map_congr_left fun i _ => Finset.sum_congr rfl fun a _ => by simp [List.getElem!_eq_getElem?_getD])
theorem wholeLarge_rows (l : List ℕ) : wholeLarge c l = .large6 (rows Large.genS 6 c l) :=
  congrArg Vec.large6 (List.map_congr_left fun i _ => Finset.sum_congr rfl fun a _ => by simp [List.getElem!_eq_getElem?_getD])
theorem pList_rows {l : List ℕ} (h : l.length = 26 * c) : pList c l = rows genP 26 c l :=
  List.map_congr_left fun i hi => by
    rw [pOf_eq, chunk_length h (List.mem_range.1 hi)]
    exact Finset.sum_congr rfl fun a ha => by simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, Finset.mem_range.1 ha]
theorem move_two (plus : Bool) {n : ℕ} (a b : List (Lam n)) : (Vec.two n a).move plus (.two n b) = .two n (List.zipWith (pm plus) a b) := by
  rw [zip_pm]; cases plus <;> simp only [Vec.move, Vec.sub, Vec.add, Vec.neg, map_readAt_self, if_true, Bool.false_eq_true, if_false]
theorem move_big (plus : Bool) (a b : List Fp) : (Vec.big a).move plus (.big b) = .big (List.zipWith (pm plus) a b) := by
  rw [zip_pm]; cases plus <;> rfl
theorem move_six (plus : Bool) (a b : List Six) : (Vec.six a).move plus (.six b) = .six (List.zipWith (pm plus) a b) := by
  rw [zip_pm]; cases plus <;> rfl
theorem move_ten (plus : Bool) (a b : List Fs) : (Vec.ten a).move plus (.ten b) = .ten (List.zipWith (pm plus) a b) := by
  rw [zip_pm]; cases plus <;> rfl
theorem move_p26 (plus : Bool) (a b : List P26) : (Vec.p26 a).move plus (.p26 b) = .p26 (List.zipWith (pm plus) a b) := by
  rw [zip_pm]; cases plus <;> rfl
theorem move_large' (plus : Bool) (a b : List Large.Fp) : (Vec.large a).move plus (.large b) = .large (List.zipWith (pm plus) a b) := by
  rw [zip_pm]; cases plus <;> rfl
theorem move_large6 (plus : Bool) (a b : List Large.Six) : (Vec.large6 a).move plus (.large6 b) = .large6 (List.zipWith (pm plus) a b) := by
  rw [zip_pm]; cases plus <;> rfl
theorem P_Six : ((Large.P : ℕ) : Large.Six) = 0 := by rw [← Large.inSix_nat, ZMod.natCast_self, Large.inSix_zero]
theorem two_64 {n : ℕ} (h : n ≤ 41) : ((2 ^ 64 : ℕ) : Lam n) = 0 := by rw [Nat.cast_pow]; exact two_pow_L (by omega)
theorem wideP_Six : ((wideP : ℕ) : Six) = 0 := by rw [← inSix_nat, ZMod.natCast_self, inSix_zero]

variable {ring : Ring} {v pad : Vec} {t : Tape} {i j : ℕ}
theorem part_cases {part} (h : IsPart ring c part v) : (∃ x, part = .Bytes x) ∨ (∃ x, part = .Values x) ∨ (∃ x k, part = .Wide x k) ∨
    (∃ x, part = .Primes x) ∨ (∃ x, part = .Short x) ∨ ∃ x, part = .Large x := by
  cases part <;> first | (simp; done) | (cases ring <;> exact h.elim)
theorem move_bytes {x : alloc.vec.Vec U8} (plus : Bool) (h : IsPart ring c (.Bytes x) v) (e : nextVec t i ring c = some (pad, j)) :
    j = i + x.val.length ∧ ∀ y : alloc.vec.Vec U8, bytes y.val = xorBytes (bytes x.val) (read t i x.val.length) →
      IsPart ring c (.Bytes y) (v.move plus pad) := by
  have len : ∀ y : alloc.vec.Vec U8, bytes y.val = xorBytes (bytes x.val) (read t i x.val.length) → y.val.length = x.val.length :=
    fun y hy => by simpa [xorBytes] using congrArg List.length hy
  cases ring <;> try exact h.elim
  all_goals
    obtain ⟨hx, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine ⟨by rw [hx], fun y hy => ⟨(len y hy).trans hx, ?_⟩⟩
  · rw [hy, number_xor (by simp), hx, bitsOf, bitsOf, bitsOf, move_k, zip_range]
    simp only [Nat.testBit_xor, bitK_xor]
  · rw [hy, hx, wholeK, wholeK, wholeK, move_k, zip_range]
    refine congrArg Vec.k (List.map_congr_left fun a _ => ?_)
    rw [xorBytes, List.drop_zipWith, List.take_zipWith, ← xorBytes, kOf_xor (by simp [hx])]
theorem move_values {x : alloc.vec.Vec U32} (plus : Bool) (h : IsPart ring c (.Values x) v) (e : nextVec t i ring c = some (pad, j)) :
    Red x.val ∧ ∃ l, manyBelowQ t x.val.length i = some (l, j) ∧ ∀ y : alloc.vec.Vec U32, nats y.val = moved q plus (nats x.val) l →
      IsPart ring c (.Values y) (v.move plus pad) := by
  cases ring <;> try exact h.elim
  all_goals
    obtain ⟨hx, rx, rfl⟩ := h
    obtain ⟨⟨l, j'⟩, hl, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨l1, l2, -⟩ := manyBelowQ_facts hl
    have l3 : l.length = (nats x.val).length := by rw [l1, nats_length, hx]
    refine ⟨rx, l, hx ▸ hl, fun y hy => ⟨?_, fun z hz => moved_lt plus (nats x.val) l _ (hy ▸ List.mem_map_of_mem hz), ?_⟩⟩
    · rw [← nats_length, hy, moved_length plus l3, nats_length, hx]
  · rw [hy, move_q plus l2]
  · rw [hy, move_f plus l3 l2]
theorem move_wide {x : alloc.vec.Vec U64} {k : Usize} (plus : Bool) (h : IsPart ring c (.Wide x k) v) (e : nextVec t i ring c = some (pad, j)) :
    k.val ≤ 41 ∧ x.val.length ≤ 256 * c ∧ j = i + (x.val.length * k.val + 7) / 8 ∧ ∀ y : alloc.vec.Vec U64, nats y.val = moved (2 ^ 64) plus
      (nats x.val) (split k.val x.val.length (number (read t i ((x.val.length * k.val + 7) / 8)))) → IsPart ring c (.Wide y k) (v.move plus pad) := by
  cases ring <;> try exact h.elim
  all_goals
    obtain ⟨hx, ⟨rfl, h1, h2⟩, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    have lt : ∀ a b, ∀ y ∈ split k.val a b, y < 2 ^ 64 := fun a b y hy =>
      (Codes.split_lt _ _ _ y hy).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    have len : ∀ b, (split k.val x.val.length b).length = (nats x.val).length := fun b => by simp
  · refine ⟨h2, by omega, by rw [hx]; rfl, fun y hy => ⟨by rw [← nats_length, hy, moved_len plus (len _), nats_length, hx], ⟨rfl, h1, h2⟩, ?_⟩⟩
    rw [hy, Codes.numbersOf_eq, Codes.numbersOf_eq, Codes.numbersOf_eq, move_two, casts_moved plus (two_64 h2) (len _) (lt _ _), hx]; rfl
  · have b : (x.val.length * k.val + 7) / 8 = ringBytes (.L k) c := by
      rw [hx, ringBytes, show 256 * c * k.val = 8 * (32 * k.val * c) by ring]; omega
    refine ⟨h2, hx.le, by rw [b], fun y hy => ⟨by rw [← nats_length, hy, moved_len plus (len _), nats_length, hx], ⟨rfl, h1, h2⟩, ?_⟩⟩
    rw [hy, move_two, b]
    exact congrArg _ ((rows_moved plus (two_64 h2) (len _) (lt _ _) (genL k.val) 256 c).trans (by rw [hx]; rfl)).symm
theorem move_primes {x : alloc.vec.Vec U64} (plus : Bool) (h : IsPart ring c (.Primes x) v) (e : nextVec t i ring c = some (pad, j)) :
    RedP x.val ∧ ∃ l, manyBelowWide t x.val.length i = some (l, j) ∧ ∀ y : alloc.vec.Vec U64, nats y.val = moved wideP plus (nats x.val) l →
      IsPart ring c (.Primes y) (v.move plus pad) := by
  cases ring <;> try exact h.elim
  all_goals
    obtain ⟨hx, rx, rfl⟩ := h
    obtain ⟨⟨l, j'⟩, hl, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have l2 := manyWide_lt hl
    have l3 : l.length = (nats x.val).length := by rw [(Pads.manyWide_far hl).1, nats_length, hx]
    refine ⟨rx, l, hx ▸ hl, fun y hy => ⟨?_, redP_of_nats (hy ▸ moved_under plus wideP_pos _ _), ?_⟩⟩
    · rw [← nats_length, hy, moved_len plus l3, nats_length, hx]
  · rw [map_resP, map_resP, hy, casts_moved plus (ZMod.natCast_self wideP) l3 l2, ← move_big]
    simp [← List.map_eq_flatMap, Function.comp_def]
  · rw [hy, wholeSix_rows, wholeSix_rows, wholeSix_rows, rows_moved plus wideP_Six l3 l2, move_six]
theorem move_short {x : alloc.vec.Vec U32} (plus : Bool) (h : IsPart ring c (.Short x) v) (e : nextVec t i ring c = some (pad, j)) :
    RedS x.val ∧ ∃ l, manyBelowP t x.val.length i = some (l, j) ∧ ∀ y : alloc.vec.Vec U32, nats y.val = moved 1021 plus (nats x.val) l →
      IsPart ring c (.Short y) (v.move plus pad) := by
  cases ring <;> try exact h.elim
  all_goals
    obtain ⟨hx, rx, rfl⟩ := h
    obtain ⟨⟨l, j'⟩, hl, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨l1, l2, -⟩ := Pads.manyBelowP_facts hl
    have l3 : l.length = (nats x.val).length := by rw [l1, nats_length, hx]
    have ly : ∀ y : alloc.vec.Vec U32, nats y.val = moved 1021 plus (nats x.val) l → y.val.length = x.val.length := fun y hy => by
      rw [← nats_length, hy, moved_len plus l3, nats_length]
    refine ⟨rx, l, hx ▸ hl, fun y hy => ⟨(ly y hy).trans hx,
      fun z hz => moved_under plus (by norm_num) (nats x.val) l _ (hy ▸ List.mem_map_of_mem hz), ?_⟩⟩
  · rw [map_resS, map_resS, hy, casts_moved plus (ZMod.natCast_self 1021) l3 l2, ← move_ten]
    simp [← List.map_eq_flatMap, Function.comp_def]
  · rw [pList_rows (by rw [nats_length, hx]), pList_rows l1, pList_rows (by rw [nats_length, ly y hy, hx]), hy,
      rows_moved plus Rabin.cast_p_zero l3 l2, move_p26]
theorem move_large {x : alloc.vec.Vec U64} (plus : Bool) (h : IsPart ring c (.Large x) v) (e : nextVec t i ring c = some (pad, j)) :
    Large.RedP x.val ∧ ∃ l, Large.manyBelowP t x.val.length i = some (l, j) ∧ ∀ y : alloc.vec.Vec U64,
      nats y.val = moved Large.P plus (nats x.val) l → IsPart ring c (.Large y) (v.move plus pad) := by
  cases ring <;> try exact h.elim
  all_goals
    obtain ⟨hx, rx, rfl⟩ := h
    obtain ⟨⟨l, j'⟩, hl, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have l2 := Large.manyWide_lt hl
    have l3 : l.length = (nats x.val).length := by rw [(Large.manyWide_far hl).1, nats_length, hx]
    refine ⟨rx, l, hx ▸ hl, fun y hy => ⟨?_, Large.redP_of_nats (hy ▸ moved_under plus Large.P_pos _ _), ?_⟩⟩
    · rw [← nats_length, hy, moved_len plus l3, nats_length, hx]
  · rw [map_resLarge, map_resLarge, hy, casts_moved plus (ZMod.natCast_self Large.P) l3 l2, ← move_large']
    simp [← List.map_eq_flatMap, Function.comp_def]
  · rw [hy, wholeLarge_rows, wholeLarge_rows, wholeLarge_rows, rows_moved plus P_Six l3 l2, move_large6]

end Terms
open Terms

theorem padsParts_holds : PadsParts := by
  intro W ring c part v hc h
  have := cap_eq
  have := umax W
  constructor
  · cases part <;> cases ring <;> try exact h.elim
    all_goals
      have := h.1
      simp only [terms.Part.pad_bytes, padBytes, ringBytes]
    · simpa using this
    · simpa using this
    · step; scalar_tac
    · step; scalar_tac
    · obtain ⟨-, ⟨rfl, -, h2⟩, -⟩ := h
      exact spec_mono (Wide.bytes_spec W _ _ (by rw [vec_len_val]; omega) (by omega)) fun r e => by rw [e, vec_len_val, this]
    · obtain ⟨-, ⟨rfl, -, h2⟩, -⟩ := h
      refine spec_mono (Wide.bytes_spec W _ _ (by rw [vec_len_val]; omega) (by omega)) fun r e => ?_
      rw [e, vec_len_val, this, show ∀ k, 256 * c * k = 8 * (32 * k * c) from fun _ => by ring]; omega
    all_goals step; scalar_tac
  · intro p n t next i plus pad j hp hi hj e
    rcases part_cases h with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, k, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨rfl, hy⟩ := move_bytes plus h e
      refine spec_mono (add_bytes_spec W i x plus hp hi hj) ?_
      rintro ⟨p', r⟩ ⟨y, rfl, h1, h2⟩
      exact ⟨hy y h1, h2⟩
    · obtain ⟨rx, l, hl, hy⟩ := move_values plus h e
      refine spec_mono (add_values_spec W i x plus hp hi hj rx hl) ?_
      rintro ⟨p', r⟩ ⟨y, rfl, h1, h2⟩
      exact ⟨hy y h1, h2⟩
    · obtain ⟨k1, lx, rfl, hy⟩ := move_wide plus h e
      refine spec_mono (add_wide_part_spec W i x k plus hp hi (by omega) (by omega) hj) ?_
      rintro ⟨p', r⟩ ⟨y, rfl, h1, h2⟩
      exact ⟨hy y h1, h2⟩
    · obtain ⟨rx, l, hl, hy⟩ := move_primes plus h e
      refine spec_mono (add_primes_spec W i x plus hp hi hj rx hl) ?_
      rintro ⟨p', r⟩ ⟨y, rfl, h1, h2⟩
      exact ⟨hy y h1, h2⟩
    · obtain ⟨rx, l, hl, hy⟩ := move_short plus h e
      refine spec_mono (add_short_spec W i x plus hp hi hj rx hl) ?_
      rintro ⟨p', r⟩ ⟨y, rfl, h1, h2⟩
      exact ⟨hy y h1, h2⟩
    · obtain ⟨rx, l, hl, hy⟩ := move_large plus h e
      refine spec_mono (Large.add_large_spec W i x plus hp hi hj rx hl) ?_
      rintro ⟨p', r⟩ ⟨y, rfl, h1, h2⟩
      exact ⟨hy y h1, h2⟩

end Refine.SeedEngine.Batch.Proof
