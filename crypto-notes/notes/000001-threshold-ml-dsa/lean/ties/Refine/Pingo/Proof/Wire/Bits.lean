import Refine.Pingo.Statement.Wire
import Refine.Pingo.Proof.Base
/-! # Strings of bit fields, as numbers -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)

theorem le_mod (n k : ℕ) : le n (k % 256 ^ n) = le n k := by
  induction n generalizing k with
  | zero => simp [le]
  | succ n ih =>
    rw [le_succ, le_succ, pow_succ', Nat.mod_mul_right_div_self, ih]
    congr 1
    exact Fin.ext (Nat.mod_mul_right_mod _ _ _)
theorem le_snoc (n k : ℕ) : le (n + 1) k = le n k ++ [Fin.ofNat 256 (k / 256 ^ n)] := by
  simp [le, List.range_succ]
theorem le_number (b : Bytes) : le b.length (number b) = b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number b) / 256 = number b by omega, ih]
    congr 1
    exact Fin.ext (by simp only [Fin.val_ofNat]; omega)
theorem number_digit (b : Bytes) (i : ℕ) (h : i < b.length) : number b / 256 ^ i % 256 = b[i].val := by
  induction b generalizing i with
  | nil => simp at h
  | cons a b ih =>
    have := a.isLt
    cases i with
    | zero => simp [number_cons]
    | succ i =>
      rw [number_cons, pow_succ', ← Nat.div_div_eq_div_mul, show (a.val + 256 * number b) / 256 = number b by omega]
      exact ih i (by simpa using h)
theorem pow256 (c : ℕ) : 256 ^ c = 2 ^ (8 * c) := by rw [pow_mul]; norm_num

/-- The place of field k, and the number that the first k fields make. -/
def off (w : List ℕ) (k : ℕ) : ℕ := (w.take k).sum
def upTo (w x : List ℕ) (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, x[i]! * 2 ^ off w i
theorem off_succ (w : List ℕ) (k : ℕ) (h : k < w.length) : off w (k + 1) = off w k + w[k]! := by
  rw [off, off, List.sum_take_succ _ _ h, getElem!_pos w k h]
theorem off_all (w : List ℕ) : off w w.length = w.sum := by rw [off, List.take_length]
theorem off_mono (w : List ℕ) {j k : ℕ} (h : j ≤ k) (hk : k ≤ w.length) : off w j ≤ off w k := by
  induction k with
  | zero => rw [Nat.le_zero.1 h]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with e | e
    · rw [e]
    · rw [off_succ w k hk]; have := ih (by omega) (by omega); omega
theorem off_le (w : List ℕ) {k : ℕ} (h : k ≤ w.length) : off w k ≤ w.sum := off_all w ▸ off_mono w h le_rfl
theorem off_replicate (n b k : ℕ) (h : k ≤ n) : off (List.replicate n b) k = k * b := by
  simp [off, List.take_replicate, Nat.min_eq_left h]
theorem upTo_succ (w x : List ℕ) (k : ℕ) : upTo w x (k + 1) = upTo w x k + x[k]! * 2 ^ off w k := Finset.sum_range_succ ..
theorem add_lt {V x B b : ℕ} (hV : V < 2 ^ B) (hx : x < 2 ^ b) : V + x * 2 ^ B < 2 ^ (B + b) := by
  rw [pow_add]; nlinarith
theorem upTo_lt (w x : List ℕ) (k : ℕ) (hk : k ≤ w.length) (h : ∀ i < k, x[i]! < 2 ^ w[i]!) : upTo w x k < 2 ^ off w k := by
  induction k with
  | zero => simp [upTo, off]
  | succ k ih => rw [upTo_succ, off_succ w k hk]; exact add_lt (ih (by omega) fun i hi => h i (by omega)) (h k (by omega))
theorem upTo_digit (w x : List ℕ) (k : ℕ) (hk : k ≤ w.length) (h : ∀ i < k, x[i]! < 2 ^ w[i]!) (i : ℕ) (hi : i < k) :
    upTo w x k / 2 ^ off w i % 2 ^ w[i]! = x[i]! := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hl := upTo_lt w x k (by omega) fun i hi => h i (by omega)
    rw [upTo_succ]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e | e
    · subst e
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hl, zero_add, Nat.mod_eq_of_lt (h i hi)]
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (off_mono w (show i + 1 ≤ k from e) (by omega))
      rw [off_succ w i (by omega)] at hd
      rw [hd, show x[k]! * 2 ^ (off w i + w[i]! + d) = (x[k]! * 2 ^ d * 2 ^ w[i]!) * 2 ^ off w i by ring,
        Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]
      exact ih (by omega) (fun i hi => h i (by omega)) e
theorem upTo_digits (w x : List ℕ) (N k : ℕ) (hk : k ≤ w.length) (h : ∀ i < k, x[i]! = N / 2 ^ off w i % 2 ^ w[i]!) :
    upTo w x k = N % 2 ^ off w k := by
  induction k with
  | zero => simp [upTo, off, Nat.mod_one]
  | succ k ih =>
    rw [upTo_succ, ih (by omega) fun i hi => h i (by omega), off_succ w k hk, pow_add, Nat.mod_mul, h k (by omega), Nat.mul_comm]
theorem putBits_eq (w x : List ℕ) : putBits w x = le ((w.sum + 7) / 8) (upTo w x w.length) := rfl
@[simp] theorem putBits_length (w x : List ℕ) : (putBits w x).length = (w.sum + 7) / 8 := le_length ..
@[simp] theorem putSigned_length (w : List ℕ) (v : List ℤ) : (putSigned w v).length = (w.sum + 7) / 8 := le_length ..
theorem range_get (f : ℕ → ℕ) (n i : ℕ) (h : i < n) : ((List.range n).map f)[i]! = f i := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp

/-- What is read has the length and the ranges of the fields, and the bytes are its form. -/
theorem getBits_iff (w : List ℕ) (b : Bytes) (x : List ℕ) :
    getBits w b = some x ↔ x.length = w.length ∧ (∀ i < w.length, x[i]! < 2 ^ w[i]!) ∧ b = putBits w x := by
  constructor
  · intro h
    unfold getBits at h
    split at h
    · rename_i c
      cases h
      refine ⟨by simp, fun i hi => ?_, ?_⟩
      · rw [range_get _ _ _ hi]; exact Nat.mod_lt _ (by positivity)
      · show b = putBits w ((List.range w.length).map fun i => number b / 2 ^ off w i % 2 ^ w[i]!)
        rw [putBits_eq, upTo_digits w _ (number b) _ le_rfl fun i hi => (range_get _ _ _ hi).trans rfl, off_all, Nat.mod_eq_of_lt c.2, ← c.1,
          le_number]
    · cases h
  · rintro ⟨h1, h2, rfl⟩
    have hl := upTo_lt w x _ le_rfl h2
    rw [off_all] at hl
    have e : number (putBits w x) = upTo w x w.length := by
      rw [putBits_eq, number_le, Nat.mod_eq_of_lt]
      rw [pow256]; exact hl.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    unfold getBits
    rw [if_pos ⟨by simp, e ▸ hl⟩, e]
    congr 1
    refine List.ext_getElem (by simp [h1]) fun i hi hj => ?_
    have hi' : i < w.length := by simpa using hi
    rw [List.getElem_map, List.getElem_range, ← getElem!_pos x i hj]
    exact upTo_digit w x _ le_rfl h2 i hi'
theorem getBits_some {w b x} (h : getBits w b = some x) :
    b.length = (w.sum + 7) / 8 ∧ x.length = w.length ∧ ∀ i < w.length, x[i]! < 2 ^ w[i]! := by
  obtain ⟨h1, h2, rfl⟩ := (getBits_iff ..).1 h
  exact ⟨by simp, h1, h2⟩
theorem zip_get {α β γ : Type} [Inhabited α] [Inhabited β] [Inhabited γ] (f : α → β → γ) (a : List α) (b : List β) (i : ℕ)
    (ha : i < a.length) (hb : i < b.length) : (List.zipWith f a b)[i]! = f a[i]! b[i]! := by
  rw [getElem!_pos _ _ (by simp; omega), getElem!_pos a i ha, getElem!_pos b i hb, List.getElem_zipWith]
theorem two_half {n : ℕ} (h : 1 ≤ n) : (2 : ℤ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega

theorem getSigned_iff (w : List ℕ) (b : Bytes) (v : List ℤ) (hw : ∀ n ∈ w, 1 ≤ n) :
    getSigned w b = some v ↔ v.length = w.length ∧ (∀ i < w.length, Relation.Fits w[i]! v[i]!) ∧ b = putSigned w v := by
  have one (i) (hi : i < w.length) : 1 ≤ w[i]! := by rw [getElem!_pos w i hi]; exact hw _ (List.getElem_mem hi)
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h1, h2, rfl⟩ := (getBits_iff ..).1 hx
    refine ⟨by simp [h1], fun i hi => ?_, ?_⟩
    · rw [zip_get _ _ _ _ hi (by omega)]
      have : ((x[i]! : ℕ) : ℤ) < 2 ^ w[i]! := by exact_mod_cast h2 i hi
      rw [two_half (one i hi)] at this
      constructor <;> omega
    · unfold putSigned
      congr 1
      refine List.ext_getElem (by simp [h1]) fun i hi hj => ?_
      simp
  · rintro ⟨h1, h2, rfl⟩
    have pos (i) (hi : i < w.length) : 0 ≤ v[i]! + 2 ^ (w[i]! - 1) := by have := (h2 i hi).1; omega
    unfold getSigned putSigned
    rw [(getBits_iff ..).2 ⟨by simp [h1], fun i hi => ?_, rfl⟩, Option.map_some]
    · congr 1
      refine List.ext_getElem (by simp [h1]) fun i hi hj => ?_
      have hi' : i < w.length := by omega
      have := pos i hi'
      rw [getElem!_pos w i hi', getElem!_pos v i hj] at this
      simp only [List.getElem_zipWith]
      omega
    · rw [zip_get _ _ _ _ hi (by omega)]
      have a := (h2 i hi).2
      have c := pos i hi
      have : (((v[i]! + 2 ^ (w[i]! - 1)).toNat : ℕ) : ℤ) < 2 ^ w[i]! := by rw [two_half (one i hi)]; omega
      exact_mod_cast this
theorem getSigned_some {w b v} (hw : ∀ n ∈ w, 1 ≤ n) (h : getSigned w b = some v) :
    b.length = (w.sum + 7) / 8 ∧ v.length = w.length ∧ ∀ i < w.length, Relation.Fits w[i]! v[i]! := by
  obtain ⟨h1, h2, rfl⟩ := (getSigned_iff w b v hw).1 h
  exact ⟨by simp, h1, h2⟩

/-! ## The writer: whole bytes of V are out, and n bits wait -/

def Wrote (o out : Bytes) (acc n V B : ℕ) : Prop := ∃ c, 8 * c + n = B ∧ out = o ++ le c V ∧ acc = V / 256 ^ c ∧ V < 2 ^ B
theorem Wrote.start (o : Bytes) : Wrote o o 0 0 0 0 := ⟨0, rfl, by simp [le], rfl, by simp⟩
theorem Wrote.lt {o out acc n V B} (h : Wrote o out acc n V B) : acc < 2 ^ n := by
  obtain ⟨c, rfl, -, rfl, h⟩ := h
  rw [Nat.div_lt_iff_lt_mul (by positivity), pow256, ← pow_add, Nat.add_comm]; exact h
theorem Wrote.length {o out acc n V B} (h : Wrote o out acc n V B) : 8 * out.length + n = 8 * o.length + B := by
  obtain ⟨c, rfl, rfl, -, -⟩ := h
  simp; omega
theorem Wrote.add {o out acc n V B x b} (h : Wrote o out acc n V B) (hx : x < 2 ^ b) :
    Wrote o out (acc + x * 2 ^ n) (n + b) (V + x * 2 ^ B) (B + b) := by
  obtain ⟨c, rfl, rfl, rfl, h⟩ := h
  have e : x * 2 ^ (8 * c + n) = x * 2 ^ n * 256 ^ c := by rw [pow256]; ring
  refine ⟨c, by omega, ?_, ?_, add_lt h hx⟩
  · rw [e, ← le_mod c (V + _), Nat.add_mul_mod_self_right, le_mod]
  · rw [e, Nat.add_mul_div_right _ _ (by positivity)]
theorem Wrote.push {o out acc n V B} (h : Wrote o out acc n V B) (hn : 8 ≤ n) :
    Wrote o (out ++ [Fin.ofNat 256 acc]) (acc / 256) (n - 8) V B := by
  obtain ⟨c, rfl, rfl, rfl, h⟩ := h
  exact ⟨c + 1, by omega, by rw [le_snoc, List.append_assoc], by rw [Nat.div_div_eq_div_mul, pow_succ], h⟩
theorem Wrote.whole {o out acc V B} (h : Wrote o out acc 0 V B) : out = o ++ le ((B + 7) / 8) V := by
  obtain ⟨c, rfl, rfl, -, -⟩ := h
  rw [show (8 * c + 0 + 7) / 8 = c by omega]
theorem Wrote.last {o out acc n V B} (h : Wrote o out acc n V B) (h0 : 0 < n) (hn : n < 8) :
    out ++ [Fin.ofNat 256 acc] = o ++ le ((B + 7) / 8) V := by
  obtain ⟨c, rfl, rfl, rfl, -⟩ := h
  rw [show (8 * c + n + 7) / 8 = c + 1 by omega, le_snoc, List.append_assoc]

/-! ## The reader: the first p bytes are in, B bits are taken and n wait -/

def Taken (b : Bytes) (acc n p B : ℕ) : Prop := 8 * p = B + n ∧ p ≤ b.length ∧ acc = number b % 256 ^ p / 2 ^ B
theorem Taken.start (b : Bytes) : Taken b 0 0 0 0 := ⟨rfl, by omega, by simp [Nat.mod_one]⟩
theorem Taken.lt {b acc n p B} (h : Taken b acc n p B) : acc < 2 ^ n := by
  obtain ⟨e, -, rfl⟩ := h
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm, ← e, ← pow256]; exact Nat.mod_lt _ (by positivity)
theorem Taken.fill {b acc n p B} (h : Taken b acc n p B) (hp : p < b.length) :
    Taken b (acc + b[p].val * 2 ^ n) (n + 8) (p + 1) B := by
  obtain ⟨e, -, rfl⟩ := h
  refine ⟨by omega, hp, ?_⟩
  rw [pow_succ, Nat.mod_mul, number_digit b p hp, pow256, e,
    show 2 ^ (B + n) * b[p].val = b[p].val * 2 ^ n * 2 ^ B by ring, Nat.add_mul_div_right _ _ (by positivity)]
theorem Taken.take {b acc n p B w} (h : Taken b acc n p B) (hw : w ≤ n) :
    acc % 2 ^ w = number b / 2 ^ B % 2 ^ w ∧ Taken b (acc / 2 ^ w) (n - w) p (B + w) := by
  obtain ⟨e, hp, rfl⟩ := h
  refine ⟨?_, by omega, hp, by rw [Nat.div_div_eq_div_mul, ← pow_add]⟩
  rw [pow256, e, pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hw)]
theorem Taken.last {b acc n p B} (h : Taken b acc n p B) (hn : n < 8) (hl : b.length = (B + 7) / 8) :
    (acc = 0 ↔ number b < 2 ^ B) := by
  obtain ⟨e, hp, rfl⟩ := h
  rw [show p = b.length by omega, Nat.mod_eq_of_lt (number_lt b), Nat.div_eq_zero_iff_lt (by positivity)]

end Refine.Pingo
