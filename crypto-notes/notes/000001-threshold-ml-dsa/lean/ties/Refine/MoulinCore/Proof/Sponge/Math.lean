import Refine.MoulinCore.Proof.Encode.Math
import Refine.MoulinCore.Proof.Sponge.Lanes
import Refine.MoulinCore.Proof.Stream.Xof
namespace Refine.MoulinCore.Keccak
open Refine.Moulin
open Rust
open moulin_core (Xof encoded laneInput wordOfFour)
open Aeneas Aeneas.Std
open Common (Bytes)
open Fips204 (part)
open Fips204.Keccak
variable {r p : ℕ} {A : State}

def soak (r : ℕ) (s : State × ℕ) (b : Fin 256) : State × ℕ :=
  if s.2 + 1 = r then (keccakF (xorByte s.1 s.2 b), 0) else (xorByte s.1 s.2 b, s.2 + 1)
def taken (r : ℕ) (M : Bytes) : State × ℕ := M.foldl (soak r) (Vector.replicate 25 0, 0)
theorem taken_append (M w : Bytes) : taken r (M ++ w) = w.foldl (soak r) (taken r M) := List.foldl_append
theorem soak_run (w : Bytes) (h : p + w.length < r) : w.foldl (soak r) (A, p) = (xorAt A p w, p + w.length) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    simp only [List.length_append, List.length_singleton] at h ⊢
    rw [List.foldl_append, ih (by omega), xorAt_snoc]
    exact if_neg (by dsimp only; omega)
theorem soak_end (w : Bytes) (h : p + w.length = r) (hp : p < r) : w.foldl (soak r) (A, p) = (keccakF (xorAt A p w), 0) := by
  induction w using List.reverseRecOn with
  | nil => simp at h; omega
  | append_singleton w b _ =>
    simp only [List.length_append, List.length_singleton] at h
    rw [List.foldl_append, soak_run w (by omega), xorAt_snoc]
    exact if_pos (by dsimp only; omega)
theorem taken_place (hr : 0 < r) (M : Bytes) : (taken r M).2 = M.length % r := by
  induction M using List.reverseRecOn with
  | nil => simp [taken]
  | append_singleton M b ih =>
    have := Nat.mod_lt M.length hr
    rw [taken_append, List.length_append, List.length_singleton, ← Nat.mod_add_mod, ← ih]
    show (soak r _ b).2 = _
    unfold soak
    split
    · rename_i e; rw [e, Nat.mod_self]
    · exact (Nat.mod_eq_of_lt (by omega)).symm
theorem taken_blocks (hr : 0 < r) (P : Bytes) : ∀ n, r * n ≤ P.length → taken r (P.take (r * n)) =
    ((List.range n).foldl (fun A i => keccakF (xorBlock A (part P (r * i) r))) (Vector.replicate 25 0), 0)
  | 0, _ => rfl
  | n + 1, h => by
    rw [Nat.mul_add_one] at h ⊢
    rw [List.take_add, taken_append, taken_blocks hr P n (by omega), List.range_succ, List.foldl_append,
      soak_end _ (by simp; omega) hr]
    rfl
theorem taken_whole (hr : 0 < r) {P : Bytes} (h : P.length % r = 0) : taken r P = (absorb r P, 0) := by
  have e : r * (P.length / r) = P.length := by have := Nat.div_add_mod P.length r; omega
  have := taken_blocks hr P (P.length / r) e.le
  rwa [e, List.take_length] at this
theorem xorAt_zeros (w : Bytes) (k : ℕ) : xorAt A p (w ++ List.replicate k 0) = xorAt A p w := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ', ← List.append_assoc, xorAt_snoc, xorByte_zero, ih]
theorem absorb_pad (hr : 0 < r) (d : Fin 256)
    (hd : BitVec.ofNat 64 (d + 0x80 : Fin 256) = BitVec.ofNat 64 d ^^^ BitVec.ofNat 64 (0x80 : Fin 256)) (M : Bytes) :
    absorb r (pad r d M) = keccakF (xorByte (xorByte (taken r M).1 (taken r M).2 d) (r - 1) 0x80) := by
  have lt := Nat.mod_lt M.length hr
  have hp := taken_place hr M
  have one (w : Bytes) (h : M.length % r + w.length = r) :
      absorb r (M ++ w) = keccakF (xorAt (taken r M).1 (taken r M).2 w) := by
    have := taken_whole hr (P := M ++ w) (by rw [List.length_append, ← Nat.mod_add_mod, h, Nat.mod_self])
    rw [taken_append, ← Prod.eta (taken r M), soak_end w (hp ▸ h) (hp ▸ lt)] at this
    exact (congrArg Prod.fst this).symm
  simp only [pad]
  split_ifs with h
  · rw [one _ (by simp; omega), xorAt_one, show r - 1 = (taken r M).2 by omega, xorByte_twice _ _ _ _ _ hd]
  · rw [one _ (by simp; omega), ← List.singleton_append, xorAt_snoc, xorAt_zeros, xorAt_one]
    congr 2; simp; omega
theorem taken_fill (hr : 0 < r) (M z : Bytes) (h : M.length % r = 0) :
    taken r (M ++ (z ++ List.replicate ((r - z.length % r) % r) 0)) =
      if (taken r (M ++ z)).2 = 0 then taken r (M ++ z) else (keccakF (taken r (M ++ z)).1, 0) := by
  have hp : (taken r (M ++ z)).2 = z.length % r := by rw [taken_place hr, List.length_append, ← Nat.mod_add_mod, h, Nat.zero_add]
  have lt := Nat.mod_lt z.length hr
  rw [← List.append_assoc, taken_append]
  split
  · rename_i e; rw [← hp, e, Nat.sub_zero, Nat.mod_self]; rfl
  · rw [Nat.mod_eq_of_lt (a := r - _) (by omega), ← Prod.eta (taken r (M ++ z)), soak_end _ (by simp; omega) (by omega),
      ← List.nil_append (List.replicate ..), xorAt_zeros, xorAt_nil]
theorem bytepad_length (hr : 0 < r) (X : Bytes) : (bytepad X r).length % r = 0 := by
  simp only [bytepad, List.length_append, List.length_replicate]
  generalize (Fips204.Keccak.leftEncode r).length + X.length = n
  have := Nat.mod_lt n hr
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod, show n % r + (r - n % r) = r by omega, Nat.mod_self]

def flow (r : ℕ) (A : State) : Xof := fun i => readByte (keccakF^[i / r + 1] A) (i % r)
theorem turn_past (f : State → State) (hr : 0 < r) (i : ℕ) :
    readByte (f^[(r + i) / r + 1] A) ((r + i) % r) = readByte (f^[i / r + 1] (f A)) (i % r) := by
  rw [Nat.add_div_left _ hr, Nat.add_mod_left, Function.iterate_succ_apply]
theorem flow_past (hr : 0 < r) : (flow r A).past r = flow r (keccakF A) := funext (turn_past keccakF hr)
theorem flow_first {i : ℕ} (h : i < r) : flow r A i = readByte (keccakF A) i := by
  simp only [flow, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.zero_add, Function.iterate_one]
theorem sponge_flow (hr : 0 < r) (d : Fin 256)
    (hd : BitVec.ofNat 64 (d + 0x80 : Fin 256) = BitVec.ofNat 64 d ^^^ BitVec.ofNat 64 (0x80 : Fin 256)) (M : Bytes) :
    sponge r d M = flow r (xorByte (xorByte (taken r M).1 (taken r M).2 d) (r - 1) 0x80) := funext fun i => by
  rw [sponge, absorb_pad hr d hd, flow, Function.iterate_succ_apply]

theorem digits_little : ∀ (m x : ℕ), x < 256 ^ m → (m = 0 ∨ 256 ^ (m - 1) ≤ x) →
    (Nat.digits 256 x).map (Fin.ofNat 256) = le m x
  | 0, x, h, _ => by rw [show x = 0 by simpa using h]; rfl
  | m + 1, x, h, h' => by
    have h' : 256 ^ m ≤ x := h'.resolve_left nofun
    have p : 0 < 256 ^ m := by positivity
    rw [Nat.digits_def' (by decide) (by omega), List.map_cons, Rust.le_succ,
      digits_little m (x / 256) (by rw [pow_succ] at h; omega) ?_]
    · exact congrArg (· :: _) (Fin.ext (Nat.mod_mod ..))
    · cases m with
      | zero => exact .inl rfl
      | succ m => exact .inr (by rw [pow_succ] at h'; show 256 ^ m ≤ _; omega)
theorem leftEncode_eq (x : ℕ) : Fips204.Keccak.leftEncode x = Code.leftEncode x := by
  by_cases h : x = 0
  · subst h; rw [Fips204.Keccak.leftEncode_form]; decide +kernel
  · have lt := Code.lt_digits x
    have le : 256 ^ (Code.digits x - 1) ≤ x := by
      have s : 0 < Nat.size x := Nat.size_pos.2 (by omega)
      rw [show 256 = 2 ^ 8 by rfl, ← pow_mul]
      exact Nat.lt_size.1 (by rw [Code.digits_size]; omega)
    have e := digits_little _ x lt (.inr le)
    have l : (Nat.digits 256 x).length = Code.digits x := by simpa using congrArg List.length e
    rw [Fips204.Keccak.leftEncode, Code.leftEncode_cons, if_neg h, List.map_cons, List.map_reverse, e, List.length_reverse, l]; rfl
theorem encoded_nil : encoded [] = [] := rfl
theorem encoded_cons (s : Bytes) (p : List Bytes) : encoded (s :: p) = Code.one s ++ encoded p := Code.encode_cons s p
theorem encoded_append (p p' : List Bytes) : encoded (p ++ p') = encoded p ++ encoded p' := List.flatMap_append
theorem encodeString_eq (s : Bytes) : encodeString s = encoded [s] := by
  rw [encoded_cons, encoded_nil, List.append_nil, encodeString, leftEncode_eq, Code.one]

def lanes (l : List U64) : State := Vector.ofFn fun i => (l[i.val]!).bv
theorem lane_lanes (l : List U64) {i : ℕ} (h : i < 25) : lane (lanes l) i = (l[i]!).bv := by simp [lane, lanes, h]
theorem lanes_set {l : List U64} (hl : l.length = 25) (i : ℕ) (v : U64) : lanes (l.set i v) = (lanes l).setIfInBounds i v.bv := by
  refine lane_ext fun j hj => ?_
  rw [lane_set, lane_lanes _ hj, lane_lanes _ hj]
  by_cases h : i = j
  · subst h; rw [if_pos ⟨rfl, hj⟩, getElem!_pos _ _ (by simpa [hl] using hj)]; simp
  · rw [if_neg (fun x => h x.1)]; simp [List.getElem!_eq_getElem?_getD, h]
theorem lanes_zero : lanes (List.replicate 25 0#u64) = Vector.replicate 25 0 := by decide
theorem lanes_word {l : List U64} (hl : l.length = 25) {v : U64} (a : Std.Array U8 8#usize) (hp : p % 8 = 0)
    (hv : v.bv = lane (lanes l) (p / 8) ^^^ (core.num.U64.from_le_bytes a).bv) :
    lanes (l.set (p / 8) v) = xorAt (lanes l) p (Rust.bytes a.val) := by
  obtain ⟨u, h1, h2⟩ := xorAt_word_aux (lanes l) (p / 8) (Rust.bytes a.val) (by simp)
  rw [show 8 * (p / 8) = p by omega] at h1
  rw [h1, lanes_set hl, hv, show u = (core.num.U64.from_le_bytes a).bv from
    BitVec.eq_of_getLsbD_eq fun j hj => by rw [h2 j hj, word_bit a j hj]]
end Refine.MoulinCore.Keccak
