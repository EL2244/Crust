import Aggregate.Circuit.Proof.Encoding.Agree
import Aggregate.Circuit.Proof.Shake.Steps
import Aggregate.Circuit.Statement.Shake
import Forms.ListForm
/-! The sponge of FIPS 202 on lists of bits over `keccakF`, the form in which the proofs compute, and its equality with
that of note 000014. -/

namespace Aggregate.Circuit.Rounds.Shake

open Aggregate.Circuit Aggregate.Circuit.Rounds.Zerocheck

/-- Reads a bit string `S` as a state array, as in FIPS 202 section 3.1.2: A[x, y, z] is bit 64 (5 y + x) + z of `S`. Bits
past the end of `S` read as false. -/
def toState (S : List Bool) : St := fun x y z => S.getD (64 * (5 * y.val + x.val) + z.val) false

/-- Writes a state array as a string of 1600 bits, as in FIPS 202 section 3.1.3. Bit i of the result is A[(i / 64) mod 5,
i / 320, i mod 64], so lanes come in order of x within each y. -/
def ofState (A : St) : List Bool :=
  (List.range 1600).map fun i => A (Fin.ofNat 5 (i / 64)) (Fin.ofNat 5 (i / 320)) (Fin.ofNat 64 i)

/-- Applies KECCAK-p[1600, 24], that is KECCAK-f[1600], to a string of 1600 bits. It converts the string to a state with
`toState`, runs `keccakF` and converts back with `ofState`. -/
def keccakP (S : List Bool) : List Bool := ofState (keccakF (toState S))

/-- The padding pad10*1(x, m) of FIPS 202 Algorithm 9. It returns a one bit, then j zero bits with j = (-m - 2) mod x,
then a one bit. -/
def pad101 (x m : ℕ) : List Bool := true :: (List.replicate ((x - (m + 2) % x) % x) false ++ [true])

/-- XORs two bit strings bit by bit. The result is as long as the shorter argument. -/
def xorBits (a b : List Bool) : List Bool := List.zipWith xor a b

/-- The absorbing phase of the sponge, steps 5 and 6 of FIPS 202 Algorithm 8. It starts from 1600 zero bits and, for each
of `n` blocks, XORs block i of `P` (its `r` bits from position i r) followed by 1600 - `r` zeros into the state, then
applies `f`. -/
def absorb (f : List Bool → List Bool) (r : ℕ) (P : List Bool) (n : ℕ) : List Bool :=
  (List.range n).foldl
    (fun S i => f (xorBits S (slice P (i * r) r ++ List.replicate (1600 - r) false)))
    (List.replicate 1600 false)

/-- The squeezing phase of the sponge for `k` blocks, steps 7 to 10 of FIPS 202 Algorithm 8. Each block outputs the first
`r` bits of the state and then applies `f` to it. -/
def squeeze (f : List Bool → List Bool) (r : ℕ) : ℕ → List Bool → List Bool
  | 0, _ => []
  | k + 1, S => S.take r ++ squeeze f r k (f S)

/-- SPONGE[f, pad, r](N, d) of FIPS 202 Algorithm 8. It pads `N` with `pad r` of its length, absorbs all whole blocks,
squeezes d / r + 1 blocks and keeps the first `d` bits. Squeezing more blocks than the standard's loop does gives the
same truncated output, since each block only extends it. -/
def sponge (f : List Bool → List Bool) (pad : ℕ → ℕ → List Bool) (r : ℕ) (N : List Bool) (d : ℕ) :
    List Bool :=
  let P := N ++ pad r N.length
  (squeeze f r (d / r + 1) (absorb f r P (P.length / r))).take d

/-- KECCAK[c] of FIPS 202 section 5.2: the sponge on KECCAK-p[1600, 24] with pad10*1 and rate 1600 - `c`. -/
def keccakC (c : ℕ) (N : List Bool) (d : ℕ) : List Bool := sponge keccakP pad101 (1600 - c) N d

/-- SHAKE256(M, d) of FIPS 202 section 6.2, as bits. It appends the four bits 1111 to `M` and runs KECCAK[512] for `d`
output bits. -/
def shake256Bits (M : List Bool) (d : ℕ) : List Bool := keccakC 512 (M ++ [true, true, true, true]) d

section
open Standards Standards.Fips202

theorem keccakP_lib (S : Vector Bool 1600) : keccakP S.toList = (KECCAK_p 1600 24 S).toList := by
  have g (l : List ℕ) (hl : ∀ i ∈ l, i < 24) (A : St) : array (l.foldl (fun A i => rnd A (RC.getD i 0)) A) =
      l.foldl (fun (B : StateArray 1600) (i : ℕ) => Rnd B i) (array A) := by
    induction l generalizing A with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldl_cons, List.foldl_cons, ih (fun j hj => hl j (by simp [hj])), rnd_eq _ (hl i (by simp))]
      exact congrArg (l.foldl _) (StateArray.ext fun x y z => get_array ..)
  have o (A : St) : ofState A = (toBitString (array (b := 1600) A)).toList :=
    List.ext_getElem (by simp [ofState]) fun i hi _ => by
      have : i < 1600 := by simpa [ofState] using hi
      rw [Vector.getElem_toList, getElem_toBitString _ (Fin.ofNat 5 (i / 64)) (Fin.ofNat 5 (i / 320)) (Fin.ofNat 64 i) i
        (by simp [w]; omega), get_array]
      simp [ofState]
  have t : array (toState S.toList) = toStateArray S := StateArray.ext fun x y z => by
    have := x.isLt; have := y.isLt; have : z.val < 64 := z.isLt
    refine (get_array ..).trans (.trans ?_ (get_array ..).symm)
    simp [toState, w, show 64 * (5 * y.val + x.val) + z.val < 1600 by omega]
  rw [keccakP, o, keccakF, show Zerocheck.RC = (List.range 24).map (Zerocheck.RC.getD · 0) by decide, List.foldl_map,
    g _ (by simp), t, KECCAK_p_eq, show fromTo _ _ = (List.range 24).map (fun i : ℕ => (i : ℤ)) by decide +kernel, List.foldl_map]

theorem keccakC_lib (c : ℕ) (N : Bits) (d : ℕ) (h : 0 < c ∧ c < 1600) : keccakC c N d = (KECCAK c N d h).toList := by
  have : NeZero (1600 - c) := ⟨by omega⟩
  have p (m) : pad101 (1600 - c) m = pad10s1 (1600 - c) m := by
    generalize 1600 - c = x at this
    have hx := Nat.pos_of_neZero x
    have := Nat.mod_lt (m + 2) hx
    have := Nat.div_add_mod (m + 2) x
    have e : (-m - 2 : ℤ) = (x - (m + 2) % x : ℕ) + x * (-((m + 2) / x : ℕ) - 1) := by
      rw [Int.mul_sub, Int.mul_neg, ← Int.natCast_mul]; omega
    simp only [pad101, pad10s1, val_mod]
    rw [e, Int.add_mul_emod_self_left, ← Int.natCast_emod, Int.toNat_natCast]; simp
  have sq (k) (S : Vector Bool 1600) (Z) (hk : d ≤ Z.length + (1600 - c) * (k + 1)) :
      (Z ++ Shake.squeeze keccakP (1600 - c) (k + 1) S.toList).take d =
        (Fips202.squeeze (KECCAK_p 1600 24) (1600 - c) d (by omega) S Z).toList := by
    induction k generalizing S Z with
    | zero | succ k ih =>
      rw [Fips202.squeeze, Shake.squeeze, ← List.append_assoc, keccakP_lib]
      split
      · exact List.take_append_of_le_length ‹_›
      · first | (simp at *; omega) | exact ih _ _ (by simp [Nat.mul_succ] at *; omega)
  have := Nat.lt_mul_div_succ d (show 0 < 1600 - c by omega)
  rw [KECCAK, Agree.SPONGE_eq, ← sq (d / (1600 - c)) _ _ (by simp; omega), Agree.toList_absorb keccakP_lib]
  simp only [keccakC, sponge, Shake.absorb, p, List.foldl_map, Nat.mul_comm (1600 - c)]; rfl

theorem octets_lib {ℓ} (X : Vector Bool (8 * ℓ)) : Lib.octets (bytesOfBitsLsb X) = bitsToBytes X.toList :=
  eq_bitsToBytes (bitsOfBytesLsb_bytesOfBitsLsb X)

theorem shake256_form (M : List Bool) (ℓ : ℕ) : shake256 M ℓ = bitsToBytes (shake256Bits M (8 * ℓ)) := by
  delta shake256; rewrite [Seal.wrap_eq]
  exact (octets_lib _).trans (congrArg _ (keccakC_lib 512 _ _ (by decide)).symm)
end

attribute [eqns shake256_form] shake256

@[simp] theorem ofState_length (A : St) : (ofState A).length = 1600 := by simp [ofState]

@[simp] theorem keccakP_length (S : List Bool) : (keccakP S).length = 1600 := ofState_length _

theorem foldl_length {β : Type} (g : List Bool → β → List Bool) (hg : ∀ S i, (g S i).length = 1600) :
    ∀ (l : List β) (S : List Bool), S.length = 1600 → (l.foldl g S).length = 1600
  | [], _, h => h
  | i :: l, S, _ => foldl_length g hg l (g S i) (hg S i)

theorem absorb_length (r : ℕ) (P : List Bool) (n : ℕ) : (absorb keccakP r P n).length = 1600 :=
  foldl_length _ (fun _ _ => keccakP_length _) _ _ (List.length_replicate ..)

theorem squeeze_length (r : ℕ) (hr : r ≤ 1600) :
    ∀ (k : ℕ) (S : List Bool), S.length = 1600 → (squeeze keccakP r k S).length = k * r
  | 0, _, _ => by simp [squeeze]
  | k + 1, S, hS => by
      rw [squeeze, List.length_append, squeeze_length r hr k _ (keccakP_length _), List.length_take, hS,
        Nat.min_eq_left hr, Nat.succ_mul, Nat.add_comm]

theorem squeeze_prefix (r : ℕ) : ∀ (k k' : ℕ) (S : List Bool), k ≤ k' →
    squeeze keccakP r k S <+: squeeze keccakP r k' S
  | 0, _, _, _ => by simp [squeeze]
  | k + 1, 0, _, h => absurd h (by omega)
  | k + 1, k' + 1, S, h => by
      rw [squeeze, squeeze]
      exact (List.prefix_append_right_inj _).2 (squeeze_prefix r k k' _ (by omega))

theorem shake256Bits_length (M : List Bool) (d : ℕ) : (shake256Bits M d).length = d := by
  unfold shake256Bits keccakC sponge
  simp only
  rw [List.length_take, squeeze_length _ (by norm_num) _ _ (absorb_length _ _ _), Nat.min_eq_left]
  have := Nat.lt_div_mul_add (a := d) (b := 1600 - 512) (by norm_num)
  rw [Nat.succ_mul]; omega

theorem shake256Bits_prefix (M : List Bool) {d d' : ℕ} (h : d ≤ d') :
    shake256Bits M d = (shake256Bits M d').take d := by
  unfold shake256Bits keccakC sponge
  simp only
  set S := absorb keccakP (1600 - 512) _ _
  have hp := squeeze_prefix (1600 - 512) (d / (1600 - 512) + 1) (d' / (1600 - 512) + 1) S
    (by have := Nat.div_le_div_right (c := 1600 - 512) h; omega)
  rw [List.take_take, Nat.min_eq_left h]
  obtain ⟨t, ht⟩ := hp
  rw [← ht, List.take_append_of_le_length]
  rw [squeeze_length _ (by norm_num) _ _ (absorb_length _ _ _)]
  have := Nat.lt_div_mul_add (a := d) (b := 1600 - 512) (by norm_num)
  rw [Nat.succ_mul]; omega

theorem bitsToBytes_take (y : List Bool) (m n : ℕ) (hy : y.length = m * 8) (hn : n ≤ m) :
    bitsToBytes (y.take (8 * n)) = (bitsToBytes y).take n := by
  rw [bitsToBytes_eq _ n (by rw [List.length_take, hy]; omega), bitsToBytes_eq _ m hy, ← List.map_take,
    List.take_range, Nat.min_eq_left hn]
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.1 hj
  congr 2
  simp only [slice, List.drop_take, List.take_take]
  congr 1
  omega

theorem isXof : Ring.IsXof shake256 where
  len s n := by
    rw [shake256, bitsToBytes_length, shake256Bits_length]; omega
  pre s n m h := by
    rw [shake256, shake256, shake256Bits_prefix s (Nat.mul_le_mul_left 8 h)]
    exact bitsToBytes_take _ m n (by rw [shake256Bits_length]; ring) h

end Aggregate.Circuit.Rounds.Shake
