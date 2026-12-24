import Spec.Real
import Proof.Twin.Sponge
/-! # The sponge on natural numbers in continuation form, which the kernel evaluates quickly -/
namespace PQ.Fast
open Spec Spec.Keccak

/-- Evaluates `x` before it is passed on. -/
noncomputable def now (x : Nat) (k : Nat → Bool) : Bool := Nat.rec (k 0) (fun n _ => k n.succ) x

theorem now_eq (x k) : now x k = k x := by cases x <;> rfl

def rot (x n : Nat) : Nat := ((x.shiftLeft n).mod 18446744073709551616).lor (x.shiftRight (Nat.sub 64 n))
def andn (x y : Nat) : Nat := (x.xor 18446744073709551615).land y

theorem xor_nat (a b : Lane) : a.toNat.xor b.toNat = (a ^^^ b).toNat := (BitVec.toNat_xor a b).symm

theorem rot_nat (a : Lane) {n : Nat} (h : n < 64) : rot a.toNat n = (a.rotateLeft n).toNat := by
  rw [BitVec.rotateLeft_def, Nat.mod_eq_of_lt h, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]; rfl

theorem andn_nat (a b : Lane) : andn a.toNat b.toNat = (~~~a &&& b).toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_and, BitVec.toNat_xor]; rfl

abbrev Rest := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool

noncomputable def turn (rc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : Nat) (k : Rest) : Bool :=
  now ((((a0.xor a5).xor a10).xor a15).xor a20) fun c0 =>
  now ((((a1.xor a6).xor a11).xor a16).xor a21) fun c1 =>
  now ((((a2.xor a7).xor a12).xor a17).xor a22) fun c2 =>
  now ((((a3.xor a8).xor a13).xor a18).xor a23) fun c3 =>
  now ((((a4.xor a9).xor a14).xor a19).xor a24) fun c4 =>
  now (c4.xor (rot c1 1)) fun d0 =>
  now (c0.xor (rot c2 1)) fun d1 =>
  now (c1.xor (rot c3 1)) fun d2 =>
  now (c2.xor (rot c4 1)) fun d3 =>
  now (c3.xor (rot c0 1)) fun d4 =>
  now (rot (a0.xor d0) 0) fun b0 => now (rot (a6.xor d1) 44) fun b1 => now (rot (a12.xor d2) 43) fun b2 => now (rot (a18.xor d3) 21) fun b3 => now (rot (a24.xor d4) 14) fun b4 =>
  now (rot (a3.xor d3) 28) fun b5 => now (rot (a9.xor d4) 20) fun b6 => now (rot (a10.xor d0) 3) fun b7 => now (rot (a16.xor d1) 45) fun b8 => now (rot (a22.xor d2) 61) fun b9 =>
  now (rot (a1.xor d1) 1) fun b10 => now (rot (a7.xor d2) 6) fun b11 => now (rot (a13.xor d3) 25) fun b12 => now (rot (a19.xor d4) 8) fun b13 => now (rot (a20.xor d0) 18) fun b14 =>
  now (rot (a4.xor d4) 27) fun b15 => now (rot (a5.xor d0) 36) fun b16 => now (rot (a11.xor d1) 10) fun b17 => now (rot (a17.xor d2) 15) fun b18 => now (rot (a23.xor d3) 56) fun b19 =>
  now (rot (a2.xor d2) 62) fun b20 => now (rot (a8.xor d3) 55) fun b21 => now (rot (a14.xor d4) 39) fun b22 => now (rot (a15.xor d0) 41) fun b23 => now (rot (a21.xor d1) 2) fun b24 =>
  k ((b0.xor (andn b1 b2)).xor rc) (b1.xor (andn b2 b3)) (b2.xor (andn b3 b4)) (b3.xor (andn b4 b0)) (b4.xor (andn b0 b1))
    (b5.xor (andn b6 b7)) (b6.xor (andn b7 b8)) (b7.xor (andn b8 b9)) (b8.xor (andn b9 b5)) (b9.xor (andn b5 b6))
    (b10.xor (andn b11 b12)) (b11.xor (andn b12 b13)) (b12.xor (andn b13 b14)) (b13.xor (andn b14 b10)) (b14.xor (andn b10 b11))
    (b15.xor (andn b16 b17)) (b16.xor (andn b17 b18)) (b17.xor (andn b18 b19)) (b18.xor (andn b19 b15)) (b19.xor (andn b15 b16))
    (b20.xor (andn b21 b22)) (b21.xor (andn b22 b23)) (b22.xor (andn b23 b24)) (b23.xor (andn b24 b20)) (b24.xor (andn b20 b21))

noncomputable def turns (k : Rest) (l : List Nat) : Rest :=
  List.rec k (fun rc _ r a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 => turn rc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 r) l

def gather (k : State → Bool) : Rest := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 =>
  k (List.map (BitVec.ofNat 64) [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])

theorem turns_eq (k : State → Bool) : ∀ (l : List Lane) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : Lane),
    turns (gather k) (l.map (·.toNat)) a0.toNat a1.toNat a2.toNat a3.toNat a4.toNat a5.toNat a6.toNat a7.toNat a8.toNat a9.toNat a10.toNat a11.toNat a12.toNat a13.toNat a14.toNat a15.toNat a16.toNat a17.toNat a18.toNat a19.toNat a20.toNat a21.toNat a22.toNat a23.toNat a24.toNat =
      k (l.foldl round [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [turns, gather]
  | rc :: l, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24 => by
    show turn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (turns _ _) = _
    simp only [turn, now_eq, xor_nat, andn_nat, rot_nat, Nat.reduceLT, turns_eq k l]
    rfl

/-- Passes the permuted state to `k`. -/
noncomputable def permuted : State → (State → Bool) → Bool
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24], k =>
    turns (gather k) (roundConstants.map (·.toNat)) a0.toNat a1.toNat a2.toNat a3.toNat a4.toNat a5.toNat a6.toNat a7.toNat a8.toNat a9.toNat a10.toNat a11.toNat a12.toNat a13.toNat a14.toNat a15.toNat a16.toNat a17.toNat a18.toNat a19.toNat a20.toNat a21.toNat a22.toNat a23.toNat a24.toNat
  | a, k => k (permute a)

theorem permuted_eq (a k) : permuted a k = k (permute a) := by
  unfold permuted; split
  · rw [Twin.permute_real]; exact turns_eq ..
  · rfl

noncomputable def soak (rate : Nat) : Nat → List Byte → State → (State → Bool) → Bool
  | 0, _, a, k => k a
  | n + 1, p, a, k => permuted (List.zipWith (· ^^^ ·) a (lanes (p.take rate))) fun a => soak rate n (p.drop rate) a k

theorem soak_eq (rate : Nat) : ∀ n p a k, soak rate n p a k =
    k ((List.range n).foldl (fun a i => absorbBlock a ((p.drop (rate * i)).take rate)) a)
  | 0, _, _, _ => rfl
  | n + 1, p, a, k => by
    simp only [soak, permuted_eq, soak_eq rate n, List.range_succ_eq_map, List.foldl_cons, List.foldl_map, List.drop_drop,
      Nat.mul_zero, List.drop_zero, Nat.mul_succ, Nat.add_comm rate]
    rfl

noncomputable def pour (rate : Nat) : Nat → State → (List Byte → Bool) → Bool
  | 0, a, k => k (take (byte a) rate)
  | n + 1, a, k => permuted a fun b => pour rate n b fun l => k (take (byte a) rate ++ l)

theorem pour_eq (rate : Nat) : ∀ n a k, pour rate n a k = k (blocks rate (n + 1) a)
  | 0, _, _ => by simp [pour, blocks]
  | n + 1, a, k => by rw [pour, permuted_eq, pour_eq rate n]; rfl

/-- Passes the first `n` bytes of the sponge to `k`. -/
noncomputable def hashed (rate : Nat) (suffix : Byte) (m : List Byte) (n : Nat) (k : List Byte → Bool) : Bool :=
  let p := pad rate suffix m
  soak rate (p.length / rate) p zero fun a => pour rate (n / rate) a fun l => k (l.take n)

theorem hashed_eq {rate : Nat} (h : 0 < rate) (suffix m n k) : hashed rate suffix m n k = k (take (sponge rate suffix m) n) := by
  simp only [hashed, soak_eq, pour_eq, ← spongeTake_eq h]; rfl

end PQ.Fast
