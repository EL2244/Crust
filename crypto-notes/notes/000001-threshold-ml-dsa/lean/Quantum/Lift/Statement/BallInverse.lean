import Common.Tools.ChallengeLaw
import Common.Tools.Challenge
/-! # An answer of the hash with a given challenge, from uniform bytes

The reduction of Quantum/Lift/Statement/TwoStep gives a short string an answer of the hash whose challenge, by SampleInBall,
is a given c. This file writes that draw as a map of one uniform answer o' of 256 bytes. It serves this one kind of
private cell. Quantum/Lift/Statement/Cells has the cells with a given label, and Alone joins both kinds to the reduction.

SampleInBall reads eight bytes of signs and then, for each step t from 207 to 255, skips the bytes above t and accepts the
next one. The map keeps what o' does not use for c: the skipped bytes, the bytes after the last step and the 15 unused
sign bits. It reads the 49 accepted bytes as one number below 256!/207!, in mixed radix (t + 1), and its remainder modulo 49!
in mixed radix (1, 2, .., 49) as the choices of a shuffle that runs backward from c. Going from t = 255 down to 207, the
choice at t picks one of the t - 206 places where the present vector is not 0, takes it as the accepted byte of step t
with the sign there, and undoes the step. The accepted bytes and used sign bits are then written in place. If the bytes
of o' run out, the map returns o'. That case comes from the cut to 256 bytes in Common/MLDSA, where the standard reads on.

For c in Ball, each answer with the challenge c comes from exactly #Ball answers whose bytes suffice. So the mass of each
output is at least 1 - 2^-400 times that of a uniform answer given its challenge. Quantum.Mixed asks this at every cell,
and it fails at some vector outside Ball (NeedsBall), so cells with another c must keep their distribution or never be read.

The map is a computable function, with no call, no draw and no choice. The proofs use sample, whose vectors are functions
and which is slow to run. The program is bytes, which holds them as tables (AsTables). By reading, it makes three passes over
248 bytes, 49 scans and 50 copies of 256 places, and under 3,000 products and divisions on numbers below 2^386 (Small). No claim counts
these steps. In superposition it must be a reversible circuit of fixed shape, which also erases its work. By estimate, it takes one more scan for each read at a
place that depends on the data. squeezeLE, steps and idx are in Common/Tools/ChallengeStream, swapOut in ChallengeCount and
Suffices in ChallengeLaw, and Challenge.tie joins that loop to Common.sampleInBall. -/
namespace Common.BallInverse
open Finset Challenge

/-- The accepted bytes of the stream s for the steps is, if the stream suffices. -/
def accepted : List (Fin 256) → List Byte → Option (List Byte)
  | [], _ => some []
  | i :: is, s => match squeezeLE i s with
    | none => none
    | some (j, r) => (accepted is r).map (j :: ·)
/-- The stream with its accepted bytes replaced by the bytes b, one for each step. The other bytes stay. -/
def refill : List (Fin 256) → List Byte → List Byte → List Byte
  | [], s, _ => s
  | _ :: _, [], _ => []
  | i :: is, j :: r, b => if j > i then j :: refill (i :: is) r b else b.headD j :: refill is r b.tail
/-- The places of c that are not 0, in increasing order. -/
def places (c : Fin 256 → ℤ) : List (Fin 256) := (List.finRange 256).filter fun p => c p ≠ 0
/-- The shuffle backward from c over the steps 207, .., 206 + n, with the choices k: the accepted bytes and the signs of
these steps, in the order of the steps. -/
def back : ℕ → (Fin 256 → ℤ) → (ℕ → ℕ) → List Byte × List Bool
  | 0, _, _ => ([], [])
  | n + 1, c, k =>
    let j := (places c).getD (k n) 0
    let r := back n (swapOut (idx (207 + n)) j c) k
    (r.1 ++ [j], r.2 ++ [decide (c j = -1)])
/-- The first 49 sign bits of eight bytes replaced by bs. -/
def setSigns (z : Fin 8 → Byte) (bs : ℕ → Bool) : Fin 8 → Byte :=
  fun i => ⟨Nat.ofBits fun t : Fin 8 => if 8 * i.val + t.val < 49 then bs (8 * i.val + t.val) else (z i).val.testBit t,
    Nat.ofBits_lt_two_pow _⟩
theorem radix₁ : ∏ m : Fin 49, (208 + m.val) = Nat.choose 256 49 * Nat.factorial 49 := by
  rw [Fin.prod_univ_eq_prod_range (fun m => 208 + m), Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
theorem radix₂ : ∏ m : Fin 49, (m.val + 1) = Nat.factorial 49 := by
  rw [Fin.prod_univ_eq_prod_range (fun m => m + 1), Finset.prod_range_add_one_eq_factorial]
/-- The choices of the shuffle, read from the accepted bytes a, and what the bytes hold beyond them. -/
def split (a : List Byte) : Fin (Nat.choose 256 49) × ((m : Fin 49) → Fin (m.val + 1)) :=
  let d : (m : Fin 49) → Fin (208 + m.val) := fun m => ⟨(a.getD m 0).val % (208 + m.val), Nat.mod_lt _ (by omega)⟩
  let qr := finProdFinEquiv.symm (Fin.cast radix₁ (finPiFinEquiv d))
  (qr.1, finPiFinEquiv.symm (Fin.cast radix₂.symm qr.2))
/-- The sampler. -/
def sample (c : Fin 256 → ℤ) (o : Out) : Out :=
  let z : Fin 8 → Byte := fun i => o (Fin.castAdd 248 i)
  let s : List Byte := List.ofFn fun i : Fin 248 => o (Fin.natAdd 8 i)
  match accepted (steps 207 49) s with
  | none => o
  | some a =>
    let k := (split a).2
    let r := back 49 c fun m => if h : m < 49 then (k ⟨m, h⟩).val else 0
    fun i => (List.ofFn (setSigns z fun m => r.2.getD m false) ++ refill (steps 207 49) s r.1).getD i 0

/-- The same shuffle, with the vector held as a table. -/
def backTable : ℕ → Vector ℤ 256 → (ℕ → ℕ) → List Byte × List Bool
  | 0, _, _ => ([], [])
  | n + 1, v, k =>
    let j := (places fun p => v[p]).getD (k n) 0
    let r := backTable n (Vector.ofFn (swapOut (idx (207 + n)) j fun p => v[p])) k
    (r.1 ++ [j], r.2 ++ [decide (v[j] = -1)])
/-- The sampler as a program, with its output as a list. -/
def bytes (c : Fin 256 → ℤ) (o : Out) : List Byte :=
  let z : Fin 8 → Byte := fun i => o (Fin.castAdd 248 i)
  let s : List Byte := List.ofFn fun i : Fin 248 => o (Fin.natAdd 8 i)
  match accepted (steps 207 49) s with
  | none => List.ofFn o
  | some a =>
    let k := (split a).2
    let r := backTable 49 (Vector.ofFn c) fun m => if h : m < 49 then (k ⟨m, h⟩).val else 0
    List.ofFn (setSigns z fun m => r.2.getD m false) ++ refill (steps 207 49) s r.1

open Classical
/-- The program computes the sampler. -/
def AsTables : Prop := ∀ c o (i : Fin 256), (bytes c o).getD i 0 = sample c o i
/-- The output has the challenge c and bytes that suffice. -/
def Lands : Prop := ∀ c ∈ Ball, ∀ o, Suffices o → Suffices (sample c o) ∧ Common.sampleInBall (sample c o) = c
/-- Each answer with the challenge c is the output at exactly #Ball answers whose bytes suffice. -/
def Fibres : Prop := ∀ c ∈ Ball, ∀ o, Common.sampleInBall o = c → #{o' | Suffices o' ∧ sample c o' = o} = #Ball
/-- An answer whose challenge lies in Ball has bytes that suffice. -/
def Full : Prop := ∀ o, Common.sampleInBall o ∈ Ball → Suffices o
/-- At each point the sampler's mass is at least 1 - 2^-400 times that of a uniform answer given the challenge c. -/
def Near : Prop := ∀ c ∈ Ball, ∀ o,
  (1 - 1 / 2 ^ 400) * (given (unif Out) (Common.sampleInBall · = c) o).toReal ≤ ((unif Out).map (sample c) o).toReal
/-- The size of the numbers in split. -/
def Small : Prop := Nat.choose 256 49 * Nat.factorial 49 < 2 ^ 386
/-- The zero answer suffices. The answer with all bytes 255 does not, and the output there misses each challenge, so the
sampler is not exact. -/
def Misses : Prop := Suffices 0 ∧ ¬ Suffices (fun _ => 255) ∧ ∀ c ∈ Ball, Common.sampleInBall (sample c fun _ => 255) ≠ c
/-- The inequality of Near fails for some vector outside Ball. -/
def NeedsBall : Prop := ¬ ∀ c o,
  (1 - 1 / 2 ^ 400) * (given (unif Out) (Common.sampleInBall · = c) o).toReal ≤ ((unif Out).map (sample c) o).toReal
def Claim : Prop := AsTables ∧ Lands ∧ Fibres ∧ Full ∧ Near ∧ Small ∧ Misses ∧ NeedsBall
end Common.BallInverse
