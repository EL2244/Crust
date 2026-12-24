import Graupel.Statement.Circuit.Slots
/-! # Graupel's circuit: operations on ciphertexts, as steps of a program

The file first gives the public constants and the means to write a program. From `down` on it transcribes the
operations of the reference code on ciphertexts. An operation writes steps of a `Program`, one for each new wire, and
it returns a record of the result. A record holds the wire, its level, the power e of the plaintext modulus π ^ e, and
the known unit by which the plaintext is multiplied. Records read neither the streams nor the choice of constants. So
the kinds of the steps and the wires that they read are the same for all blocks, and only their constants differ.
Apart from the steps that read a row, a step names a level only if it divides, and no step names a count of special
primes. A run chooses these within the rules of the steps.

A public constant may be any element with the right values at the slots. `Short` holds one choice for each such
constant, and `Short.Fits` says that the values are right. Plain sums and differences, and the product with the square
root of -7, use fixed elements. That the constants of the reference code fit is part of the premise
`Evaluator.RunsCircuit`. A step `cover` lets a run replace the exact noise bound by a larger one, such as the bound
that the code stores. -/
noncomputable section
namespace Graupel.Proof.Noise.Slots
open Function Graupel.Proof.Rows
open Graupel (Streams)

/-- The values `f` and `g` agree modulo 769 ^ e at each slot. -/
def Near (e : ℕ) (f g : Values) : Prop := (769 : Values) ^ e ∣ f - g
/-- A choice of ring elements for the public constants: scalars and plaintexts modulo π ^ e, plaintexts with the same
values on all slot rows, and the factors that hold the block's streams. -/
structure Short where
  (scalar : ℕ → ZMod P4 → RingSk) (plain : ℕ → Values → RingSk) (equal : (Fin 256 → PairRing) → RingSk) (stream : (Fin 256 → SlotField) → RingSk)
/-- The chosen elements have the right values: modulo π ^ e for scalars and plaintexts, modulo 769 ^ 4 for plaintexts with
equal rows, and modulo 769 for streams. No bound on their size is asked, since the noise rules read the elements
themselves. -/
structure Short.Fits (C : Short) : Prop where
  (scalar : ∀ e k, Rows.tp ^ e ∣ C.scalar e k - k.val) (plain : ∀ e f, Near e (slots (C.plain e f)) f)
  (equal : ∀ f s, slots (C.equal f) s = f s.2.2) (stream : ∀ h s, FieldP2.toSlot (low (slots (C.stream h) s)) = h s.2.2)
/-- A choice of constants and the streams of a block. -/
structure Env where (C : Short) (α : Streams)
/-- A public constant, which may depend on the choice and on the streams. -/
abbrev Const := Env → RingSk

/-- A step whose constants depend on the choice and the streams, while the wires that it reads do not. -/
structure Line where (step : Env → Step) (reads : List ℕ) (same : ∀ E, (step E).inputs = reads)
/-- A piece of a program: from the number of the next free wire to a result and the lines written. -/
def Build (β : Type) := ℕ → β × List Line
instance : Monad Build where
  pure b _ := (b, [])
  bind m f n := let x := m n; let y := f x.1 (n + x.2.length); (y.1, x.2 ++ y.2)
/-- Writes one line and returns its wire. -/
def write (l : Line) : Build ℕ := fun n => (n, [l])
/-- Writes a step that has no such constants. -/
def emit (t : Step) : Build ℕ := write ⟨fun _ => t, t.inputs, fun _ => rfl⟩
/-- Writes the sum of wires times constants, plus the constant `k0`. -/
def combine (t : List (ℕ × Const)) (k0 : Const) : Build ℕ :=
  write ⟨fun E => .sum (t.map fun x => (x.1, x.2 E)) (k0 E), t.map (·.1), fun _ => by simp [Step.inputs]⟩
/-- Writes the step that turns the part of a wire's value on the seed rows into a noise bound, where `a` gives the factors
of that part. The ciphertext is not changed. -/
def absorb (x : ℕ) (a : Fin 8 → Fin 48 → Const) : Build ℕ := write ⟨fun E => .absorb x fun g b => a g b E, [x], fun _ => rfl⟩
/-- Writes the pieces `f 0`, `f 1` and so on in turn, and collects their results. -/
def each {β : Type} : {n : ℕ} → (Fin n → Build β) → Build (Fin n → β)
  | 0, _ => pure Fin.elim0
  | _ + 1, f => do let b ← f 0; pure (Fin.cons b (← each fun i => f i.succ))
/-- Runs `f 0` to `f (n - 1)` in turn, each on the result of the one before. -/
def loop {β : Type} (f : ℕ → β → Build β) (b : β) : ℕ → Build β
  | 0 => pure b
  | n + 1 => do f n (← loop f b n)

/-- The units modulo 769 ^ 4. -/
abbrev U := (ZMod P4)ˣ
/-- The record of a ciphertext: its wire, its level, the unit by which its plaintext is multiplied, and the power `e` of
π. -/
structure Ct where (wire level : ℕ) (factor : U) (e : ℕ)
open Classical in
/-- The unit with the value `n`, or 1 if `n` is no unit. -/
def unitOf (n : ℕ) : U := if h : IsUnit (n : ZMod P4) then h.unit else 1
/-- The product of the top `d` primes of level `l`, as a unit. -/
def gone (l d : ℕ) : U := unitOf (dropped l d).prod
/-- Lets the noise bound of the wire grow. The ciphertext is not changed. -/
def cover (a : Ct) : Build Ct := do pure { a with wire := ← emit (.cover a.wire) }
/-- Turns the terms on images of sk into a plain noise bound. The ciphertext is not changed. -/
def flat (a : Ct) : Build Ct := do pure { a with wire := ← emit (.fold a.wire) }

/-- Divides by the special primes that the wire carries and by the top `d` primes of its level, with rounding. The unit is
divided by these `d` primes. -/
def down (a : Ct) (d : ℕ) : Build Ct := do
  cover ⟨← emit (.down a.wire a.e a.level d), a.level - d, a.factor / gone a.level d, a.e⟩
/-- Drops `d` levels, after `flat`. -/
def rescale (a : Ct) (d : ℕ) : Build Ct := do down (← flat a) d
/-- Applies the automorphism of the key `n`, switches by that key and divides by the special primes. For the key from sk
to ok it is the switch alone. -/
def apply (a : Ct) (n : Name) : Build Ct := do down { a with wire := ← emit (.image a.wire n) } 0
/-- The sum of ciphertexts times public constants, plus the constant `k0`. The record of the result takes its level, unit
and power from the record `a`. -/
def ptdot (a : Ct) (t : List (Ct × Const)) (k0 : Const := 0) : Build Ct := do
  cover { a with wire := ← combine (t.map fun x => (x.1.wire, x.2)) k0 }
/-- The same ciphertext at the level `l`, with no division. -/
def truncate (a : Ct) (l : ℕ) : Build Ct := ptdot { a with level := l } [(a, 1)]
/-- The sum at the lower of the two levels, with the unit and power of `a`. -/
def add (a b : Ct) : Build Ct := ptdot { a with level := min a.level b.level } [(a, 1), (b, 1)]
/-- The difference at the lower of the two levels, with the unit and power of `a`. -/
def sub (a b : Ct) : Build Ct := ptdot { a with level := min a.level b.level } [(a, 1), (b, -1)]
/-- A linear combination of plaintexts with the constant term `k0`. Each scalar is adjusted so that the result has the
unit `f`, and it is taken modulo π ^ n. The result has the level `l` and the power `e`. -/
def lincomb (t : List (Ct × ZMod P4)) (k0 : ZMod P4) (l : ℕ) (f : U) (e n : ℕ) : Build Ct :=
  ptdot ⟨0, l, f, e⟩ (t.map fun x => (x.1, fun E => E.C.scalar n (x.2 * (f / x.1.factor : U)))) fun E => E.C.scalar n (k0 * f)
/-- Applies `flat` to both ciphertexts of each pair and lists their wires. -/
def folds : List (Ct × Ct) → Build (List (ℕ × ℕ))
  | [] => pure []
  | x :: t => do let a ← flat x.1; let b ← flat x.2; pure ((a.wire, b.wire) :: (← folds t))
/-- The sum of the products of the pairs `t` with one relinearization by the key `n`, plus `rest` if it is given. The sum
is recorded at the level `l` with the unit `f` and the power `e`, and it is then divided by the special primes and by
`d` more primes. -/
def mulSum (t : List (Ct × Ct)) (rest : Option Ct) (l : ℕ) (f : U) (e : ℕ) (n : Name) (d : ℕ) : Build Ct := do
  let p ← emit (.product (← folds t) n)
  match rest with
  | none => down ⟨p, l, f, e⟩ d
  | some y => do
    let x ← emit (.extend (← flat y).wire)
    down ⟨← combine [(p, 1), (x, 1)] 0, l, f, e⟩ d
/-- The dealt relinearization key, at level 29. -/
def rk : Name := .dealt 0
/-- The derived relinearization key, at level 18. -/
def mid : Name := .made 0
/-- The product of two ciphertexts at the lower of their levels, which then drops `d` levels. -/
def mul (a b : Ct) (d : ℕ) (n : Name := mid) : Build Ct :=
  mulSum [(a, b)] none (min a.level b.level) (a.factor * b.factor) a.e n d
/-- Multiplies a ciphertext modulo π by π ^ (-3) and reads it modulo π ^ 4, where the upper digits of the plaintext are
unknown. The record gets the unit 1, which the program's inputs to this step have. -/
def widen (a : Ct) : Build Ct := do pure ⟨← emit (.widen a.wire 3), a.level, 1, 4⟩
/-- Reads a ciphertext modulo π as one modulo π ^ 4 whose plaintext is π ^ 3 times the old one. The ciphertext is not
changed. -/
def raise (a : Ct) : Build Ct := do cover { a with wire := ← emit (.raise a.wire 3), e := 4 }
/-- The plaintext modulo π ^ e with the integer value `v s` at the slot `s`. -/
def plain (e : ℕ) (v : Slot → ZMod P4) : Const := fun E => E.C.plain e fun s => ⟨v s, 0⟩
end Graupel.Proof.Noise.Slots
