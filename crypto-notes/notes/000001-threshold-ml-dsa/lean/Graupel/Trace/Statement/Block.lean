import Graupel.Trace.Statement.List.Program
open Graupel.Proof.Rows
/-! # The program of a block as a list of calls: claims

The claims let a test outside Lean run the program of a block beside an implementation. They speak of one list, `lines`,
which `Graupel/Trace/Statement/List` writes out and `Graupel/Trace/Printer` prints.
- `Listed`: the list unfolds to the program for each choice of constants and streams, its counts of special primes follow
  a stated rule, and some run has the listed shapes.
- `Summed` and `Coded`: the numbers of the list have a stated digest, and no other list has these numbers. A change of
  one number to another below 2 ^ 127 - 1 moves the digest (`Moved`, among the witnesses). Beyond this, that a file with
  the digest holds the list is a heuristic against slips, since other lists share the digest (`Shared`).
- `Passed` and `Taken`: elements are `Tested` just if they are the constants of one choice that fits. `Numbers` puts the
  tests on coefficients.
- `Joined`: with tested elements in the place of the constants, the list is the program on the blocks that were tested.

Limits. A test meets one table and one block, while the premise `Evaluator.RunsCircuit` speaks of all tables and blocks
(`Graupel/Trace/Statement/Lift` restates it with the list). No claim speaks of code, a size, a noise bound or a block that
passes. Of the nine fields of `Made`, which the premise reads, the list serves `runs` and `final`. Left out are the 45
rotations that make the seed ciphertexts, the switches that derive 17 keys, the cut of the nonces' ciphertexts into
eight parts, the rules that carry a noise bound, and the last stage, of which `Graupel/Trace/Statement/Last` lists a part.
A test has to write these from their definitions in `Graupel/Statement/Circuit`, and no digest covers a slip in them. -/
namespace Graupel.Trace
open Graupel.Proof.Rows hiding Name Near
open Graupel.Proof.Noise hiding Const
open Graupel.Proof.Noise.Slots hiding Line

/-! ## The list -/
/-- The steps of a list of calls, with the element k c for the constant c. -/
noncomputable def unfolded (l : List Line) (k : Constant → RingSk) : Program := l.flatMap (·.steps k)
/-- The list unfolds to the program. This leaves open the names of constants, the counts of special primes, and the level
and the power e of a call that does not divide. -/
def Reads (l : List Line) : Prop := ∀ C α, program C α = unfolded l (·.element ⟨C, α⟩)
/-- The calls write the wires in turn, from n on. -/
def Numbered : ℕ → List Line → Prop
  | _, [] => True
  | n, c :: l => c.first = n ∧ Numbered (c.out + 1) l
/-- The last step of each call writes the wire out. -/
def Sized : Prop := ∀ k (c : Line), (c.steps k).length = c.call.last + 1
/-- Each count of special primes follows the rule. -/
def Counted (l : List Line) : Prop := ∀ c ∈ l, c.special = c.due
/-- On any rows, some run has the listed levels, counts of special primes and powers, and outputs of the final shape.
Other runs can have other counts and other levels of sums. The rows need not hold keys, and the run bounds no remainder and
no digit, so this is a check of shapes alone. -/
def Fitted (l : List Line) : Prop := ∀ C α G, let P := program C α; let O := outputs
  ∃ ws, Runs G P ws ∧ ((∀ g < 2, Final P ws (O.x g) true) ∧ (∀ k, Final P ws (O.u k) false ∧ Final P ws (O.heads k) false) ∧
    Final P ws O.holder false) ∧ ∀ c ∈ l, let x := ws (c.first + c.call.main)
      x.level = c.level ∧ x.special = c.special ∧ (ws c.out).level = c.level - c.call.drop ∧ (ws c.out).e = c.e
def Listed : Prop := (Reads lines ∧ results = outputs) ∧ (lines.length = 1619 ∧ Numbered 0 lines ∧ Sized) ∧
  Counted lines ∧ Fitted lines
/-- The digests of the calls, and of the primes, keys, exponents and output wires. -/
def Summed : Prop := Sums (lines.map Line.code) 110975007313494324639488218276853265939 ∧
  Sums (front ++ [wiresOf outputs]) 96183136174083447029494327881182347193
/-- No other list has the numbers of lines. -/
def Coded : Prop := ∀ l, l.map Line.code = lines.map Line.code → l = lines

/-! ## The constants -/
/-- The test on the element y that stands for a constant. -/
def Constant.Meets (α : Streams) (y : RingSk) : Constant → Prop
  | scalar n k => Proof.Rows.tp ^ n ∣ y - k.val
  | plain e p => Slots.Near e (slots y) fun s => ⟨p.value s, 0⟩
  | diagonal g b => ∀ s, slots y s = point (power g b s.2.2)
  | stream i g b => ∀ s, FieldP2.toSlot (low (slots y s)) = α i g b s.2.2
  | c => ∀ C, y = c.element ⟨C, α⟩
/-- The constants of a choice that fits pass the tests. -/
def Passed : Prop := ∀ (C : Short) α, C.Fits → ∀ c : Constant, c.Meets α (c.element ⟨C, α⟩)
/-- pick gives an element for each pair in use of a block's streams and a constant. The elements pass the tests, and
constants that no choice tells apart have one element. The second part holds if an element is formed from the kind,
the exponent and the values of its constant alone. No claim shows this of any code. -/
def Tested (used : Set (Streams × Constant)) (pick : Streams → Constant → RingSk) : Prop :=
  (∀ x ∈ used, x.2.Meets x.1 (pick x.1 x.2)) ∧
    ∀ x ∈ used, ∀ y ∈ used, (∀ C, x.2.element ⟨C, x.1⟩ = y.2.element ⟨C, y.1⟩) → pick x.1 x.2 = pick y.1 y.2
/-- Tested elements belong to one choice that fits. -/
def Taken : Prop := ∀ used pick, Tested used pick → ∃ C : Short, C.Fits ∧ ∀ x ∈ used, x.2.element ⟨C, x.1⟩ = pick x.1 x.2
/-- The constants that the list reads, in each block of a set. -/
def usedIn (blocks : Set Streams) : Set (Streams × Constant) := {x | x.1 ∈ blocks ∧ ∃ c ∈ lines, c.call.Uses x.2}
/-- With tested elements, the list is the program of one choice that fits, on each block of the set. -/
def Joined : Prop := ∀ blocks pick, Tested (usedIn blocks) pick →
  ∃ C : Short, C.Fits ∧ ∀ α ∈ blocks, program C α = unfolded lines (pick α)
/-- The values of an element from its coefficients, the two roots and the test on scalars. The last two parts give the
coefficients of an integer and of delta. -/
def Numbers : Prop := (∀ v s, slots (RingSk.element v) s = valueAt s v) ∧
  (∀ e, point e = (⟨0, 119875402435⟩ : PairRing) ^ e ∧ pairRoot e = (⟨258881275476, 296689102883⟩ : PairRing) ^ e) ∧
  (∀ n ≤ 4, ∀ (t : Zeta5) (k : ℕ), Proof.Rows.tp ^ n ∣ five t - k ↔
    ∀ h : Fin 2, (769 : PairRing) ^ n ∣ ∑ a, t a * pairRoot (77 * 2 ^ (1 + 2 * h.val + a.val)) - k) ∧
  (∀ k : ℤ, five (fun _ => -k) = k) ∧
  ∀ E, RingSk.element (fun _ k => if k.val % 256 = 0 then (-1) ^ (k.val / 2560) else 0) = Constant.delta.element E

def Claims : Prop := (Listed ∧ Summed ∧ Coded) ∧ (Passed ∧ Taken ∧ Joined) ∧ Numbers
end Graupel.Trace
