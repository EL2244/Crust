import Cost.Statement.Circuit
/-! # Shapes of the answers of sponges

These shapes serve the circuit count of whole designs. A sponge gives its bits in order, so a read pays the permutations up to
the last bit that it uses. Kinds of answers: 0 is `H` (256 bytes), 1 a matrix, 2 a stream of 3,840 blocks of 64 bytes, and 3
a string of `ρ` bits. Private oracles: 1 gives bits, 2 a matrix, 3 the stream, and 5 a value that costs `σ` units for each bit
of its key. A matrix from below is priced with no rejection, for the adversary and for the reduction alike.

A claim that lends shapes must show that they hold each true answer (`Lent.Fits` in `Cost.Statement.Terms`, of which
`FitsBelow` is the half for calls below). `lent` fits calls below that are plain strings (`Strings`). It does not fit calls with
tags in front (`Tags`), since `tagged` guards the top level alone. -/
noncomputable section
namespace Cost.Circuit
open Classical Finset Common Val Shape

/-- A list of n values of the shape t. -/
def rows : ℕ → Shape → Shape | 0, _ => known (num 0) | n + 1, t => node t (rows n t)
/-- What is read of item i of a list. -/
def Need.at : Need → ℕ → Need | d, 0 => d.fst | d, i + 1 => d.snd.at i
/-- The bits up to the last one that is read, in a list of numbers of k bits. -/
def Need.span (k : ℕ) : ℕ → Need → ℕ
  | 0, _ | _, .none => 0 | n + 1, d => match d.snd.span k n with | 0 => d.fst.cut (k + 1) - 1 | m => k + m
/-- The shape of an answer: 256 bytes of H, a matrix, a stream of 3,840 blocks of 64 bytes, or ρ bits. -/
def answer (ρ : ℕ) : ℕ → Shape | 0 => bits 2049 | 1 => rows 6 (rows 5 (rows 256 (bits 23))) | 2 => rows 3840 (bits 513) | _ => bits ρ
/-- The permutations that give what d reads of an answer u of kind j. A matrix takes one sponge for each of its 30
entries, at 1,344 bits a permutation. -/
def squeezed (j : ℕ) (u : Shape) (d : Need) : ℕ := match j with
  | 1 => ∑ i ∈ range 30, (((d.at (i / 5)).at (i % 5)).span 24 256 + 1343) / 1344
  | 2 => (d.span 512 3840 + 1087) / 1088 | _ => (d.cut (u.width + 1) + 1086) / 1088
/-- The kind of a call below. A string is a call of H, (0, 0, i, y) is a call of kind i, and (0, 1, y) one of kind 3. On plain strings only kind 0 occurs. -/
def tagged (t : Shape) : Option ℕ := Option.filter (fun i => i = 0 ∨ t.width = 0) <| match t.left.value, t.right.left.value, t.right.right.left.value with
  | some (.num 0), some (.num 0), some (.num i) => some i | some (.num 0), some (.num 1), _ => some 3 | _, _, _ => none
/-- Shapes, permutations and fees of calls below and of private oracles. A private matrix takes twice the permutations,
and a circuit that drops the numbers from q up (24,576 units for each two of these permutations, our estimate). It fails with a chance under 2^-456 at a point, which no term holds. -/
def lent (ρ σ : ℕ) : Lent where
  out | none, t => (tagged t).map (answer ρ) | some 2, _ => answer ρ 1 | some 3, _ => answer ρ 2 | some 5, _ => answer ρ 3
      | some 1, t => if t.right.width ≤ 32 then bits (t.right.value.elim (2 ^ t.right.width - 1) Val.nat) else none | _, _ => none
  squeeze | none, t => squeezed ((tagged t).getD 0) | some 2, _ => (2 * squeezed 1 · ·) | some 3, _ => squeezed 2 | _, _ => squeezed 0
  fee | some 2, _, u, d => 24576 * squeezed 1 u d + u.reads d | some 5, t, u, d => σ * t.size + u.reads d | _, _, u, d => u.reads d
/-- Each shape that is lent for a call below holds each true reply. -/
def FitsBelow (L : Lent) {Q' : Type} (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] : Prop :=
  ∀ t u, L.out none t = some u → ∀ x : Q', t.Holds (Data.code x) → ∀ r : R' x, u.Holds (Data.code r)
/-- The lent shapes fit calls of H on plain strings. -/
def Strings : Prop := ∀ ρ σ, FitsBelow (lent ρ σ) fun _ : Bytes => Out
/-- A control: they do not fit the same calls behind a tag. -/
def Tags : Prop := ∀ ρ σ, ¬ FitsBelow (lent ρ σ) (Two (fun _ : Bytes => Out) fun _ : Unit => Unit)
end Cost.Circuit
