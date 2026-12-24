import Cost.Statement.Ladder
import Cost.Statement.Kept
/-! # Reductions that program the hash

A simulator that signs without the key writes values over `H` at the points `μ ‖ w₁` where it signs. The reduction keeps these
values in a table and answers each query from the table, or else by one call below. A quantum adversary queries in
superposition, so this routine is counted as a circuit that reads the table in QRACM. The adversary also asks for
signatures, and these requests are classical. -/
noncomputable section
namespace Cost.Ladder
open Classical Common Val Circuit Shape
open Data (code)

/-- A cell of the table is empty, or holds a flag and an answer of `H` (256 bytes under a marker bit). -/
def slot : Shape := cell 0 (known (num 1)) (bits 2049)
/-- The state is the table beside classical data that the routine does not read. -/
def form : Shape := node (table (num 0) slot) (known (num 0))
/-- A query of `H` on a string of at most `ℓ` bits, and a query of another oracle in a register of the shape `t`. The kind of
oracle and the bound on the length are classical. -/
def hashQuery (ℓ : ℕ) : Shape := node (known (num 0)) (node (known (num 0)) (bits (ℓ + 1)))
def otherQuery (t : Shape) : Shape := node (known (num 0)) (node (known (num 1)) t)
/-- `H` below: a permutation for each 1,088 bits that are read of its answer, and a unit for each wire that is copied out. -/
def hashLent : Lent where
  out j t := match j, t.left with | none, known (.num 0) => some (bits 2049) | _, _ => none
  squeeze _ _ _ d := (d.cut 2050 + 1086) / 1088
  fee _ _ _ d := d.cut 2050
/-- The permutations of one call on `ℓ` bits of which `r` wires of the answer are read. -/
def perms (ℓ r : ℕ) : ℕ := (ℓ + 3) / 1088 + max 1 ((r + 1086) / 1088)
/-- The units of the routine: one read of the table at a key of at most 832 bytes with addresses of `a` bits, one call below,
and wires. The claims hold for each `a`. A reader takes `a` so that `2^a` exceeds the slots that the bits of the copy allow (70 bits
for `2^64` requests), and reads `g` as units here and as steps in `toll`. -/
def lookUnits (a g ℓ r : ℕ) : ℕ := (min ℓ 6656 + r + 2 * a + 12) * a + g * perms ℓ r + 3 * ℓ + 3 * r + 256
/-- The bits that one written cell takes in the copy of the table: its key, its slot and the walk to it. -/
def cellBits : ℕ := 2 ^ 15
/-- The circuits for kept states, where `tbl` finds the table in the state. The carry holds the blocks up to the sixth and is 0 after, since
a written point has 832 bytes (six blocks and 16 bytes). An end after six blocks reads the table. This code need not be read, since `Kept` says what it computes. -/
def tableChain (tbl : Code) : Chain :=
  let op (o : Op) (f f' : Code) : Code := .comp (.op o) (.pair f f'); let m : Code := .comp .fst .fst; let part : Code := .comp .snd .fst
  let cell : Code := .ite (op .shr .fst (.num 6657)) (.num 0) (op .get .snd (op .low .fst (.num 6657)))
  let key : Code := op .add (.comp .fst .snd) (op .shl part (.num 6528))
  ⟨.ite (op .sub (.num 6) m) (op .add .snd (op .shl part (op .mul (.num 1088) m))) (.num 0),
    .ite (op .eq m (.num 6)) (.comp (.ite .snd (.comp .snd .snd) (.comp .ask .fst))
      (.pair (.pair (.num 0) part) (.comp cell (.pair key (.comp tbl (.comp .snd .snd)))))) (.comp .ask (.pair (.num 0) part))⟩
/-- The units of a step after `m` blocks, and of an end on `k` more bits of whose answer `r` wires are read. -/
def stepUnits (g m : ℕ) : ℕ := g + (if m < 6 then 18700 else 0) + m.size + 2752
def endUnits (a g m k r : ℕ) : ℕ :=
  (if m = 6 then (6656 + r + 2 * a + 12) * a + 15200 else 0) + g * max 1 ((r + 1086) / 1088) + 3 * r + k + m.size + 1800
/-- With kept states, the queries `q x` of `H` cost these units. -/
def KeptTable (E : Library) (g : ℕ) (M : Reduction) (φ : Shape) (tbl : Code) (q : Bytes → Val) (s : Val) : Prop :=
  ∀ a, Kept hashLent a g E M φ (tableChain tbl) q (stepUnits g) (fun m k d => endUnits a g m k (d.cut 2050)) s

namespace Oracles
variable (O : Oracles)
/-- The adversary's calls: oracle queries, and requests for a signature on a message. -/
abbrev Call := O.Q ⊕ Bytes
abbrev Reply := Two O.R fun _ : Bytes => Option Sig
instance : ∀ x, Nonempty (O.Reply x) | .inl x => inferInstanceAs (Nonempty (O.R x)) | .inr _ => ⟨none⟩
/-- In the state `s`: a classical query of `n` bits costs one call and `5 n + 2^15` steps. In superposition a query of `H`
costs `lookUnits`, or the units of `KeptTable` on a kept state, and another query costs the price of its call and twelve units. The copy of the table holds the bits of at most
`n + 1` such cells, and the answer to a request writes the bits of at most one. -/
def Programs (M : Reduction) (n : ℕ) (s : Val) : Prop :=
  M.Quick O.Reply O.R O.library Sum.isLeft O.ρ O.ρ (fun y => O.toll (code y).size + 5 * (code y).size + 2 ^ 15) s ∧
  (∀ a ℓ, Wired hashLent a O.g M form (hashQuery ℓ) (fun d => lookUnits a O.g ℓ (d.cut 2050)) s) ∧
  (∀ (L : Lent) a t, ∀ x ∈ called L O.g none (node (known (num 1)) t),
    Wired L a O.g M form (otherQuery t) (fun d => (x.back d).1 + 12) s) ∧
  KeptTable O.library O.g M form .fst (fun x => code (.inl (.inl x) : O.Call)) s ∧
  Stays O.R O.library O.ρ ((n + 1) * cellBits) (fun _ => cellBits) M form {x : O.Call | x.isRight} s
variable {I α : Type} (I' α' : Type) [Data I] [Nonempty I] [Data α] [Data I'] [Data α'] [Nonempty α']
/-- The program that the reduction `M` makes of the adversary `A`. -/
def runProgrammed (M : Reduction) (A : I → Prog O.Call O.Reply α) (i : I') : Prog O.Q O.R α' :=
  (M.layer O.library Sum.isLeft : Layer I O.Reply α I' O.R α').run A i
/-- Around `A`, the reduction takes at most `T` steps of its own for its first step, the requests and its last step. Each
state meets `Programs`, and each query is answered by at most one call below, with no private oracle. -/
def RunsProgrammed (M : Reduction) (A : I → Prog O.Call O.Reply α) (n T : ℕ) : Prop :=
  M.Costs I' α' O.R O.library Sum.isLeft O.ρ (2 ^ 18 + O.ρ) A (2 ^ 18) T (O.Programs M n) ∧
  Law.Pointwise Sum.isLeft Sum.isLeft 1 (M.layer O.library Sum.isLeft : Layer I O.Reply α I' O.R α').host
end Oracles

/-- **The factor on a query.** An adversary pays `g` for each permutation of its own query on `n` bytes. Under the reduction
the query also runs the routine twice. Let the adversary absorb each query anew, and take addresses of 73 bits, reads in QRACM, and `g = 148,000` units (half of
the gates that circuit C of `code/calc/methods/keccak_gates.py` takes to compute and clear one call is `2^19.18`, or 148,166 units at four gates a unit). Then
the price grows by a factor
of at most 5.4, and of 4.1 at a written point,
of which `c~` is read. A cheaper permutation gives a larger factor. -/
def Factor : Prop := let own (n r : ℕ) := 148000 * (8 * n / 1088 + max 1 ((r + 1086) / 1088))
  (∀ n, ∀ r ≤ 2050, 10 * (own n r + 2 * lookUnits 73 148000 (8 * n) r) ≤ 54 * own n r) ∧
  10 * (own 832 385 + 2 * lookUnits 73 148000 (8 * 832) 385) ≤ 41 * own 832 385
/-- **The factor with kept states,** at the same prices and for strings of under `2^64` blocks. The adversary pays `g` for a step, and `g` for each
permutation that an end squeezes. With two passes of the circuits, a step costs at most 3.3 times that, an end after six blocks 11.1 times
(10.4 at a written point, of which `c~` is read), and any other end 3.1 times. If one permutation serves as a step and as an end, the factor
is at most 13.2, and if the second block of an answer is squeezed later for one permutation, 14.1. If that permutation also serves as the
next step, it is 16.2, the worst case. A cheaper permutation gives larger factors (21.3 for an end at `g = 2^16`). Moves of kept states and
queries of other oracles are not counted. -/
def FactorKept : Prop := let own (r : ℕ) := 148000 * max 1 ((r + 1086) / 1088)
  (∀ m < 2 ^ 64, 10 * (148000 + 2 * stepUnits 148000 m) ≤ 33 * 148000 ∧ ∀ k ≤ 1081, ∀ r ≤ 2050, let e := endUnits 73 148000 m k r
    10 * (own r + 2 * e) ≤ (if m = 6 then 111 else 31) * own r ∧ 10 * (148000 + 2 * e) ≤ 141 * 148000 ∧
    (r ≤ 1089 → 10 * (148000 + 2 * (stepUnits 148000 m + e)) ≤ 132 * 148000) ∧
    10 * (148000 + 2 * (stepUnits 148000 (m + 1) + e)) ≤ 162 * 148000) ∧
  10 * (own 385 + 2 * endUnits 73 148000 6 129 385) ≤ 104 * own 385
/-- The shape that `hashLent` gives holds each answer of `H`, and the shapes of queries hold their codes. -/
def Shapes : Prop := ∀ O : Oracles, (∀ t u, hashLent.out none t = some u → ∀ x : O.Q, t.Holds (code x) → ∀ r : O.R x, u.Holds (code r)) ∧
  (∀ (x : Bytes) ℓ, 8 * x.length ≤ ℓ → (hashQuery ℓ).Holds (code (.inl (.inl x) : O.Call))) ∧
  ∀ (z : O.Z) t, t.Holds (code z) → (otherQuery t).Holds (code (.inl (.inr z) : O.Call))
end Cost.Ladder
