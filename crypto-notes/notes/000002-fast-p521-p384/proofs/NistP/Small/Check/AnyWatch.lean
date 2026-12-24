import NistP.Small.Check.Watch
import NistP.Small.Check.Any
/-! # The watcher for all values of cpu and all lengths (part of the statements) -/
namespace NistP.Small.Watch
open NistP.Edge NistP.Small.Llvm NistP.Small.Text

/-- Function a is to touch no secret until usable, or usable_by where the call reads CHOICE, has found the curve fit; then the seed, which W[21] holds, is in the registers. -/
def opening (a : Nat) (P : Program) : Program :=
  let (w, set) := (fun j => Code.load 8 (cell (k j)), fun j x => Code.store 8 (cell (k j)) x)
  { P with funcs := P.funcs.flatMap fun (f, F) => if f != (if a < 3 then "@usable_by" else "@usable") then [(f, F)] else [(f ++ "'", F), (f, ⟨F.params, F.params + 1, seqs [.set F.params (calls (f ++ "'") ((List.range F.params).map .get)),
    .ite (.ite (.get F.params) (b64 .and (w 22) (k 1)) (k 0)) (seqs [set 28 (k 0), set 22 (b64 .and (w 22) (k 62)), set 24 (w 21)]) .unset, .ret (.get F.params)]⟩)] }

/-- Where the words for the curve lie among the inputs -/
def curveAt (D : Dump) (a n : Nat) : Nat := if a = 7 then Prep.seedAt D 3 + 4 else Rust.freshAt D a n
/-- A digest that is shifted is public. -/
def least (D : Dump) (n : Nat) : Nat := if D.form.bits < 8 * min n D.form.size then D.form.size else 0
/-- As `caller`, with any public words for CPU, PACE and MODE, and in sign with any length from least up to n, as a public word says. -/
def anyCaller (D : Dump) (head : List Nat) (skew a n : Nat) (mode : Mode) (objects : Nat) (arm : Bool) : String :=
  let any (x : String) := String.join ([109, 119, 129].map fun i => s!"  copy({x} + {i}, in + {curveAt D a n + i}, 1);\n")
  let seed := if a = 1 then "in[45]" else if a = 7 then s!"in[{Prep.seedAt D 3}]" else "0"
  edits (caller D head skew a n mode objects arm) ([
    if a = 7 then ("  copy(work, in", any "words" ++ "  copy(work, in") else ("  p[", any "fastp_at(W, B, c)" ++ "  p["),
    (s!"  W[24] = {seed}, ", s!"  W[21] = {seed}, W[24] = 0, "), (if !arm && a != 7 then ", W[22] = 0;" else "W[28] = 0, W[22] = 0;", if !arm && a != 7 then ", W[22] = 1;" else "W[28] = W[29], W[22] = 1;")] ++
    if a = 2 then [("  int status = (int)", s!"  uint64_t length = {least D n};\n  while (length < {n} && length != in[{curveAt D a n + 139}]) length++;\n  int status = (int)"), (s!"digest, {n});", "digest, length);")] else [])

/-- The same edits for a driver of the crate, whose curve has its constants where head begins to show them. -/
def anyCrate (D : Dump) (head : List Nat) (a n : Nat) (text : String) : String :=
  let at' := ((List.range head.length).find? fun j => (D.constants.take 100).isPrefixOf (head.drop j)).getD head.length      -- else the call is stuck
  let c := s!"copy(fastp_at(W, B, c), curve_words, {Rust.ownWords}), "
  edits text ((c, c ++ String.join ([109, 119, 129].map fun i => s!"copy(fastp_at(W, B, c) + {at' + i}, in + {curveAt D a n + i}, 1), ")) ::
    if a = 2 then [("  int status = (int)", s!"  uint64_t length = {least D n};\n  while (length < {n} && length != in[{curveAt D a n + 139}]) length++;\n  int status = (int)"), (s!"g, 2, {n}u, ", "g, 2, length, ")] else [])
/-- These words are public, and so is what the output held. -/
def anyAt (D : Dump) (a n : Nat) : List (Nat × Nat) := (8 * (72 + (tableWords D a).1), 8 * 17) :: [109, 119, 129, 139].map fun i => (8 * (curveAt D a n + i), 8)

end NistP.Small.Watch
