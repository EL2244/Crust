import Coordinator.DisputeCoordStmt
/-! Entries of tables are true at each honest end, and honest rows agree. -/
namespace Threshold.Moulin.Out
open Skel E2E Terms Classical
noncomputable section

/-- The committee, the ends i and j, two numbers of stored shares of i, a name, an entry, and for each keeper a table (the
rows after the name), a digest and slots with notes. -/
structure Copies where
  d : Num
  (i j : Fin 128)
  (a b : Nat)
  (name fp : Octets)
  ks : List (Fin 128 × Octets × Octets × Octets)
variable (code : Entry → Lang.Proc) (m : Nat → Machine XQ Lang.Store) (W : Num → Com) (c : Copies) (w : World Lang.Store)
/-- The entry for b in a row of a, the row of a in a table, and stored share number n of i. -/
def fpFor (x : Bytes) (a b : Nat) : Bytes := cut x (64 * (b - if a < b then 1 else 0)) 64
def Copies.row (t : Octets) (a : Nat) : Bytes := cut t.nat (64 * ((W c.d).N - 1) * a) (64 * ((W c.d).N - 1))
def Copies.file (n : Nat) := (w.files.filter (·.1 = (c.d, c.i.val)))[n]?
/-- The tests of a keeper on the pair: both ends agree, and the row of i is the own one or held says 1 on its digest; and whether the call has faulted. -/
def Copies.kept (k : Fin 128 × Octets × Octets × Octets) : Orc (Bool × Bool) := do
  let x := c.row W k.2.1 c.i
  let dg ← hash .cshake ([71, 0, 0, 2] ++ c.name.nat ++ c.i.val :: x) 64
  let a ← answerOn m W w (c.d, k.1) (c.name.nat ++ k.1.val :: if k.1 = c.i then [0] else [4, c.i.val] ++ k.2.2.1.nat ++ k.2.2.2.nat)
  return (x.length = 64 * ((W c.d).N - 1) ∧ fpFor x c.i c.j = fpFor (c.row W k.2.1 c.j) c.j c.i ∧
    (if k.1 = c.i then a.1.take x.length = x else k.2.2.1.nat = dg ∧ a.1 = [1]), a.2.2)
/-- A call has faulted; or no session was without a good party, i is honest, and: all tables have the entry in the row of the lower end, the
tests pass at all honest keepers, at one at least or among more than f parties, and i gives no row or one with another entry; or i and j give
rows that differ on their pair; or two stored shares of i with one name hold different keys for j. -/
def misheld (_ : Player Unit) : Orc Bool := do
  let ks := c.ks.take 128; let lo := min c.i.val c.j.val
  let r ← answerOn m W w (c.d, c.i) (c.name.nat ++ [c.i.val, 0])
  let r' ← answerOn m W w (c.d, c.j) (c.name.nat ++ [c.j.val, 0])
  let (v, u) := (← ks.mapM (c.kept m W w)).unzip
  return decide (true ∈ w.flag :: r.2.2 :: r'.2.2 :: u ∨ ¬ w.NoGood W ∧ Honest W (c.d, c.i) ∧ c.j ≠ c.i ∧ c.j < (W c.d).N ∧ c.name.length = 64 ∧
    ((∀ x ∈ ks.zip v, x.1.1 < (W c.d).N ∧ fpFor (c.row W x.1.2.1 lo) lo (c.i + c.j - lo) = c.fp.nat ∧ (x.2 = true ∨ x.1.1.val ∈ (W c.d).bad)) ∧
      (true ∈ v ∨ (ks.map (·.1)).Nodup ∧ (W c.d).f < ks.length) ∧ fpFor r.1 c.i c.j ≠ c.fp.nat ∨
    [] ∉ [r.1, r'.1] ∧ fpFor r.1 c.i c.j ≠ fpFor r'.1 c.j c.i ∨
    ∃ x ∈ c.file w c.a, ∃ y ∈ c.file w c.b, x.2.1.take 64 = y.2.1.take 64 ∧ keyTo x.2.2 c.j ≠ keyTo y.2.2 c.j))
def Tables (red : (Num → Com) → Prog (Cmd XQ) Threshold.Ans Copies → (n k r g : Nat) → KemAdv) : Prop := Bounded code red (misheld fun _ => codeMachine code)
end
end Threshold.Moulin.Out
