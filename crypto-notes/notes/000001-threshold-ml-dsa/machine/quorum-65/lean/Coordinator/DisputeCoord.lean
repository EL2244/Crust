import Coordinator.Iface
/-! The coordinator in one dispute, or in one row, as a function of the oracles. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
noncomputable section

/-- The name, f and N of the stored share; the party i, and its claim with the ticket, if it is no row. -/
structure Case where
  name : Y
  (f N i : Nat)
  st : Option Claim
  tk : Bytes
/-- Steps: 0 start, 1 the call at i, 2 witness, 3 show, 4 over. said: 0 nothing, 1 the byte 0, 2 the byte 1. key: the key that was shown. -/
structure DisputeCoord where
  step : Nat := 0
  (opn out named late : Nat → Bool := fun _ => false)
  notes : Option Bytes := none
  dg : Y := fun _ => 0
  said : Nat → Nat := fun _ => 0
  pass : Nat → Bytes := fun _ => zeros 32
  key : Bytes := zeros 64
variable (o : Ops) (c : Case) (D : DisputeCoord)
namespace DisputeCoord
/-- The party toward which l passes. -/
def aim (l : Nat) : Nat := (c.st.map (·.j.val)).getD l
def take (l : Nat) (a : Bytes) : DisputeCoord :=
  let g := c.N - 1; let D' := { D with opn := upd D.opn l false }; let bad := { D' with named := upd D.named l true }
  if ¬ D.opn l then D else if a = [] then D'
  else if D.step = 1 then match c.st with
    | some st => if a.length = 32 * g then { D' with notes := some a, dg := pubH o (.claim st) } else bad
    | none => if a.length = 96 * g then
        { D' with notes := some (a.drop (64 * g)), dg := pubH o (.rowd c.name (Fin.ofNat 256 c.i) (tab g fun v => cut a (64 * v) 64)) } else bad
  else if D.step = 2 then (if a = [0] then { D' with said := upd D.said l 1 }
    else if a.head? = some 1 ∧ a.length = (if aim c l = l then 1 else 33) then
      { D' with said := upd D.said l 2, pass := if aim c l = l then D.pass else upd D.pass l a.tail } else bad)
  else if a.length ≠ 64 then bad
  else if ∃ st, c.st = some st ∧ Printed o a st ∧ Agrees o a st then { D' with named := upd D.named c.i true, key := a } else D'
def count (v : Nat) : Nat := ((List.range c.N).filter (D.said · = v)).length
def ask (n : Nat) (p : Nat → Prop) : DisputeCoord := { D with step := n, opn := fun l => decide (p l), out := fun l => decide (p l) }
/-- A j that has not answered witness is not asked to show. -/
def next (late : Bool) : DisputeCoord :=
  let j := aim c c.i; let over := ask D 4 fun _ => False
  if D.step = 0 then ask D 1 (· = c.i)
  else if D.step = 4 ∨ ¬ late ∧ ∃ l, l < c.N ∧ D.opn l then D
  else if D.step = 1 then (if D.notes = none then over else ask D 2 fun l => l < c.N ∧ l ≠ c.i)
  else if D.step = 2 ∧ c.f < count c D 1 then { over with named := upd D.named c.i true }
  else if D.step = 2 ∧ c.st ≠ none ∧ ¬ D.opn j then ask D 3 (· = j)
  else if c.st = none ∨ D.named c.i ∨ D.named j then over
  else { over with late := fun l => decide (l = j ∨ l = c.i ∧ D.said j ≠ 2 ∧ count c D 2 < 2 * c.f) }
/-- A claim or row has come; the end; and by party, the names, those left out as late, calls and the bytes of witness. -/
def report : Bytes := [D.notes.isSome.toNat, 0, (decide (D.step = 4)).toNat, 0] ++ tab 128 (D.named · |>.toNat) ++ tab 128 (D.late · |>.toNat) ++
  tab 128 (D.out · |>.toNat) ++ tab 128 D.said
def note (l : Nat) : Bytes := cut (D.notes.getD []) (32 * (l - if c.i < l then 1 else 0)) 32
def dial (l : Nat) : DisputeCoord × Bytes := ({ D with out := upd D.out l false }, if ¬ D.out l then [] else 13 :: bytesOf c.name ++ l ::
  if D.step = 2 then [2, c.i, aim c l] ++ bytesOf D.dg ++ note c D l else match c.st with
    | none => [0]
    | some st => if D.step = 1 then 1 :: encClaim st ++ c.tk
        else 3 :: encClaim st ++ (List.range c.N).flatMap fun u => if u = c.i then note c D l else D.pass u)
end DisputeCoord
/-- inp holds i alone, or a claim on the name with its ticket; file is the public part of a stored share. -/
def Case.Reads (inp file : Bytes) : Prop :=
  file.length = 6637 ∧ file.take 64 = bytesOf c.name ∧ file[6633]? = some (192 + c.f) ∧ file[6634]? = some c.N ∧ c.N ≤ 128 ∧ c.i < c.N ∧
  match c.st with
  | none => inp = [c.i] ∧ c.tk = []
  | some st => ClaimOk st ∧ Small st.ty ∧ st.Form ∧ st.name = c.name ∧ st.i.val = c.i ∧ st.j.val < c.N ∧ st.j ≠ st.i ∧ inp = encClaim st ++ c.tk ∧
      c.tk.length = if inp[131]? = some 3 then 32 else 0
end
end Threshold.Moulin.Out
