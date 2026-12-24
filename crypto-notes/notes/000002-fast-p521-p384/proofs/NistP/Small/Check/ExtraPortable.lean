import NistP.Small.Check.ExtraText
/-! # The further calls over the portable machine: the aims of the check (not trusted: Small/Extra/Portable.lean) -/
namespace NistP.Small.Extra

/-- As Text.whole, with inputs for what a long output holds before -/
def roomy (r : Run) (j id : Nat) : Edge.Sym.Sum := { Text.whole r j id with objs := [⟨8, 8 * (r.nArg + max 17 (cellsOf r.out)), false⟩, ⟨8, 8 * (1 + cellsOf r.out + r.memOut.length), true⟩] }

/-- The string, and the numbers in it, of which one is out of range -/
def rows : Side → Option (Nat × Nat)
  | .bad (.inp h) => some (h, 1)
  | .bad8 (.inp h) => some (h, 8)
  | _ => none
def refusals (secrets : List (Nat × Side)) : List (Nat × Nat) := secrets.flatMap fun s => (rows s.2).elim [] fun r => (List.range r.2).map (r.1, ·)

/-- Contexts as in portableAims -/
def plainAims (bytes size order : Nat) (secrets : List (Nat × Side)) (early late : BT) (π : List Bool) (outs : List Node) : List Aim :=
  let t := π.length
  ⟨some (outs.take t), [(0, fun _ => .full), (1, fun _ => .full)], fun c s => Nat.blt t outs.length && c.gives (outs.take t) (testsWant t) (fun _ _ => false) (early.along false π) s⟩ ::
  ⟨none, [(0, fun _ => .full), (1, fun _ => .full)], fun c => c.gives (results t outs) (resultWant bytes) (fun _ _ => false) (late.along true π)⟩ ::
  (if (early.along true π).any (·.2.isEmpty) then refusals secrets else []).map fun h => ⟨none, [(2, fun _ => .full)], fun c s => c.refuses s (results t outs) (resultWant bytes) (loadedAt h.1 size h.2, .num order)⟩

/-- A run, with the strings of eight numbers that it refuses -/
def runAims8 (want : List Arg) (e : Option (Nat × List (Option SmallBase.Trace.DT))) (one eight : List Nat) (size order : Nat) (_ : List Bool) (outs : List Node) : List Aim :=
  ⟨none, [(0, fun _ => .full)], fun c => c.gives outs want (fun _ _ => false) e⟩ ::
    (one.map (·, 0) ++ eight.flatMap fun h => (List.range 8).map (h, ·)).map fun (h : Nat × Nat) => ⟨none, [(2, fun _ => .full)], fun c s => c.refuses s outs want (loadedAt h.1 size h.2, .num order)⟩

end NistP.Small.Extra
