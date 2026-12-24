import Oracle
import Authority.ApprovalTables.Plain
/-! tables TABLE HM [FROM TO]: each equation of a group's tables is blanked in turn. V's tests of the tables, and those that the extended validator adds, judge the result. -/
open ByteValidator hiding IO
open Native CodeLoaders
def old (T : Tables) (hm : Str) : Bool := T.ok && T.census && T.censusFacts hm
def added (T : Tables) (hm : Str) : Bool := T.censusWide && T.blind && T.full hm
def main (a : List String) : IO UInt32 := do
  let T := tables (← IO.FS.readBinFile a[0]!); let hm := unhex a[1]!; let lo := (a.getD 2 "0").toNat!; let hi := (a[3]?.map String.toNat!).getD T.ne
  IO.println s!"K {T.K}, equations {T.ne}: V's tests pass {old T hm}, the added tests pass {added T hm}"
  let r := (List.range' lo (hi - lo)).map fun e => Task.spawn fun _ => let U := {T with E := T.E.set! e {}}; let v := old U hm; (e, v, v && added U hm)
  let r := r.map Task.get
  IO.println s!"blanked {r.length}: V misses {r.countP (·.2.1)}, the extended validator misses {r.countP (·.2.2)}"
  IO.println s!"missed by V: {(r.filter (·.2.1)).map (·.1)}"; return 0
