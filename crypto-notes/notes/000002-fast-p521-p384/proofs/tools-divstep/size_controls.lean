import NistP.Inversion.SizeInverse
import NistP.Inversion.SizeTables
/-!
Controls for the tables of sizes, outside the library:  lake env lean tools-divstep/size_controls.lean
For each table it prints: whether the checker accepts it; how many of the copies with one entry lowered by one it refuses;
how many plans with one width lowered to the entry itself (no room for the sign) are refused; and how many
deferred plans (matrices scaled to 2^60) with one cofactor a bit too narrow are refused.
-/
open NistP NistP.Inversion

def lower (l : List Nat) (i : Nat) : List Nat := l.set i (l.getD i 0 - 1)

def exact (S : Sizes) : Nat → Widths := fun i =>
  ⟨0, S.N, max 2 (S.long.getD i 0 + 1), S.short.getD i 0 + 1, S.bits + 7, S.bits + 7⟩

def tryTable (name : String) (S : Sizes) (C : Cert) (d : Nat) (p : Nat) : IO Unit := do
  let rows := List.range S.passes
  let forged := rows.flatMap fun i =>
    (if S.long.getD i 0 > 1 then [({ S with long := lower S.long i }, i)] else []) ++
    (if S.short.getD i 0 > 0 then [({ S with short := lower S.short i }, i)] else []) ++ [({ S with co := lower S.co i }, i)]
  let refused := forged.countP fun (T, i) => !C.sizesRow T d 100 i
  let tight (i : Nat) (long : Bool) : Nat → Widths := fun j =>
    if j ≠ i then exact S j else if long then { exact S j with long := (exact S j).long - 1 }
    else { exact S j with short := (exact S j).short - 1 }
  let inner := List.range (S.passes - 1)
  let plans := inner.flatMap fun i => [tight i true, tight i false]
  let m := S.bits / 60
  let late := S.deferred 1 (60 - S.N) m true
  let thin := (List.range m).flatMap fun i => [true, false].map fun long j =>
    if j ≠ i then late j else if long then { late j with colong := (late j).colong - 1 }
    else { late j with coshort := (late j).coshort - 1 }
  IO.println s!"{name}: accepted {C.sizes S d 100}, plan {S.allows p 1 2 (exact S)}; entries refused {refused}/{forged.length}; plans refused {plans.countP fun q => !S.allows p 1 2 q}/{plans.length}; deferred {S.allows p 1 2 late}, refused {thin.countP fun q => !S.allows p 1 2 q}/{thin.length}"

#eval do
  let p := params384.p; let q := params521.p
  tryTable "half50x384" half50x384 Half.cert 94 p
  tryTable "half52x384" half52x384 Half.cert 94 p
  tryTable "half60x384" half60x384 Half.cert 94 p
  tryTable "three51x384" three51x384 Three.cert 95 p
  tryTable "three60x384" three60x384 Three.cert 95 p
  tryTable "fifty50x384" fifty50x384 Fifty.cert 79 p
  tryTable "half50x521" half50x521 Half.cert 94 q
  tryTable "half52x521" half52x521 Half.cert 94 q
  tryTable "half60x521" half60x521 Half.cert 94 q
  tryTable "three51x521" three51x521 Three.cert 95 q
  tryTable "three60x521" three60x521 Three.cert 95 q
  tryTable "fifty50x521" fifty50x521 Fifty.cert 79 q
