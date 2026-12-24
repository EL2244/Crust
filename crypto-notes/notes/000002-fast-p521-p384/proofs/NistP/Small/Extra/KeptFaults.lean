import NistP.Small.Extra.Kept.Mulx384
/-! # Writes to curve, extra and inputs that the driver `kept` refuses -/
namespace NistP.Small.Extra.Mulx384
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text C384 Seam.Mulx384 Text.Mulx384
set_option maxRecDepth 100000

/-- Call a, followed by a write -/
def stayed (text : ℕ → ℕ → ℕ → ℕ → Form → Program) (a n : ℕ) (write : String) : Bool :=
  let D := at' 2 n
  let G := form D a n
  let P := text 35 2 3 n { G with text := G.text ++ write }
  P.funcs.length < 9 || passes (survey (hunting a n) Text.Mulx384.le (keyed (numbers ++ Seam.lanes Seam.Mulx384.D T.length)) (pickTable inlined (T ++ parts'.map some) 0) numberJobs (T.length + parts'.length) D
    [(P, G, trees D.consts a n, given D a n, a != 7, false, secrets a)])
def writes : List (ℕ × ℕ × String) := [(7, 0, "all[41135] = 0"), (7, 0, "all[104] ^= 1"), (7, 0, "all[20000] = 7"), (7, 0, "e.opaque[8703] = 0"), (7, 0, "e.opaque[0] = 0"), (7, 0, "point[95] = 0"),
  (6, 0, "seed[0] ^= 128"), (9, 32, "k[383] = d[383]"), (9, 32, "digest[255] = 0")].map fun x => (x.1, x.2.1, ";\n  " ++ x.2.2)

-- A text that is not read counts as passing, so that no fault is refused for that.
#control kept_unchanged : (9 ≤ (everyKept 35 2 3 0 (form (at' 2 0) 7 0)).funcs.length && stayed everyKept 7 0 "" && stayed everyKept 9 32 ";\n  w.opaque[5] = 0" && writes.all fun x => stayed every x.1 x.2.1 x.2.2) = true
#control kept_faults : (writes.any fun x => stayed everyKept x.1 x.2.1 x.2.2) = false

end NistP.Small.Extra.Mulx384
