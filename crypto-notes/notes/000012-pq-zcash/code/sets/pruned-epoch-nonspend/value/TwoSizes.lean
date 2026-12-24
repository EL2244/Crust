import Advice.ChildMap
import LedgerRules.DialInvariance
import ShortChild.ShortChildClosedTest
/-! The circuit tests that the theorems on two sizes of history proof take as hypotheses. SET is "test" or "std", NAME is S, V4096 or V16384.
twosizes text SET NAME FILE : writes the operations of a circuit for the compiler.
twosizes check SET NAME CIRCUIT EXPANDED ADVICE : runs the test. Only the tests are trusted. -/
open CompiledCircuits Advice Advice.WalletParts Advice.CircuitText

/-- the test parameters of the tower, and the parameters of the theorem follow -/
def parameters (set : String) (K : Nat) : Cfg :=
  if set = "std" then { Cfg.stdFour with K } else { Cfg.stdFour with K, L := 512, lag := 512, own := 1, win := 0 }

/-! The short verifier has the text of the long one at another shape and under another tag. -/
def shortShape (c : Cfg) : HiddenChild.Sh := { c.child with LR := 10, lv := c.childShort.lv, wR := 0, wF := 0 }
def shortCircuit (c : Cfg) : Circuit :=
  let s := ShortChildVerifier.run c.childShort true; let p := (toProg c.HShort (s.cv ++ s.ext.toList)).1; let (u, n) := HistoryUnits.ofVariables (shortShape c) 4
  ⟨8, 34, 2, n + 8, fun u => (u % 4, u / 4), [mainV c, { p, names := s.z.toList.map (·.1.replace " " "-"), words := true, unit := (u[·]?), seeds := HistoryUnits.seeds p u n }]⟩
def shortAdvice (c : Cfg) (g : Prog × Lay) : HiddenVerifierText.Map × Prog × Lay :=
  let s := ShortChildVerifier.run c.childShort true
  let named := ((toProg c.HShort (s.cv ++ s.ext.toList)).2.drop s.cv.length).toArray
  let tagged : Std.HashMap Nat Nat := g.1.ops.zipIdx.foldl (fun m (o, r) => match o with
    | .app (.call ..) (a :: _) => (match g.1.ops[a]! with | .app (.cst k) _ => m.insert k.toNat (g.2.blk r) | _ => m)
    | _ => m) {}
  let squeezes : Std.HashMap Nat Nat := .ofList (s.sp.toList.zipIdx.flatMap fun (x, n) => x.sq.zipIdx.map fun (b, j) => (b, tagged.getD (ShortChildVerifier.tg 2 n j).toNat 0))
  let m : HiddenVerifierText.Map := ⟨fun b => if 2 ^ 20 ≤ b then g.2.blk named[b - 2 ^ 20]! else squeezes.getD b (ChildMap.column (g.2.var (256 * b + 168)) / 256),
    fun w => if 2 ^ 28 ≤ w then ChildMap.column (g.2.f named[w / 256 - 2 ^ 20]! 0) else ChildMap.column (g.2.var w)⟩
  let p := (toProg (ShortChildVerifier.pureS c.childShort) []).1
  let p := { p with port := (p.port.map (·.1)).zip (g.1.port.map (·.2)) }
  (m, p, ChildMap.follow g p fun i => vr (m.c i))

def circuit (set : String) : String → Circuit
  | "S" => circuitS (parameters set 16384)
  | "V4096" => shortCircuit (parameters set 4096)
  | _ => circuitV (parameters set 16384)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["text", set, name, file] => (circuit set name).write file; pure 0
  | ["check", set, name, cf, xf, af] =>
    let c0 ← IO.FS.readBinFile cf; let ex ← IO.FS.readBinFile xf
    let l := (circuit set name).advice (← IO.FS.readBinFile af)
    let (p, L) :: g :: gs := l | throw (.userError "advice")
    let long := parameters set 16384; let short := parameters set 4096
    let (test, r) := match name with
      | "S" => ("check", long.check .s c0 ex p L (g :: gs) (advOf l))
      | "V4096" => let (m, e) := shortAdvice short g; ("checkCShort", short.checkCShort c0 ex p L g (advOf l) m e)
      | _ => let m := ChildMap.map long g; ("checkC", long.checkC c0 ex p L g (advOf l) m (ChildMap.arithmetic long g m))
    IO.println s!"{set} {name} {test}: {r}"
    pure (if r then 0 else 1)
  | _ => throw (.userError "twosizes text SET NAME FILE | check SET NAME CIRCUIT EXPANDED ADVICE")
