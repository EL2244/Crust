import Advice.WalletParts
import LedgerRules.HiddenChildClosedTest
/-! Advice for checkAsk: where the calls of the history proof's verifier lie in V, and a layout for its arithmetic. Nothing here is trusted. -/
namespace Advice.ChildMap
open CompiledCircuits TowerField Advice.CircuitText

def column (x : Kv) : Nat := (x.headD (0, 0)).1

/-- blocks and words of the text, read off the layout g of the whole verifier -/
def map (c : Cfg) (g : Prog × Lay) : HiddenVerifierText.Map :=
  let s := HiddenChild.run c.child true
  let named := ((toProg c.H (s.cv ++ s.ext.toList)).2.drop s.cv.length).toArray
  let tagged : Std.HashMap Nat Nat := g.1.ops.zipIdx.foldl (fun m (o, r) => match o with
    | .app (.call ..) (a :: _) => (match g.1.ops[a]! with | .app (.cst k) _ => m.insert k.toNat (g.2.blk r) | _ => m)
    | _ => m) {}
  let squeezes : Std.HashMap Nat Nat := .ofList (s.sp.toList.zipIdx.flatMap fun (x, n) => x.sq.zipIdx.map fun (b, j) => (b, tagged.getD (HiddenChild.tg 2 n j).toNat 0))
  ⟨fun b => if 2 ^ 20 ≤ b then g.2.blk named[b - 2 ^ 20]! else squeezes.getD b (column (g.2.var (256 * b + 168)) / 256),
   fun w => if 2 ^ 28 ≤ w then column (g.2.f named[w / 256 - 2 ^ 20]! 0) else column (g.2.var w)⟩

def formKey (x : Rg) : String := toString ((RowChecker.norm (toL (x.at 0).1)).map fun e => (e.1, e.2.c0.toNat))
def opKey : Op → String
  | .app o a => opText o ++ numbers a
  | .out j r => s!"out {j} {r}"
def rename (f : Nat → Nat) : Op → Op
  | .app o a => .app o (a.map f)
  | .out j r => .out j (f r)

/-- A layout for p with variables var. Each register of p is matched to one of g: the same operation on matched arguments, or else one with the same forms. -/
def follow (g : Prog × Lay) (p : Prog) (var : Nat → Kv) : Lay := Id.run do
  let R := (g.1.run g.2 0 (fun _ _ => ()) ()).regs
  let none := g.1.ops.size
  let index := fun (key : Op → Nat → String) => g.1.ops.zipIdx.foldl (fun (m : Std.HashMap String Nat) (o, r) => m.insertIfNew (key o r) r) {}
  let onForms := fun (R : Array Rg) => fun | Op.app o a => opText o ++ toString (a.map fun r => formKey R[r]!) | _ => ""
  let same := index fun o _ => opKey o; let byArgs := index fun o _ => onForms R o; let byValue := index fun _ r => formKey R[r]!
  let mut z : Sy Unit := ⟨#[], true, ()⟩
  let mut src : Array Nat := #[]
  for o in p.ops do
    let r := (same[opKey (rename (src[·]!) o)]?).getD (byArgs.getD (onForms z.regs o) none)
    z := step ⟨var, fun _ => 0, fun _ => g.2.f r⟩ 0 (fun _ _ => ()) z o
    src := src.push (if r = none then byValue.getD (formKey z.regs.back!) none else r)
  let s := src
  return ⟨var, fun _ => 0, fun r => g.2.f s[r]!⟩

/-- the arithmetic alone, on the ports of g -/
def arithmetic (c : Cfg) (g : Prog × Lay) (m : HiddenVerifierText.Map) : Prog × Lay :=
  let p := (toProg (HiddenChild.pureS c.child) []).1
  let p := { p with port := (p.port.map (·.1)).zip (g.1.port.map (·.2)) }
  (p, follow g p fun i => vr (m.c i))

/-- the rows that checkAsk looks for and does not find -/
def missing (c : Cfg) (T : Array RowChecker.Row) (find : RowChecker.Row → Nat) (m : HiddenVerifierText.Map) (e : Prog × Lay) : List RowChecker.Row :=
  let t := HiddenChild.text c.child
  let calls := ((MaskedVerifierText.walk t t.sp [] []).1.map HiddenVerifierText.raw).flatMap fun r => parts (m.r r)
  (calls ++ (e.1.run e.2 0 Array.push #[]).s.toList.map toRow).filter fun r => T[find r]? != some r
end Advice.ChildMap
