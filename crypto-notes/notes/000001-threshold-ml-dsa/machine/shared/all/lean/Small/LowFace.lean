import Small.LowerC
import Small.Info
import Small.Stmt
import Processor.TrFacts
/-! What the lowering gives. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

def encode (w : W) (l : List Nat) : Bytes := l.flatMap fun v => (List.range (nb w)).map fun k => v >>> (8 * k) % 256
def _root_.Threshold.Lang.Stmt.hashes : Stmt → List (Dom × Nat)
  | .seq a b | .ite _ a b => a.hashes ++ b.hashes
  | .for _ _ _ b => b.hashes
  | .xof d _ parts => [(d, parts.length)]
  | _ => []

/-- The procedures L are closed under calls, the callees P hold their code, and the binary holds their tables. -/
structure Linked (C : Cfg) (P : Nat → Option Callee) (tbl : Nat → Option Info) (I : Image) (L : List Proc) : Prop where
  outs : ∀ k ∈ [1, 2, 3], P k = some (.out k)
  calls : ∀ p ∈ L, ∀ q ∈ p.body.direct, q ∈ L ∧ (inline q.head q.body = false →
    ∃ f i, fnOf C q = some f ∧ P (key q.head.name) = some (.proc f) ∧ tbl (key q.head.name) = some i ∧ ranked tbl i f = true)
  hooks : ∀ p ∈ L, ∀ x ∈ p.body.hashes, P (key (hasher x.1 x.2).head.name) = some (.hook x.1 x.2)
  tables : ∀ p ∈ L, ∀ T ∈ p.tables, ∀ off, C.tab.lookup (key T.name) = some off →
    (∀ v ∈ T.data.toList, v < T.w.lim) ∧ (I.bytes.drop off).take (T.data.size * nb T.w) = encode T.w T.data.toList ∧
      off + T.data.size * nb T.w ≤ I.bytes.length

variable (c : Call)
/-- The state of the intermediate code at the start of the body q of the entry: all but the workspace may be used. -/
def Call.first (q : Fn) (m : Array Nat) : Ir.St :=
  ⟨Ir.bind q.ps (c.P.io :: c.args.drop 2), m, c.rights.read, c.rights.write.drop 1, 0⟩
def Call.dyn (y : Ctx) : Dyn := Dyn.enter ⟨c.P.code, c.P.io, 0, [], c.lens, c.durable⟩ c.P.work y c.P.arr

/-- Part L. The body of the entry p in the intermediate form has the events of p. -/
def Lowers (C : Cfg) : Prop :=
  ∀ (P tbl L) (p : Proc) (q f y n ps) (me : Info) (c : Call) (O : Oracle) (m : State) (ins),
    p.shape = true → (∃ sc, p.body.wf p.head true [] [] = .ok sc) → c.head = p.head →
    Linked C P tbl c.I (p :: L) → lowFn C true p = some (q, f) → frameOf C true p.head p.body = some (y, n, ps) →
    ranked tbl me q = true → me.room ≤ c.work → c.Ready m ins → Ev.fault ∉ trace O p ins →
    let t := upTo c.durable [] 0 (trace O p ins)
    ∃ u b s, run (c.env O P) (me.deep + 1) q c.P.work (c.first q m.mem) = some (u, b, s) ∧ noLeak u = noLeak t ∧
      Turns (f (c.dyn y) 0 fun _ => .done) t u .done

end Small
