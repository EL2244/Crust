import Lang.Trace
/-! The work of a call: nodes of expressions, turns of loops, and words that are copied, hashed, stored or sent. -/
namespace MlDsa.Lang

def Expr.nodes : Expr → Nat
  | .lit _ | .var _ | .len _ => 1
  | .get _ e | .tab _ e | .low _ e | .fit _ e => 1 + e.nodes
  | .bin _ _ a b => 1 + a.nodes + b.nodes
  | .sel c a b => 1 + c.nodes + a.nodes + b.nodes
/-- The value, and 0 at a fault: what follows a fault in the same statement is counted although it does not run. -/
def Expr.val (s : St) (e : Expr) : Nat := (e.eval s).getD 0
def Slice.words (s : St) (x : Slice) : Array Nat := s.read ⟨x.a, x.off.val s, x.len.val s⟩
def Slice.work (s : St) (x : Slice) : Nat := x.off.nodes + x.len.nodes + (x.words s).size
/-- The words of a frame. -/
def St.words (s : St) : Nat := s.vars.size + (s.arrs.toList.map (1 + ·.size)).sum
/-- n turns from index k on; w is the work of the body, f its final state. -/
def turns (w : Nat → St → Nat) (f : Nat → St → Option St) : Nat → Nat → St → Nat
  | 0, _, _ => 0
  | n + 1, k, s => 1 + w k s + (f k s).elim 0 (turns w f n (k + 1))

def work (O : Oracle) : Stmt → St → Nat
  | .skip, _ | .stop, _ => 1
  | .seq a b, s => work O a s + (full O a s []).1.elim 0 (work O b)
  | .set _ e, _ | .reveal _ e, _ => 1 + e.nodes
  | .put _ i e, _ => 1 + i.nodes + e.nodes
  | .ite c a b, s => 1 + c.nodes + if c.val s = 0 then work O b s else work O a s
  | .for i lo hi b, s => 1 + lo.nodes + hi.nodes + turns (fun k s => work O b (s.set i k))
      (fun k s => (full O b (s.set i k) []).1) (hi.val s - lo.val s) (lo.val s) s
  | .call h b res _ args arrs, s =>
    let t := h.frame (args.map (·.val s)) (arrs.map (·.words s))
    1 + res.nodes + (args.map (·.nodes)).sum + (arrs.map (·.work s)).sum + t.words + work O b t
  | .xof _ y ys, s => (1 + y.work s / 64) * (64 + (ys.map (·.work s)).sum)
  | .reveals y z, s | .reply y z, s => 1 + y.work s + z.work s

/-- The work of one call of an entry. -/
def Proc.work (O : Oracle) (p : Proc) (ins : List Bytes) : Nat :=
  let s := p.head.frame [] (ins.map (·.toArray))
  s.words + Lang.work O p.body s

end MlDsa.Lang
