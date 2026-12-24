import Lang.StepsDef
import Lang.EraseDef
/-! The erased run with a clock. mark n takes words from outside for a place that holds words up to n; tick n counts work. -/
namespace MlDsa.Lang
universe u
section
variable {m : Type → Type u} [Monad m] (ask : XQ → m Chunk) (leak : Leak → m Unit) (mark : Nat → m (List Nat)) (tick : Nat → m Unit)
  (halt : m St)

def valueT (s : St) (e : Expr) : m Nat := do leak (.words (e.leak s)); pure ((e.eval s).getD 0)
def shownT (s : St) (e : Expr) : m Nat := do let v ← valueT leak s e; leak (.words [v]); pure v
def regionT (s : St) (x : Slice) : m Region := do
  let off ← shownT leak s x.off
  let len ← shownT leak s x.len
  pure ⟨x.a, off, len⟩
def loopT (f : Nat → St → m St) : Nat → Nat → St → m St
  | 0, _, s => pure s
  | n + 1, k, s => do tick 1; loopT f n (k + 1) (← f k s)

def timed : Head → Stmt → St → m St
  | _, .skip, s => do tick 1; pure s
  | g, .seq a b, s => do timed g b (← timed g a s)
  | _, .set x e, s => do tick (1 + e.nodes); pure (s.set x (← valueT leak s e))
  | _, .put a i e, s => do
    tick (1 + i.nodes + e.nodes)
    let j ← shownT leak s i
    let v ← valueT leak s e
    pure (s.change a (wr · j v))
  | g, .ite c a b, s => do tick (1 + c.nodes); if (← shownT leak s c) = 0 then timed g b s else timed g a s
  | g, .for i lo hi body, s => do
    tick (1 + lo.nodes + hi.nodes)
    let l ← shownT leak s lo
    let h ← shownT leak s hi
    loopT tick (fun k s => timed g body (s.set i k)) (h - l) l s
  | _, .call h body res x args arrs, s => do
    let vs ← args.mapM (valueT leak s)
    let rs ← arrs.mapM (regionT leak s)
    tick (1 + res.nodes + (args.map (·.nodes)).sum + (arrs.map (·.work s)).sum + (h.frame vs (rs.map s.read)).words)
    let t ← timed h body (h.frame vs (rs.map s.read))
    let v ← valueT leak t res
    let s := back t 0 h.params rs s
    pure (match x with | some x => s.set x v | none => s)
  | _, .xof d dst parts, s => do
    let rs ← parts.mapM (regionT leak s)
    let r ← regionT leak s dst
    tick ((1 + (dst.off.nodes + dst.len.nodes + min r.len (s.arr r.a).size) / 64) * (64 + (parts.map (·.work s)).sum))
    leak (.hash d (rs.map (·.len)) r.len)
    let y ← xof ask d (rs.flatMap fun r => (s.read r).toList) (min r.len (s.arr r.a).size)
    pure (s.write r y.toArray)
  | g, .reveal x e, s => do
    tick (1 + e.nodes)
    let _ ← valueT leak s e
    pure (s.set x ((← mark ((g.vars.map (·.w.lim - 1)).getD x 0)).headD 0))
  | g, .reveals dst src, s => do
    tick (1 + dst.work s + src.work s)
    let r ← regionT leak s dst
    let _ ← regionT leak s src
    pure (s.write r (← mark (((g.params ++ g.locals).map (·.w.lim - 1)).getD dst.a 0)).toArray)
  | _, .reply a b, s => do
    tick (1 + a.work s + b.work s)
    let _ ← regionT leak s a
    let _ ← regionT leak s b
    let _ ← mark 255
    pure s
  | _, .stop, _ => do tick 1; halt
end

/-- The words still to be taken, and the work so far. The clock stops when no words are left or they do not fit their place.
Words beyond the length of their place are charged to their maker. -/
abbrev Clock := OptionT (StateM (List (List Nat) × Nat))
def Clock.tick (n : Nat) : Clock Unit := fun x => (some (), x.1, x.2 + n)
def Clock.mark (n : Nat) : Clock (List Nat) := fun
  | (l :: r, t) => if l.all (· ≤ n) then (some l, r, t) else (none, r, t)
  | x => (none, x)
/-- The work of the erased run of an entry that takes these words from outside. -/
def Proc.erasedWork (O : Oracle) (p : Proc) (ins : List Bytes) (words : List (List Nat)) : Nat :=
  let s := p.head.frame [] (ins.map (·.toArray))
  (timed (m := Clock) (fun q => pure (O q)) (fun _ => pure ()) Clock.mark Clock.tick failure p.head p.body s (words, s.words)).2.2

end MlDsa.Lang
