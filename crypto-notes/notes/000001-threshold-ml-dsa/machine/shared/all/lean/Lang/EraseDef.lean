import Lang.Sem
/-! The erased run: the program on dummy secrets, without checks. It asks the oracle, computes the leakage, and takes each
event that is no leakage (reveal, commit, reply) from outside, as the adversary sees it. -/
namespace Threshold.Lang

abbrev Seen := List (Ev Bytes)
inductive Leak | words (l : List Nat) | hash (d : Dom) (parts : List Nat) (out : Nat)
def Leak.ev : Leak → Ev Bytes | .words l => .leak l | .hash d l n => .hash d l n

inductive Sim
  | done
  | ask (q : XQ) (k : Chunk → Sim)
  | leak (e : Leak) (k : Sim)
  | mark (k : Ev Bytes → Sim)

universe u in
/-- Runs the tree on the given events until it ends or waits for one more: what is seen, and the rest of the tree. -/
def Sim.feed {m : Type → Type u} [Monad m] (ask : XQ → m Chunk) : Sim → Seen → m (Seen × Sim)
  | .done, _ => pure ([], .done)
  | .ask q k, l => do (k (← ask q)).feed ask l
  | .leak e k, l => do let r ← k.feed ask l; pure (e.ev :: r.1, r.2)
  | .mark k, [] => pure ([], .mark k)
  | .mark k, x :: l => do let r ← (k x).feed ask l; pure (x :: r.1, r.2)

/-- Trees in continuation style. -/
def K (α : Type) := (α → Sim) → Sim
instance : Monad K where
  pure a := fun k => k a
  bind x f := fun k => x fun a => f a k
def K.ask (q : XQ) : K Chunk := Sim.ask q
def K.leak (e : Leak) : K Unit := fun k => .leak e (k ())
/-- The words that the next event makes public. -/
def K.mark : K (List Nat) := fun k => .mark fun | .reveal w => k w | .commit w => k w | _ => k []

def value' (s : St) (e : Expr) : K Nat := do K.leak (.words (e.leak s)); pure ((e.eval s).getD 0)
def shown' (s : St) (e : Expr) : K Nat := do let v ← value' s e; K.leak (.words [v]); pure v
def region' (s : St) (x : Slice) : K Region := do
  let off ← shown' s x.off
  let len ← shown' s x.len
  pure ⟨x.a, off, len⟩
def loop' (f : Nat → St → K St) : Nat → Nat → St → K St
  | 0, _, s => pure s
  | n + 1, k, s => do loop' f n (k + 1) (← f k s)

def exec' : Stmt → St → K St
  | .skip, s => pure s
  | .seq a b, s => do exec' b (← exec' a s)
  | .set x e, s => do pure (s.set x (← value' s e))
  | .put a i e, s => do
    let j ← shown' s i
    let v ← value' s e
    pure (s.change a (wr · j v))
  | .ite c a b, s => do if (← shown' s c) = 0 then exec' b s else exec' a s
  | .for i lo hi body, s => do
    let l ← shown' s lo
    let h ← shown' s hi
    loop' (fun k s => exec' body (s.set i k)) (h - l) l s
  | .call h body res x args arrs, s => do
    let vs ← args.mapM (value' s)
    let rs ← arrs.mapM (region' s)
    let t ← exec' body (h.frame vs (rs.map s.read))
    let v ← value' t res
    let s := back t 0 h.params rs s
    pure (match x with | some x => s.set x v | none => s)
  | .xof d dst parts, s => do
    let rs ← parts.mapM (region' s)
    let r ← region' s dst
    K.leak (.hash d (rs.map (·.len)) r.len)
    let y ← xof K.ask d (rs.flatMap fun r => (s.read r).toList) (min r.len (s.arr r.a).size)
    pure (s.write r y.toArray)
  | .reveal x e, s => do let _ ← value' s e; pure (s.set x ((← K.mark).headD 0))
  | .reveals dst src, s => do
    let r ← region' s dst
    let _ ← region' s src
    pure (s.write r (← K.mark).toArray)
  | .commit dst src _, s => do
    let r ← region' s dst
    let _ ← region' s src
    pure (s.write { r with off := 0 } (← K.mark).toArray)
  | .reply a b, s => do
    let _ ← region' s a
    let _ ← region' s b
    let _ ← K.mark
    pure s
  | .stop, _ => fun _ => .done

/-- The erased run of p on inputs whose secret parts are dummies. -/
def erase (p : Proc) (ins : List Bytes) : Sim := exec' p.body (p.head.frame [] (ins.map (·.toArray))) fun _ => .done
/-- The erased run of an entry, from its public inputs and the lengths of sec, priv and coins. -/
def eraseEntry (p : Proc) (pub inp msg : Bytes) (sec priv coins : Nat) : Sim :=
  erase p [pub, .replicate sec 0, inp, msg, .replicate priv 0, .replicate coins 0]

end Threshold.Lang
