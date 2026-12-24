import Moulin.Refines
/-! The erased run with its own public store: it takes only the revealed words from outside. -/
namespace Threshold.Moulin
open Lang
universe u

/-- The words still to be revealed, and what has been seen. -/
abbrev ES := List (List Nat) × Seen
section
variable {m : Type → Type u} [Monad m] (ask : XQ → m Chunk)
def tell (e : Ev Bytes) : OptionT (StateT ES m) Unit := modify fun s => (s.1, s.2 ++ [e])
def word : OptionT (StateT ES m) (List Nat) := modifyGet fun s => (s.1.headD [], s.1.tail, s.2 ++ [.reveal (s.1.headD [])])
def valueM (s : St) (e : Expr) : OptionT (StateT ES m) Nat := do tell (.leak (e.leak s)); pure ((e.eval s).getD 0)
def shownM (s : St) (e : Expr) : OptionT (StateT ES m) Nat := do let v ← valueM s e; tell (.leak [v]); pure v
def regionM (s : St) (x : Slice) : OptionT (StateT ES m) Region := do
  let off ← shownM s x.off
  let len ← shownM s x.len
  pure ⟨x.a, off, len⟩
def execM : Stmt → St → OptionT (StateT ES m) St
  | .skip, s => pure s
  | .seq a b, s => do execM b (← execM a s)
  | .set x e, s => do pure (s.set x (← valueM s e))
  | .put a i e, s => do
    let j ← shownM s i
    let v ← valueM s e
    pure (s.change a (wr · j v))
  | .ite c a b, s => do if (← shownM s c) = 0 then execM b s else execM a s
  | .for i lo hi body, s => do
    let l ← shownM s lo
    let h ← shownM s hi
    loop (fun k s => execM body (s.set i k)) (h - l) l s
  | .call h body res x args arrs, s => do
    let vs ← args.mapM (valueM s)
    let rs ← arrs.mapM (regionM s)
    let t ← execM body (h.frame vs (rs.map s.read))
    let v ← valueM t res
    let s := back t 0 h.params rs s
    pure (match x with | some x => s.set x v | none => s)
  | .xof d dst parts, s => do
    let rs ← parts.mapM (regionM s)
    let r ← regionM s dst
    tell (.hash d (rs.map (·.len)) r.len)
    let y ← OptionT.lift (xof (fun q => StateT.lift (ask q)) d (rs.flatMap fun r => (s.read r).toList) (min r.len (s.arr r.a).size))
    pure (s.write r y.toArray)
  | .reveal x e, s => do let _ ← valueM s e; pure (s.set x ((← word).headD 0))
  | .reveals dst src, s => do
    let r ← regionM s dst
    let _ ← regionM s src
    pure (s.write r (← word).toArray)
  | .commit dst src _, s => do
    let r ← regionM s dst
    let _ ← regionM s src
    tell (.commit (s.arr r.a).toList)
    pure s
  | .reply a b, s => do
    let r ← regionM s a
    let _ ← regionM s b
    tell (.reply (s.read r).toList [])
    pure s
  | .stop, _ => failure
end
/-- What is seen of a call, from its public inputs, the lengths of sec, priv and coins, and the words ws. -/
def erased (p : Lang.Proc) (pub inp msg : Bytes) (sec priv coins : Nat) (ws : List (List Nat)) : Orc Seen :=
  if p.head.params.length ≠ 6 then .ret [] else
  ((execM (m := Orc) (fun q => .ask q .ret) p.body (p.head.frame [] ([pub, .replicate sec 0, inp, msg, .replicate priv 0,
    .replicate coins 0].map (·.toArray)))).run.run (ws, [])).map (·.2.2)
end Threshold.Moulin
