import Sylvanite.Spec.Uc.Jkx
/-!
The simulator for Fig. 3 that is built from a simulator `X` for Spec/Uc/Functionality. It keeps that
functionality's books on blank inputs and turns each value read or bought into messages of Fig. 3.
-/
namespace Sylvanite.Final.Uc.Jkx
variable {Q O : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}
  {W : World Q R O} (X : Uc.Simulator M W Leak) (verifiable : Bool) (lim : ℕ∞) (tag : Bytes) (len : ℕ)

abbrev Prog (W : World Q R O) := Comp (Act W) (Act.Ans W)

def send (c : Cmd) : Prog W (Option O) := Comp.ask (Q := Act W) (R := Act.Ans W) (.cmd c)

/-- The calls of `X`. The number names the adversary's own sub-sessions and prefixes. -/
def relay : ∀ q : (W.M.E ⊕ (Q ⊕ Point)) ⊕ Triple, Fn × ℕ →
    Prog W (SumR (SumR W.M.RE (SumR R fun _ => O)) (fun _ => Option O) q × (Fn × ℕ))
  | .inl (.inl e), s => (·, s) <$> Comp.ask (Q := Act W) (R := Act.Ans W) (.effect s.1.locked e)
  | .inl (.inr (.inl q)), s => (·, s) <$> Comp.ask (Q := Act W) (R := Act.Ans W) (.hash q)
  | .inl (.inr (.inr p)), s => if s.1.locked p then pure (W.blank, s) else
    (fun y => (y.getD W.blank, s)) <$> send (.offline (p.1, p.2.1) p.2.2)
  | .inr (i, t, x), (f, c) =>
    match f.spend i t 1 with
    | none => pure (none, f, c)
    | some g => if i ∈ f.corrupt then (·, g, c) <$> send (.offline (.own i, t) x) else do
      let _ ← send (.eval c x)
      let _ ← send (.prefixU c true (.inr c))
      (·, g, c + 1) <$> send (.rcv c true (.own i, t))

abbrev Inner := X.σ × Fn × ℕ

/-- One step of `X`. -/
def run (q : (M.E ⊕ Q) ⊕ SimQ) (s : Inner X) :
    Prog W (SumR (SumR M.RE R) (SimQ.Ans Leak) q × Inner X) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> (X.step q s.1).sim relay s.2

/-- A user gets the value of function `i`; for a compromised server the adversary first makes a
ticket. -/
def deliver (n : ℕ) (i : Index) (f : Fn) (c : ℕ) : Prog W ℕ := do
  let c ← if 0 ∈ f.corrupt then do
      let _ ← send (.sndr c)
      (fun _ => c + 1) <$> send (.prefixS c true (.inr c))
    else pure c
  (fun _ => c) <$> send (.rcv n false (i, tag))

def react : Note → Parties × Inner X → Prog W (Msg Leak × (Parties × Inner X))
  | .init, (p, s) => do
    let ((l, k), t, f, c) ← run X (.inr (.key none)) s
    let k := k.filter fun k => some k.2 ∉ f.keys ∧ some k.2 ∉ f.held ∧ f.named.lookup k.1 = none
    pure ((l, k.toList.flatMap fun k => [k.1, k.2]), { p with ref := k.elim [] Prod.snd }, t,
      { f with keys := f.keys ++ [k.map Prod.snd], named := k.toList ++ f.named }, c)
  | .offline, (p, s) => (fun o => ((o.1.1, []), p, o.2)) <$> run X (.inr (.permit 0 tag len)) s
  | .eval n _, (p, s) => pure (([], []), { p with user := Function.update p.user n (.waiting []) }, s)
  | .sndr n, (p, s) => pure (([], []), { p with sender := Function.update p.sender n .waiting }, s)
  | .net .compromise, (p, t, f, c) => (fun o => (([], o.1.toList), p, o.2)) <$>
      run X (.inr (.corrupt 0)) (t, { f with corrupt := 0 :: f.corrupt }, c)
  | .net (.key n pk), (p, s) =>
    match p.user n with
    | .waiting _ => do
      let ((l, r), t, f, c) ← run X (.inr (.load (.full pk none))) s
      let r := r.filter fun r => (f.wanted (.full pk none)).all (· = r)
      let f := { f with held := f.held ++ [r], named := naming (.full pk none) r ++ f.named }
      let p := { p with user := Function.update p.user n (.running p.count), count := p.count + 1 }
      let some ref := r | pure ((l ++ [], []), p, t, { f with sessions := f.sessions ++ [none] }, c)
      let ((l', req), t, f, c) ← run X (.inr (.start f.sessions.length (p.count - 1) tag [len])) (t, f, c)
      let req := req.filter fun req => f.fresh S.reqId ref tag req ∧ 1 = S.nOut
      let f := { f with sessions := f.sessions ++ [req.map (⟨ref, tag, ·, [[]], true⟩)] }
      let some req := req | pure ((l ++ l', []), p, t, f, c)
      (fun _ => ((l ++ l', [req]), p, t, f, c)) <$> send (.prefixU n false (.inl (ref, S.reqId req)))
    | _ => pure (([], []), p, s)
  | .net (.req n req), (p, s) => if p.sender n ≠ .waiting then pure (([], []), p, s) else do
    let ((l, ok), t, f, c) ← run X (.inr (.accept 0 tag req)) s
    let p := { p with sender := Function.update p.sender n .done }
    if !ok then pure ((l, []), p, t, f, c) else
    let _ ← send (.prefixS n false (.inl (p.ref, S.reqId req)))
    let (resp, t, f, c) ← run X (.inr (.respond 0 tag req)) (t, f.grant S.reqId S.nOut 0 tag req, c)
    pure ((l, [resp]), p, t, { f with answers := ((0, tag, req), resp) :: f.answers }, c)
  | .net (.resp n resp), (p, t, f, c) =>
    match p.user n with
    | .running j =>
      match f.sessions[j]?.join with
      | none => pure (([], []), p, t, f, c)
      | some s => if lim ≤ f.rejected then pure (([], []), p, t, f, c) else do
        let ((l, v), t, f, c) ← run X (.inr (.finish j resp)) (t, f, c)
        let f := { f with sessions := f.sessions.set j (some { s with isOpen := false }) }
        match if s.isOpen then f.settle S.reqId verifiable s resp v else none with
        | none => pure ((l, []), p, t, { f with rejected := f.rejected + 1 }, c)
        | some (is, f) => (fun c => ((l, []), p, t, f, c)) <$> deliver tag n (is.headD (.own 0)) f c
    | _ => pure (([], []), p, t, f, c)

def simulator : Simulator W M Leak where
  σ := Parties × Inner X
  init := ({}, X.init, {}, 0)
  step
    | .inl q, s => (fun o => (o.1, s.1, o.2)) <$> run X (.inl q) s.2
    | .inr m, s => react S X verifiable lim tag len m s

end Sylvanite.Final.Uc.Jkx
