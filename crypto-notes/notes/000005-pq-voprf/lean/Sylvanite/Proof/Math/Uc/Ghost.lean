import Sylvanite.Spec.Math.Uc.Ghost
import Sylvanite.Spec.Uc.Forger
import Sylvanite.Proof.Math.Uc.Rename
import Sylvanite.Proof.Math.Uc.Absorb
/-! The worlds between the first hybrid and the forger. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F]
  [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} (U : Aux P) (bytes : O → Bytes)

/-- A session: its key, tag, inputs (the fresh ones under an honest key, whose number is given) and
state. -/
structure GSession (C : S.ClientSim) where
  ck : S.CK
  tag : Bytes
  inputs : List Bytes
  own : Option ℕ
  st : C.St

structure Ghost (C : S.ClientSim) (F : Type) where
  servers : S.Servers := {}
  clients : S.Clients := {}
  sessions : List (Option (GSession C)) := []
  /-- The fresh inputs of the sessions that started. -/
  nonces : List Triple := []
  /-- The candidates that the forger tests, as functions of the correct symbol. -/
  tested : List (Triple × (F → F)) := []

noncomputable def gplain {α} (c : Comp Q (fun _ => A) α) : RProg Q (Name Q F) A α :=
  c.subst fun q => Comp.ask (RQ.plain q)

variable (P) in
/-- The reference of key `p.1` and the correct symbol at `p`. -/
noncomputable def symbolAt (sv : S.Servers) (p : Triple) : Comp Q (fun _ => A) (Option (Bytes × F)) :=
  match sv.keys[p.1]?.join with
  | some k => Option.map (S.ref k.1, ·) <$> P.symbol (P.key k.1) (S.ref k.1) p.2.1 p.2.2
  | none => pure none

/-- The operations, answered with the secret keys and simulated clients. -/
noncomputable def ghost : ∀ q : Op Q F, Ghost C F → RProg Q (Name Q F) A (q.Ans A O Leak × Ghost C F)
  | .srv q, s => (fun o => (o.1, { s with servers := o.2 })) <$> gplain (S.servers q s.servers)
  | .cli (.load l), s => (fun o => (o.1, { s with clients := o.2 })) <$>
      gplain (S.clients ⊤ (.load l) s.clients)
  | .cli (.start k t xs), s =>
    match s.clients.keys[k]?.join with
    | none => pure (([], none), { s with sessions := s.sessions ++ [none] })
    | some ck => (fun o => (([o.1], o.2.map Prod.fst), { s with
        sessions := s.sessions ++ [o.2.map fun r => ⟨ck, t, xs, none, r.2⟩] })) <$>
        gplain (C.start ck t (xs.map List.length))
  | .cli (.finish j resp), s =>
    match s.sessions[j]?.join with
    | none => pure (([], none), s)
    | some e => gplain do
      let ((l, d), st) ← C.finish e.st resp
      let s := { s with sessions := s.sessions.set j (some { e with st := st }) }
      let some d := d | pure (([l], none), s)
      let ys ← (((if e.own.isSome then [] else e.inputs).zip d).take S.nOut).mapM fun xd => do
        let some c ← P.symbol (U.keyOf e.ck) (S.cref e.ck) e.tag xd.1 | pure []
        (fun a => bytes (P.split a).1) <$> Comp.ask (P.last (S.cref e.ck, e.tag, xd.1, P.dev xd.2 * c))
      pure (([l], some ys), s)
  | .start i _ k t lens, s =>
    (if U.okLens lens then List.map bytes <$> Comp.coin (draw O S.nOut) else pure []) >>= fun xs : List Bytes =>
    (match s.clients.keys[k]?.join with
    | none => pure (([], none), { s with sessions := s.sessions ++ [none] })
    | some ck => (fun o => (([o.1], o.2.map Prod.fst), { s with
        sessions := s.sessions ++ [o.2.map fun r => ⟨ck, t, xs, some i, r.2⟩]
        nonces := (if o.2.isSome then xs.map (i, t, ·) else []) ++ s.nonces })) <$>
        gplain (C.start ck t lens))
  | .finish j resp, s =>
    match s.sessions[j]?.join with
    | none => pure (([], none), s)
    | some e => (fun o => (([o.1.1], o.1.2.map (·.map P.dev)), { s with
        sessions := s.sessions.set j (some { e with st := o.2 })
        tested := (((e.inputs.zip (o.1.2.getD [])).take S.nOut).map fun xd =>
          ((e.own.getD 0, e.tag, xd.1), (P.dev xd.2 * ·))) ++ s.tested })) <$> gplain (C.finish e.st resp)
  | .test p _ v, s => (fun c => (decide (c.map Prod.snd = some v),
      { s with tested := (p, fun _ => v) :: s.tested })) <$> gplain (symbolAt P s.servers p)
  | .out p δ n, s => do
    let o ← gplain (symbolAt P s.servers p)
    (fun a => ((P.split a).1, s)) <$> Comp.ask (RQ.named
      (P.last (o.elim [] Prod.fst, p.2.1, p.2.2, δ * o.elim 0 Prod.snd)) n)
  | .last q n, s => (·, s) <$> Comp.ask (RQ.named q n)

noncomputable def ghostStep : ∀ q : ((Rom Q A).E ⊕ Q) ⊕ Op Q F, Ghost C F →
    RProg Q (Name Q F) A (SumR (SumR (Rom Q A).RE fun _ => A) (Op.Ans A O Leak) q × Ghost C F)
  | .inl (.inl e), _ => e.elim
  | .inl (.inr q), s => (·, s) <$> Comp.ask (RQ.plain q)
  | .inr q, s => ghost U bytes q s

variable {free : Q → Prop} (lim : ℕ∞) (n m : ℕ) {α : Type} (Z : Env (Rom Q A) free Leak α)

/-- The bookkeeper on the ghost. -/
noncomputable def g2 : RProg Q (Name Q F) A (Books F × Ghost C F) :=
  (books P bytes lim n m Z).sim (ghostStep U bytes) {}

/-- The same with named outputs from a table of its own. -/
noncomputable def inside : Comp Q (fun _ => A) (Books F × Ghost C F) :=
  Prod.fst <$> ((g2 U bytes lim n m Z).subst (RQ.semB P.split)).sim (keepL (ro (unif fun _ => O))) []

/-- A fresh input repeats, or the environment found its symbol. -/
def Touch (b : Books F) (nonces : List Triple) : Prop :=
  ¬ nonces.Nodup ∨ ∃ p ∈ nonces, p ∈ b.known.map Prod.fst

variable (P) in
/-- Whether a wrong candidate has the output of the correct symbol, and whether the function has no
value at a fresh input. -/
noncomputable def audit (s : Ghost C F) : Comp Q (fun _ => A) (Bool × Bool) := do
  let fp ← s.tested.mapM fun e => do
    let some (ref, c) ← symbolAt P s.servers e.1 | pure false
    let a ← Comp.ask (P.last (ref, e.1.2.1, e.1.2.2, e.2 c))
    let a' ← Comp.ask (P.last (ref, e.1.2.1, e.1.2.2, c))
    pure (by classical exact decide (e.2 c ≠ c ∧ (P.split a).1 = (P.split a').1))
  let zero ← s.nonces.mapM fun p => Option.isNone <$> symbolAt P s.servers p
  pure (fp.any id, zero.any id)

noncomputable def audited : PMF ((Books F × Ghost C F) × Bool × Bool) :=
  (Rom Q A).run (hon (do
    let o ← inside U bytes lim n m Z
    (o, ·) <$> audit P o.2))

/-- The fresh inputs on the desk. -/
def Desk.nonces (d : Desk Q O F) : List Triple :=
  d.sessions.reduceOption.flatMap fun e => e.inputs.map (e.i, e.tag, ·)

/-- `red`, then a direct evaluation at each fresh input. -/
noncomputable def judged : DProg Q A Leak ((Books F × Desk Q O F) × Bool) := do
  let o ← red P bytes U.tools lim n m Z
  (fun l => (o, l.all id)) <$> o.2.nonces.mapM fun p =>
    (fun r => r.2.isSome) <$> srv (.value p.1 p.2.1 p.2.2)

/-- The outcome from which the forger wins. -/
def Wins (o : (Books F × Desk Q O F) × Bool) : Prop :=
  o.1.1.short.isSome ∧ ¬ Touch o.1.1 o.1.2.nonces ∧ o.2

/-- `judged` against the servers of `S` and the clients `cl`. -/
noncomputable def against {St} (cl : ∀ q : Cli (List Bytes), Final.Clients S.CK St →
    Comp Q (fun _ => A) (q.Ans Leak × Final.Clients S.CK St)) : PMF ((Books F × Desk Q O F) × Bool) :=
  (Rom Q A).run (Prod.fst <$> serve (both S.servers cl) (judged U bytes lim n m Z) ({}, {}))

/-- A ticket was missing, no other flag is up, the keys are bound to their references, and at most `m` responses
with a deviation were accepted under honest references. -/
def Run.Refused (m : ℕ) {α : Type} (x : Run P α) : Prop :=
  x.1.1.2.flags.refused ∧ ¬ x.1.1.2.flags.odd ∧ ¬ x.1.1.2.flags.reused ∧ ¬ x.1.1.2.flags.dev ∧
    ¬ x.1.1.2.flags.zero ∧ ¬ x.1.2.1.Bad ∧ x.1.1.2.mauled ≤ m

/-- The last queries of the audited world. -/
def tLast (n qH qV qF m : ℕ) : ℕ := qH + qV + qF * (2 * n + 1) + 2 * nTest n qH qF m

/-- All the hash queries of `inside`. -/
def tIn (n cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF m : ℕ) : ℕ :=
  qH + u * (cKey + 1 + cLoad) + qU * cKey + qE * cEval + qL * cLoad + qS * cBlind + qF * cFin +
    (nTest n qH qF m + 3 * qV + qF * (n + 1)) * (cVal + 1)

/-- The hash queries of `judged` with the servers run in place. -/
def tRed (n cKey cLoad cEval cVal qH u qU qE qV qS qF m : ℕ) : ℕ :=
  qH + u * (cKey + 1) + qU * cKey + qE * cLoad + (qE + qF) * cEval +
    (nTest n qH qF m + 2 * qV + qS * n) * (cVal + 1)

/-- The forger's hash queries. -/
def tForge (n cLoad cBlind cEval cFin cVal qH u qE qV qL qS qF m : ℕ) : ℕ :=
  2 * qH + nTest n qH qF m + 2 * qV * cVal + qE * cEval + (qL + u + qE) * cLoad +
    qS * cBlind + (qF + qS) * cFin

end Sylvanite.Final.Uc
