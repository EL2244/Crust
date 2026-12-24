import Rime.OpenForm.Model.Round
import Rime.Model.OpenForm
/-! # The forgery game of the open form

This is the game of Rime/Model/Game.lean with the steps of the open form. A process keeps one state for each step under
its handle, and runs Open.step on it. The adversary can also make it drop a state, as a malformed request does. No step
counts: the counts are conditions of the win. The win is that of the inner game. Released means opened (Open.Given): all
honest signers of a session revealed, and one Sign passed its checks, whether or not a response was sent. Strong is
released, or two strings on one point. Unlike the inner game, this one shows no secrets of failed runs, and has no other
description on the same seeds. -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer
open Classical Finset Function Shared.Games Common Rime.Open
open Model (Counts Face)
variable {ℓ : Line} {W : World ℓ.n} {α : Type}

/-- What a process keeps under its handles: the fresh bytes of an offer, a commitment, and a commitment with its session. -/
structure Store (ℓ : Line) (W : World ℓ.n) where
  (offered : Dig → Option Seed) (committed : Dig → Option (Token ℓ W)) (revealed : Dig → Option (Token ℓ W × Content ℓ))
/-- The store after a step on the states under the handle u, which left the link l. -/
def Store.put (s : Store ℓ W) (u : Dig) (l : Link ℓ W) : Store ℓ W where
  offered := l.offer.elim s.offered fun o => update s.offered o.2 o.1
  committed := match l.other with | some (k, none) => update s.committed u k | _ => s.committed
  revealed := match l.other with | some (k, some c) => update s.revealed u (some (k, c)) | _ => s.revealed
/-- The state that a request takes, as a link, and the store without it. -/
def Store.take (s : Store ℓ W) : Req ℓ W → Dig × Link ℓ W × Store ℓ W
  | .offer => (0, ⟨none, none⟩, s)
  | .commit u .. => (u, ⟨(s.offered u).map (·, u), none⟩, { s with offered := update s.offered u none })
  | .reveal u .. => (u, ⟨none, (s.committed u).map (·, none)⟩, { s with committed := update s.committed u none })
  | .sign u .. => (u, ⟨none, (s.revealed u).map fun y => (y.1, some y.2)⟩, { s with revealed := update s.revealed u none })
/-- The store without the offer (step 0), the commitment (1) or the session (2) under the handle u. -/
def Store.drop (s : Store ℓ W) (u : Dig) : ℕ → Store ℓ W
  | 0 => { s with offered := update s.offered u none } | 1 => { s with committed := update s.committed u none }
  | _ => { s with revealed := update s.revealed u none }
def session (g : Group (setting ℓ W)) (a : Share (setting ℓ W)) (y : Req ℓ W) (s : Store ℓ W) :
    Z ℓ W (Option y.Rep × Store ℓ W × List (Note (setting ℓ W))) :=
  (fun r => (r.1, (s.take y).2.2.put (s.take y).1 r.2.1, r.2.2)) <$> step g a ⟨true, true, fun _ => true⟩ y (s.take y).2.1

inductive Move (ℓ : Line) (W : World ℓ.n)
  | name (p : Description (setting ℓ W)) | start (i : Fin ℓ.n) | deliver (m : ℕ) (r : Reply (setting ℓ W))
  | recover (i : Fin ℓ.n) (r : RecoveryData (setting ℓ W)) | ack (i : Fin ℓ.n) (gid : Dig) | request (m : ℕ) (y : Req ℓ W)
  | drop (m step : ℕ) (u : Dig)
abbrev Move.Reply : Move ℓ W → Type
  | name _ | drop .. => Unit | start _ | deliver .. => Option (Message (setting ℓ W)) | recover .. => Bool | ack .. => Option W.identity.Sig
  | request _ y => Option y.Rep
abbrev Keys (ℓ : Line) (W : World ℓ.n) := Fin ℓ.n → Option W.identity.VK
abbrev Log (ℓ : Line) (W : World ℓ.n) := List (Dig × Fin ℓ.n × Note (setting ℓ W))
structure State (ℓ : Line) (W : World ℓ.n) where
  (seed : Fin ℓ.n → Key) (vk : Keys ℓ W) (description : Option (Description (setting ℓ W))) (runs : List (Fin ℓ.n × Option (Run (setting ℓ W))))
  (processes : List (Group (setting ℓ W) × Held (setting ℓ W))) (kept : ℕ → Store ℓ W) (log : Log ℓ W)
def setup : X (signer ℓ W) (Keys ℓ W × State ℓ W) := do
  let seed ← sample (unif (Fin ℓ.n → Key))
  let xi ← each ℓ.n fun j => if j ∉ W.C then (Rime.H (T := signer ℓ W) (.identity (seed j))).run else pure none
  let vk := fun j => (xi j).map fun y => (W.identity.gen y).1
  pure (vk, ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none⟩, []⟩)
/-- How the game answers each move. The checks on zero outputs of the hash run if zeros holds; the code runs none. -/
def answer (zeros : Bool) : (y : Move ℓ W) → State ℓ W → X (signer ℓ W) (y.Reply × State ℓ W)
  | .name p, s => pure ((), if s.description = none ∧ p.name.length < 256 ∧ Injective p.keys ∧ ∀ j ∉ W.C, s.vk j = some (p.keys j)
      then { s with description := p } else s)
  | .start j, s => match s.description with
    | some p => if j ∉ W.C then
        (Rime.start p (s.seed j) j).run >>= fun o => pure (o.map (·.1), { s with runs := s.runs ++ [(j, o.map (·.2))] })
      else pure (none, s)
    | none => pure (none, s)
  | .deliver m r, s => match s.description, s.runs[m]? with
    | some p, some (j, some a) =>
      (roundZ p (s.seed j) j zeros a r).run >>= fun o => pure (o.map (·.1), { s with runs := s.runs.set m (j, o.bind (·.2)) })
    | _, _ => pure (none, s)
  | .recover j r, s => match s.description with
    | some p => if j ∉ W.C then
        (recover p (s.seed j) j r).run >>= fun o => pure (o.isSome, { s with processes := s.processes ++ o.toList })
      else pure (false, s)
    | none => pure (false, s)
  | .ack j gid, s => if j ∉ W.C then do
      let rnd ← sample (unif Key); (·, s) <$> (signAs (G := setting ℓ W) (s.seed j) "ack" gid rnd).run
    else pure (none, s)
  | .request m y, s => match s.processes[m]? with
    | some (g, a) => (fun r => (r.1, { s with kept := update s.kept m r.2.1, log := r.2.2.map (g.gid, a.i, ·) ++ s.log }))
        <$> (session g a.toShare y (s.kept m)).via (a.answer (T := signer ℓ W))
    | none => pure (none, s)
  | .drop m step u, s => pure ((), { s with kept := update s.kept m ((s.kept m).drop u step) })
/-- The run kept the counts. If least holds, some honest party made at most qG runs; otherwise the party h did. -/
def Within (k : Counts) (least : Prop) (s : State ℓ W) : Prop :=
  s.runs.length ≤ k.qRun ∧ (∃ j ∉ W.C, (least ∨ j = W.h) ∧ s.runs.countP (·.1 = j) ≤ k.qG) ∧
  s.log.countP (·.2.2 matches .offer) ≤ k.qOff ∧ ∀ gid,
    (under (G := setting ℓ W) s.log gid).countP (·.2 matches .commit) ≤ k.qC ∧ #(sessionIds (under (G := setting ℓ W) s.log gid)) ≤ k.qS
def final (k : Counts) (least : Prop) (c : Win) (f : Forgery (setting ℓ W)) (s : State ℓ W) : X (signer ℓ W) Bool :=
  s.description.elim (pure false) fun p => do
    (← (check p f.recoveryData).run).elim (pure false) fun g => (· && decide (Within k least s)) <$>
      verdict (signer ℓ W) c (fun y => call (Ora.f y)) g.pk (under (G := setting ℓ W) s.log g.gid) f.ctx f.msg f.first f.second
variable (zeros : Bool) (Φ : Face (signer ℓ W))
abbrev Replies := Two Φ.Rep (Move.Reply (ℓ := ℓ) (W := W))
abbrev Player (α : Type) := Keys ℓ W → Prog (Φ.O ⊕ Move ℓ W) (Replies Φ) α
def host : (y : Φ.O ⊕ Move ℓ W) → State ℓ W → Prog Φ.Z Φ.V (Replies Φ y × State ℓ W)
  | .inl o, s => (·, s) <$> Φ.shown o
  | .inr y, s => (answer zeros y s).via Φ.text
def game (k : Counts) (least : Prop) (c : Win) : Game (Keys ℓ W) (Replies Φ) (Forgery (setting ℓ W)) :=
  .on Φ.ν (setup.via Φ.text) (host zeros Φ) fun f s => (final k least c f s).via Φ.text
/-- The chance of a win in the game with the code's checks. -/
def chance (k : Counts) (least : Prop) (c : Win) (A : Player Φ (Forgery (setting ℓ W))) : ℝ := (game false Φ k least c).chance A
end Rime.Tie.OpenTie.Outer
