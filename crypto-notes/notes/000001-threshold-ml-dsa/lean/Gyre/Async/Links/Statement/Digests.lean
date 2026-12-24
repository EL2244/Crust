import Gyre.Async.Links.Statement
import Gyre.Async.Statement.Solvers
/-! # The game with ideal digests, on records and on lasting links

The arena is the game of `Gyre.Async.Claim`, and the adversaries are classical. The limits of Links/Statement hold. A
forgery counts under a key of the run, whose t is read from true points. The adversary also wins if an honest process, a
client among them, holds an output that has gone astray: its key is not the one that the resharings below its key
generation opened, or the committee of its session did not move it to its own committee. In a resharing that is the old
committee, and in a key generation it is the target itself. The strong win holds the ordinary one, since on links a hold
can rest on forged records. No claim here says that held shares are true, or that the opened key has the values of the
key generation. -/
open Gyre.Async.Approval Gyre.Async.Game Common Adaptive.Records Adaptive.Records.Net
noncomputable section
namespace Gyre.Async.Links
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Digests Gyre.Async.Claim Classical
open scoped BigOperators
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (H : Bytes → Common.Out)

/-- The tables that the game draws before the run. -/
structure Tables (L : Type) [Field L] where
  (u : Public) (τ : Place (V L) → V L) (υ : MulCall (V L) → V L) (ς : SaltName (V L) → ℕ) (π : PadName L → V L)
def Tables.ctx (t : Tables L) : Ctx Fq (V L) ℕ := p.game t.u H t.τ t.υ t.π
/-- What the game shows of a state. -/
def seen (σ : State ℕ (V L)) : Seen L := cover p (p.hide σ)
/-- The state after a process takes m from q, if the process runs and the caps hold. -/
def hearing (c : Ctx Fq (V L) ℕ) (pid q : ℕ) (m : Msg ℕ (V L)) (σ : State ℕ (V L)) : Option (State ℕ (V L)) :=
  ((σ.running pid).map fun x => σ.add pid x { facts := c.take .none (c.auth σ) x q m }).filter p.Capped
/-- The fact is no used step of a session that descends from another key generation than g. -/
def descends (g : Sd L) : Fact ℕ (V L) → Bool | .used s .. => s.origin = g | _ => true
/-- The state with the used steps of the sessions below g alone. -/
def along (g : Sd L) (σ : State ℕ (V L)) : State ℕ (V L) :=
  { σ with procs := σ.procs.map fun x => { x with mem := x.mem.filter (descends g) } }
/-- An honest process holds an output with a key, and the sessions below the output's own key generation opened no key, or
another key. The key is read as a session s on the output reads it. -/
def Stray (u : Public) (σ : State ℕ (V L)) (keys : State ℕ (V L) → List (Key × List Bytes)) : Prop :=
  ∃ s : Sd L, (∃ o ∈ s.out, σ.Had (.holds o)) ∧ s.key.isSome ∧
    let K := (keys (along s.origin σ)).map (·.1); K = [] ∨ ∃ k ∈ K, k ≠ p.keyAt u s
/-- The output o has the target of its session as its committee. Some set of T or more members of that session holds more
than f honest ones. Each honest one echoed the same FIX there, approved the target and holds the output on which the
session ran. Corrupt members count with no echo, so two echoes can meet T = 3. -/
def Moved (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L)) (o : Async.Out ℕ (V L)) : Prop := let s := o.sid
  o.body.committee = s.hd.target ∧ ∃ acks js, memberSet s js = true ∧ s.t ≤ js.length ∧ s.f < (js.filter (c.honest s)).length ∧
    ∀ j ∈ js, c.honest s j = true → ∃ x ∈ σ.procs, s.party j = some x.party ∧ .echoed (.fix s acks) ∈ x.mem ∧
      .ok (.committee s.hd.target) ∈ x.mem ∧ ∀ o' ∈ s.out, .holds o' ∈ x.mem
/-- An honest process holds an output with a stray key, or one that was not moved in this way. -/
def Astray (u : Public) (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L)) (keys : State ℕ (V L) → List (Key × List Bytes)) : Prop :=
  Stray p u σ keys ∨ ∃ o, σ.Had (.holds o) ∧ ¬ Moved c σ o
variable [Fintype L] (Ex : Game.Rho → Arith.Mat)
/-- **The game with ideal digests.** -/
abbrev digests : Arena L where
  Q := Call₂ (V L) ⊕ Omega
  A := Act ℕ (V L)
  View := Seen L
  Tb := Tables L
  Inp := Game.Inputs L
  R := Reply
  cor := p.cor
  name a := .inl (.old (.act a))
  shown _ r := r
  refusal | .inl (.old (.act _)) => some none | _ => none
  base := id
  lift := id
  sent v := v.1.net
  view y := (seen p ⟨[], [y], []⟩).1.net.headD y
  answer t
    | .inl x, σ => reply p H t.τ t.υ t.ς ((t.ctx p H).step .none) x σ
    | .inr ω, σ => (t.u.2.1 ω, σ)
  hear t pid q m σ := let σ' := hearing p (t.ctx p H) pid q m σ; (σ'.map (seen p), σ'.getD σ)
  input t := (t.u.1, t.u.2.2)
  tables S := do
    let u : Public := (← unif Com, ← unif (Omega → Game.Rho), Ex)
    let τ := plain (inField sidOf (table S.1.1 (← unif (S.1.1 → V L))))
    let υ := inField (·.s) (table S.1.2.1 (← unif (S.1.2.1 → V L)))
    let ς := bytes S.1.2.2 (← unif (S.1.2.2 → Fin (2 ^ 256))); let π := table S.2 (← unif (S.2 → V L))
    pure ⟨u, τ, υ, ς, π⟩
/-- The two forgeries: a valid signature on a message that is not backed, or one that no accepted attempt gave. -/
def forgery : Bool → Last (digests p H Ex)
  | false => fun t σ f => ∃ y ∈ p.keysIn t.u (t.ctx p H) σ, Arith.verify (fun x => pure (H x)) y.1.rho y.1.A y.1.t f = pure true ∧
      Circuit.hints f.h ≤ 55 ∧ ¬ Backed p t.u (t.ctx p H) σ y.1 f.msg
  | true => fun t σ f => Strong.Forged p t.u H (t.ctx p H) σ f
/-- **The win**: the ordinary forgery, the forgery of the form, or a held output that has gone astray. -/
def broken (strong : Bool) : Last (digests p H Ex) := fun t σ f =>
  forgery p H Ex false t σ f ∨ forgery p H Ex strong t σ f ∨ Astray p t.u (t.ctx p H) σ (p.keysIn t.u (t.ctx p H))
/-- The terms of the solvers in the claim on ideal frames, in the ordinary and in the strong form. -/
def solvers (S : Game.Inputs L) (𝒜 : Claim.Adversary L) (passes : ℕ) (strong : Bool) : ℝ := let ℬ := wrap p (seeded 𝒜)
  if strong then Strong.terms p H Ex (p.sim H S ℬ) passes
      + ∑ j ∈ Finset.range p.NC, hides H (toHide Ex (Strong.marker p H S ℬ) Strong.marked j)
    else Ordinary.terms p H Ex (p.sim H S ℬ) passes + ∑ j ∈ Finset.range p.NC, hides H (toHide Ex (p.sim H S ℬ) forged j)
/-- The bound of that claim. -/
def bound (S : Game.Inputs L) (𝒜 : Claim.Adversary L) (e n a passes : ℕ) (strong : Bool) : ℝ :=
  solvers p H Ex S 𝒜 passes strong + (luck e n a + 1 / 2 ^ 137)
variable {p H Ex}
/-- The adversary meets the premises of the bound and of the claim on its solvers' reads, and its actions are lawful. -/
def Lawful (κ : Code (digests p H Ex)) (𝒜 : Claim.Adversary L) (e n a ℓ : ℕ) : Prop :=
  Premises p 𝒜 e n a ∧ Solvers.Brief a ℓ 𝒜 ∧ ∀ v, (𝒜 v).Calls (strange κ) 0
/-- The premises on the setup and the code. -/
def Ready (κ : Code (digests p H Ex)) (e ℓ passes : ℕ) : Prop :=
  p.Ok ∧ Blind p ∧ p.eps ≤ 2 ^ e * q ^ 4 ∧ 6 ≤ passes ∧ ∀ b, κ.admits b → Quantum.Lazy.short ℓ b
variable (L)
/-- The arena is the game: it gives both forgeries their chances. -/
def Tied : Prop := ∀ (p : Game.Setup L) H Ex S 𝒜,
  chance _ (forgery p H Ex false) S 𝒜 = Coin.Pr (fails p H Ex S (seeded 𝒜) (Backed p)) ∧
  chance _ (forgery p H Ex true) S 𝒜 = Coin.Pr (Strong.real p H Ex S (seeded 𝒜))
/-- **Unforgeability over ideal frames**, in both forms. The wider win costs no further term. -/
def OverFrames : Prop := ∀ (p : Game.Setup L) H Ex (κ : Code (digests p H Ex)) strong (B : OnFrames κ) 𝒜 η (e n a passes : ℕ),
  (∀ v, Law.Calls sames (B v) 0) → Plays η 𝒜 (translate B) → Premises p 𝒜 e n a → 6 ≤ passes →
  ∀ᶠ S in Filter.atTop, (world _ (broken p H Ex strong) S).Pr ((net κ).ideal B) ≤
    bound p H Ex S 𝒜 e n a passes strong + chance _ (Misfit κ) S 𝒜 + η
/-- **Unforgeability on records**, in runs with no clash. The adversary A makes n queries and a moves, and hands over m
records. For each η some lawful adversary of the game plays the translation of the simulator around A with these counts,
and the bound holds at it, with m guesses of a tag. -/
def OnRecords : Prop := ∀ (p : Game.Setup L) H Ex (κ : Code (digests p H Ex)) strong (C T : Type) [Fintype T] [Nonempty T]
  (A : _ → Prog ((net κ).Real C T) Real.Reply Forgery) (e ℓ n a m passes : ℕ) η, 0 < η → Ready κ e ℓ passes →
  (∀ v, Law.Calls asks' (A v) n) → (∀ v, Law.Calls moves' (A v) a) → (∀ v, Law.Calls opens (A v) m) →
  ∃ 𝒜, Plays η 𝒜 (translate ((simulator 0).run A)) ∧ Lawful κ 𝒜 e n a ℓ ∧ ∀ᶠ S in Filter.atTop,
    (world _ (broken p H Ex strong) S).Pr ((real 0).run A ()) ≤
      bound p H Ex S 𝒜 e n a passes strong + chance _ (Misfit κ) S 𝒜 + η + m / Fintype.card T
/-- **Unforgeability on lasting links**, in runs with no clash: one signed key and one signed encapsulation for each pair,
and records under the secret. The adversary is classical. Statement/Quantum lifts this limit. -/
def OnLinks : Prop := ∀ (p : Game.Setup L) H Ex (κ : Code (digests p H Ex)) strong (K C T : Type) [Fintype T] [Nonempty T] [Fintype K] [Nonempty K]
  (Λ : Link (net κ) K C T) (A : Λ.Foe) (e ℓ h n a m passes : ℕ) η, 0 < η → Ready κ e ℓ passes →
  A.Meets Link.keyed (Law.Plain Link.queried · 1) 0 0 h →
  (∀ v, Law.Calls asks'' (A.shadow v) n) → (∀ v, Law.Calls moves'' (A.shadow v) a) → (∀ v, Law.Calls opens'' (A.shadow v) m) →
  let D := Λ.hidden {j | p.cor j}
  ∃ 𝒜, Plays η 𝒜 (translate ((simulator 0).run ((Λ.relayFor D).run A.shadow))) ∧ Lawful κ 𝒜 e n a ℓ ∧ ∀ᶠ S in Filter.atTop,
    Linked (world _ (broken p H Ex strong) S) D A 0 0 h m
      (bound p H Ex S 𝒜 e n a passes strong + chance _ (Misfit κ) S 𝒜 + η)
def Claim : Prop := (∀ (p : Game.Setup L) H Ex, Framed (digests p H Ex)) ∧ Tied L ∧ OverFrames L ∧ OnRecords L ∧ OnLinks L
end Gyre.Async.Links
