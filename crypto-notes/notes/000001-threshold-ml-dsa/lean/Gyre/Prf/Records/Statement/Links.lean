import Gyre.Prf.Words.Statement
import Gyre.Band.Records.Quantum.Statement
/-! # The typed party with many records against quantum queries, with keyed families in place of the solvers' private oracles

The solvers of `Gyre.Records.Quantum` and `Gyre.Band.Records.Quantum` hold private random oracles. Here two keyed families compute them: `F` for
the forgers of the online game, and `F'` for the parties over the service, whose oracle the solvers for signatures and the KEM must play. No solver
holds an oracle. The exchange is made before the sums over attempts, parties and links. It costs `NG` advantages against `F`, under the root, and two
against `F'`.

The families are free in this claim, so its terms say something only at a named family with a short key (`Quantum/Lift/Statement/Prf`), and `Free`
holds also for a family whose key is a whole table. `Gyre.Prf.Records.Statement` names the families and lists the premises and limits. -/
noncomputable section
namespace Gyre.Prf.Records
open Common Classical Finset Quantum Gyre.Records Gyre.Records.Typed.Lifted
open Gyre.Engine (Setup AtMost stockLayer mlweLayer lowLoss)
open Gyre.Keyed (Nil closed Digest)
open Gyre.Keyed.Typed.Lifted (played)
open Gyre.Party.Bridge (suiteOf)
open Gyre.Prf.Links (Free)
open Gyre.Prf.Words (opening)
open Gyre.Band.Records.Lifted (bandLayer)
open scoped BigOperators

/-- The real or the ideal service, as the code of a game. -/
def serviceCode (p : Setup) (π : Primitives) (ideal : Prop) :
    Code (Public p.N π) (Service.Reply (n := p.N) (π := π)) Prop Unit Nil Prop :=
  ⟨Seeds p.N π × Book p.N π, fun _ => (fun z => (z.public, z, .empty)) <$> seeds π,
    fun x s => (fun r => (r.1, s.1, r.2)) <$> service p.C ideal ideal s.1 x s.2, fun a _ => pure a⟩
def Serves : Prop := ∀ p π ideal B, Env.closed.Pr ((serviceCode p π ideal).run B ()) = chance p.C ideal B
/-- A quantum adversary of the typed game. -/
abbrev Rival (p : Setup) (π : Primitives) :=
  Quantum.Attacker (Public p.N π) (Typed.In p π ⊕ Typed.Move p π) (RT p π) (Digest × Bytes × Sig)
/-- The classical calls of a distinguisher around the parties, and around a forger of the online game, at `a` moves and `h` classical calls. -/
def outerCalls (p : Setup) (a h : ℕ) : ℕ := busy p * (a + 2) + h
def innerCalls (p : Setup) (a h : ℕ) : ℕ := spent p * (a + 2) + 5 * h

variable {p : Setup} {π : Primitives}
section
variable [Inhabited π.sig.Sig] {I Q α : Type} {R : Q → Type} (A : Quantum.Attacker I Q R α)
  (cl : Layer I R α (Public p.N π) (Service.Reply (n := p.N) (π := π)) Prop)
/-- The terms of the identity signatures and the KEM, for solvers around the parties `cl`. -/
def serviceTerms : ℝ := ∑ i ∈ p.Cᶜ, π.sig.euf Env.closed (played A cl (forgerLayer i) 0) +
  ∑ y : Tag π.seats × Slot π, π.kem.cca Env.closed (played A cl (distinguisherLayer y.1 y.2) 0) + 2 * π.seats * π.slots * π.failure
/-- These solvers hold no oracle, keep the adversary's queries and layers, and ask for at most `(p.T + 1) a` signatures or `p.T a` decapsulations. -/
def Outside (q d a : ℕ) : Prop :=
  (∀ i, Free A cl (forgerLayer i) q d ∧ ∀ k, AtMost Sum.isRight (played A cl (forgerLayer i) 0 k) ((p.T + 1) * a)) ∧
  ∀ i l, Free A cl (distinguisherLayer i l) q d ∧ ∀ x, AtMost Sum.isRight (played A cl (distinguisherLayer i l) 0 x) (p.T * a)
end

variable [Inhabited π.kem.EK] (enc : Typed.Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (H : Bytes → Out) (E : Rho → Mat) (w : Bool)
/-- The typed parties over the service, for short or wide masks. -/
def parties (NG N : ℕ) : Layer (Public p.N π) (RT p π) (Digest × Bytes × Sig) (Public p.N π) (Service.Reply (n := p.N) (π := π)) Prop :=
  ⟨Public p.N π × Typed.State p π × Prop, Typed.In p π, Typed.In.Out, Typed.In.law, fun k => pure (k, k, ⟨[], [], [], [], []⟩, False),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> Typed.Givers.marked enc mat (suiteOf w) H E s.1 x s.2, fun a s => closed (ruling H E NG N (a, s.2))⟩
variable (A : Rival p π) (F : Family (Wide.Out (p := p) (π := π))) (NG N L : ℕ) (full : Bool) (pre : Bytes) (R : LowBits.Solver) (r : ℕ)
/-- The advantage against ML-DSA-65 of the solver around the keyed forger of key generation number `g`. -/
def signTerm (g : ℕ) : ℝ := let W := World.plain H E; let first := opening H E full pre R r
  match w with
  | false => W.euf65 full L (played (β' := Bytes × Sig) A (Quantum.keyed (onlineLayer enc mat H E g N) F) (stockLayer H E L first) 0)
  | true => W.euf65 full L (played (β' := Bytes × Sig) A (Quantum.keyed (bandLayer enc mat H E g N) F) (Band.Engine.stockLayer H E L first) 0)
/-- The advantage against MLWE of the solver for attempt number `τ`. Wide masks have no such term. -/
def mlweTerm (g τ : ℕ) : ℝ := match w with
  | false => (World.plain H E).mlwe65 (Function.curry (played A (Quantum.keyed (onlineLayer enc mat H E g N) F) (mlweLayer H E L false τ) 0))
  | true => 0
/-- The term on ExpandA for one key generation. -/
def expandTerm : ℝ := match w with
  | false => N * 𝔼 rho, min 1 (7 / 4 * Regularity.fine (E rho))
  | true => 𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))
/-- The terms of the keys, with the loss of the step to `t₁` alone. -/
def keyTerms : ℝ := ∑ g ∈ range NG, (signTerm enc mat H E w A F N L full pre R r g + ∑ τ ∈ range N, mlweTerm enc mat H E w A F N L g τ) +
  NG * (expandTerm E w N + N / 2 ^ 299) + NG * (if full then 0 else lowLoss H E L pre r)
/-- These solvers hold no oracle, keep the adversary's queries and layers, and ask for at most `N` signatures, or `N + r` with `t₁` alone. -/
def Inside (q d : ℕ) : Prop := let first := opening H E full pre R r; let asks := N + if full then 0 else r
  ∀ g, match w with
  | false => let on := Quantum.keyed (onlineLayer (p := p) (π := π) enc mat H E g N) F
    Free (β := Bytes × Sig) A on (stockLayer H E L first) q d ∧ (∀ τ, Free A on (mlweLayer H E L false τ) q d) ∧
      ∀ k, AtMost Sum.isRight (played (β' := Bytes × Sig) A on (stockLayer H E L first) 0 k) asks
  | true => let on := Quantum.keyed (bandLayer (p := p) (π := π) enc mat H E g N) F
    Free (β := Bytes × Sig) A on (Band.Engine.stockLayer H E L first) q d ∧
      ∀ k, AtMost Sum.isRight (played (β' := Bytes × Sig) A on (Band.Engine.stockLayer H E L first) 0 k) asks
/-- The signed advantage against `F` (random less keyed) of the distinguisher around forger number `g`, cut after `n` classical calls. -/
def gain (n g : ℕ) : ℝ := match w with
  | false => told Env.closed A (onlineLayer enc mat H E g N) F (onlineCode H E) n
  | true => told Env.closed A (bandLayer enc mat H E g N) F (bandCode H E) n
/-- Each such distinguisher has `q` queries of 5 calls in `d` layers, and `n` classical calls. -/
def Gaining (q d n : ℕ) : Prop := match w with
  | false => Tellers A (onlineLayer enc mat H E · N) (onlineCode H E) 5 q d n
  | true => Tellers A (bandLayer enc mat H E · N) (bandCode H E) 5 q d n

/-- Against `q` queries in `d` layers, `h` classical calls of the oracle and `a` moves, for either form of masks, with `t` shown or `t₁` alone. -/
def OnFamilies : Prop := ∀ (w full : Bool) (p : Setup) (π : Primitives) [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc mat H E (A : Rival p π)
  (F : Family (Wide.Out (p := p) (π := π))) (F' : Family (Typed.In.Out (p := p) (π := π))) (NG N L a q d h r : ℕ) pre R,
  Typed.Lifted.Fair p π enc → 6 ≤ L → A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  let m := outerCalls p a h; let n := innerCalls p a h; let cl := parties (p := p) (π := π) enc mat H E w NG N
  let term ideal := told Env.closed A cl F' (serviceCode p π ideal) m
  chance p.C False (Typed.Givers.client enc mat (suiteOf w) H E NG N A.shadow) ≤ serviceTerms A (Quantum.keyed cl F') + (term False - term True) +
    rooted p π a (collisions p q d h a) (2 * √(d * q / 2 ^ 256)) (h / 2 ^ 256) (Typed.Lifted.chains p π q d h a)
      (keyTerms enc mat H E w A F NG N L full pre R r + ∑ g ∈ range NG, gain enc mat H E w A F N n g) ∧
  (∀ ideal, (teller A cl (serviceCode p π ideal) m).Caps (ownCalls _ _) 1 q d m) ∧ Gaining enc mat H E w A N q d n ∧
  Outside A (Quantum.keyed cl F') q d a ∧ Inside enc mat H E w A F N L full pre R r q d
end Gyre.Prf.Records
