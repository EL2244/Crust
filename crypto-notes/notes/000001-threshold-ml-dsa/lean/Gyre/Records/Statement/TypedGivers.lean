import Gyre.Records.Statement.Requests
import Gyre.Records.Statement.Givers
/-! # Typed inputs with resharing: a newcomer reads vectors of honest givers that agree

The adversary against the parties with typed inputs gets one more way to win. It wins if a newcomer that passes its checks reads, in the name of honest
members of an old committee within its bound, vectors that lie on no polynomials of that committee's degree. This sets a *mark*. The bounds of
`Gyre.Records.Statement.Reader` hold for this wider game with terms of the same form, and with that file's scope, model and premise on the callers. The solvers
in `linkTerms` run the wider game, with the same calls (`Requests`), and linear algebra on what the newcomer reads decides the mark. `Agree` bounds the mark
alone, with no term for ML-DSA-65, its MLWE instance or ExpandA. Beside `linkTerms` its terms are `Gyre.Band.Records.Typed.oracle`, at most `2 ^ -84` at
`2 ^ 128` calls under the caps of `Figures` there. `Gyre.Records.Quantum` and, for wide masks, `Gyre.Band.Records.Quantum` have the bounds for
quantum queries.

Where the mark is not set, all vectors but those of corrupt members lie on polynomials (`Gyre.Records.Givers.AllBut`). `Gyre.Party.Many` uses this to run the
decoder of the code in place of `pick`. The mark compares the vectors of one move. Any `f + 1` vectors agree, so it needs `f + 2` gifts under honest names. It
tests what a newcomer reads and not what was sent, which the wider game on ideal digests also tests, and it ties no two newcomers. So no claim on typed inputs
says that the share a newcomer takes fits the key. `Gyre.Records.Witness.TypedMark` has controls. -/
noncomputable section
namespace Gyre.Records.Typed.Givers
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Suite gyre)
open Gyre.Reshare (pick luck toOnline)
open Gyre.Keyed (closed Digest Long)
open Gyre.Records.Givers (OnDegree)
open scoped BigOperators
variable {p : Setup} {π : Primitives} [Inhabited π.kem.EK] (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite)
  (H : Bytes → Out) (E : Rho → Mat)

/-- The parties, with a mark that stays once a newcomer has read vectors of honest givers that disagree. The move `receive` is written out again
with the mark, and `Same` says that nothing else differs. -/
def marked (pub : Public p.N π) : (x : In p π ⊕ Move p π) → State p π × Prop → Code p π (Two In.Out (fun _ => Sent p π) x × State p π × Prop)
  | .inr (.receive j who key c links sid V gifts n), (s, mark) => do
    let who := who.seated pub; let c := c.seated pub
    let some a ← welcome enc s.seeds (s.disk.map (·.1)) j who key c links sid V gifts n | pure ({}, s, mark)
    let got ← each p.N fun i => (a.gifts i).elim (pure none) fun g => do
      let y : Long ← ask (.give (← use (.decaps a.slot g.2.1)) g.2.1 sid V (num who.com i) (num c.com j))
      pure (some (List.ofFn fun k => g.2.2 k - nth y k))
    let mark := mark ∨ ¬ OnDegree who.com got
    let some v := pick who.com {i | (got i).isSome} fun i => (got i).getD [] | pure ({}, s, mark)
    (·, { s with disk := s.disk ++ [(a.held, v)] }, mark) <$> receipt enc a.held
  | x, (s, mark) => (fun y => (y.1, y.2, mark)) <$> answer enc mat Γ H E pub x s
/-- The adversary wins by the rule of `Gyre.Records.Typed.client`, or when the mark is set. -/
def client (NG N : ℕ) (𝒜 : Adversary p π) : Client p.N π := fun keys => do
  let ((name, m, σ), s, mark) ← aside In.law ((𝒜 keys).serve (marked enc mat Γ H E keys) (⟨[], [], [], [], []⟩, False))
  let some (k, _) := s.disk.find? (·.1.name = name) | pure mark
  pure (((← closed (accepts (fun x => (pure (H x) : Prog Empty Keyed.Nil Out)) 55 (.of (k.rho, E k.rho) k.t) m σ)) ∧ k.fit ∧
    (∀ x ∈ s.first, x.root = k.root → ¬ x.breaks) ∧ ¬ s.Excused k.root m ∧ s.born.length ≤ NG ∧ (s.first.map (·.count)).sum ≤ N) ∨ mark)
/-- The client that returns the mark alone. -/
def flagged (𝒜 : Adversary p π) : Client p.N π := fun keys =>
  (·.2.2) <$> aside In.law ((𝒜 keys).serve (marked enc mat Γ H E keys) (⟨[], [], [], [], []⟩, False))

/-- Without the mark, these are the parties of `Gyre.Records.Statement.Typed`, call for call. -/
def Same : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] enc mat Γ H E (pub : Public p.N π) x (s : State p π × Prop),
  (fun y => (y.1, y.2.1)) <$> marked enc mat Γ H E pub x s = answer enc mat Γ H E pub x s.1
/-- On either service, each adversary wins this game at least as often as the ordinary one. -/
def Wider (Γ : Suite) : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] enc mat H E (𝒜 : Adversary p π) (NG N : ℕ) (ideal : Prop),
  chance p.C ideal (Typed.client enc mat Γ H E NG N 𝒜) ≤ chance p.C ideal (client enc mat Γ H E NG N 𝒜)
/-- On the ideal service, an adversary in the wider game gives one in the wider game with ideal digests. The extractor is that of
`Gyre.Records.Typed.Reads`, which counts its calls. -/
def Reads (Γ : Suite) : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.kem.EK] enc
  (enc₀ : Text p π.bare → Bytes) mat H E (𝒜 : Adversary p π) (NG N Q a : ℕ), Blind p → Countable π.sig.PK → Function.Injective enc → Function.Injective enc₀ →
  Counted enc mat Γ H E 𝒜 Q a → Q ≤ 2 ^ 250 →
  chance p.C True (client enc mat Γ H E NG N 𝒜) ≤
    chance p.C True (Records.Givers.client enc₀ Γ H E NG N (extractor enc mat Γ H E 𝒜)) + clashes p Q
/-- The bound of `Gyre.Records.Typed.Unforgeable` holds for the wider game. -/
def Unforgeable : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc
  (enc₀ : Text p π.bare → Bytes) mat H E (𝒜 : Adversary p π) (NG N Q a L : ℕ), Fair p π enc enc₀ mat gyre H E 𝒜 Q a → 6 ≤ L →
  let W := World.plain H E; let B := client enc mat gyre H E NG N 𝒜; let S := simulator enc₀ gyre H E (extractor enc mat gyre H E 𝒜)
  let Q' := (p.T + 1) * (Q + 3 * a); let a' := p.N + 5 * a
  chance p.C False B ≤ ∑ g ∈ range NG, (W.euf65 true L (Online.toStock W L (toOnline H E g N S)) +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (toOnline H E g N S) τ)) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299) + (Q' + (p.N + p.T) * a') * luck p +
    linkTerms B + guesses p π.bare Q' a' + clashes p Q
/-- The mark stays off, up to the terms of the primitives and of the oracle. The solvers run the wider game with both caps at 0. -/
def Agree (Γ : Suite) : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc
  (enc₀ : Text p π.bare → Bytes) mat H E (𝒜 : Adversary p π) (Q a : ℕ), Fair p π enc enc₀ mat Γ H E 𝒜 Q a →
  let Q' := (p.T + 1) * (Q + 3 * a); let a' := p.N + 5 * a
  chance p.C False (flagged enc mat Γ H E 𝒜) ≤
    (Q' + (p.N + p.T) * a') * luck p + linkTerms (client enc mat Γ H E 0 0 𝒜) + guesses p π.bare Q' a' + clashes p Q
/-- The counts of `Gyre.Records.Typed.Requests` hold for the wider game. -/
def Requests (Γ : Suite) : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc mat H E (𝒜 : Adversary p π)
  (NG N a : ℕ), (∀ k, (𝒜 k).Calls Sum.isRight a) → let B := client enc mat Γ H E NG N 𝒜
  (∀ i vk, (forger p.C B i vk).Calls Sum.isRight ((p.N + 1) * a)) ∧ ∀ t l x, (distinguisher p.C B t l x).Calls Sum.isRight (p.N * a)
end Gyre.Records.Typed.Givers
