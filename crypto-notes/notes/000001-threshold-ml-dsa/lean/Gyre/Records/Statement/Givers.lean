import Gyre.Records.Statement.Keeps
import Gyre.Reshare.Givers
/-! # Real links with resharing: honest givers agree

The adversary against the parties on real links gets two more ways to win. It wins if honest members of the committee of a fit name have sent shares
that lie on no polynomials of the committee's degree. It also wins if a newcomer that passes its checks reads such vectors in the name of honest
members, which sets a *mark*. `Hides` and `Unforgeable` of `Gyre.Records.Statement.Simulator` hold for this wider game, with terms of the same form and with
that file's scope, model and premise on the callers. `Agree` bounds the two events alone, with no term for ML-DSA-65, its MLWE instance or ExpandA.
`AllBut` is a count on one set of vectors that passes the test of the mark: a newcomer has to leave out those of corrupt members alone, `f` at most.

The mark tests that the vectors under honest names agree with each other. It does not test that they are the vectors that were sent. Any `f + 1` vectors
agree, so a hand-over with `2 f + 1` gifts, of which `f` are corrupt, never sets it. `TrueShare` speaks of what a newcomer stores: the value at 0 of
polynomials through the slices that more than `f` honest holders have sent it. `OfKey` joins this to `KeepsKey` as a fact on states, and `Joined` gives the
chance. The conclusion of `OfKey` holds for any value that a lone newcomer stores, and it leaves out the shares under the moved name if the new committee is
unfit. Only `KeepsKey`, for those that store, puts the slices for different newcomers on one polynomial. No claim says that a newcomer stores a share.
The newcomer takes its share by `Gyre.Reshare.pick`, and no claim here speaks of the code's decoder or of the parties with typed inputs.
`Gyre.Records.Statement.TypedGivers` carries the mark to typed inputs, and `Gyre.Party.Many` uses it for the decoder.
In `Gyre.Records.Witness.GiversRuns`, runs on the real service with forged signatures on gifts, for which `linkTerms` pays, set the mark or leave a share
unbacked. For givers that disagree, `Gyre.Records.Witness.Givers` has written states and no run.

The solvers in `linkTerms` run the client of each claim, so they are not those of the ordinary claims. Linear algebra on the states of the honest parties
decides the events, as these solvers must. To set the mark, a move `receive` runs the newcomer's checks and reads once more, so it verifies and
decapsulates twice as often as the parties do (up to `2 p.N` decapsulations). Two facts are read from the code and are no claims. The second read equals
the one that the newcomer uses, since checks and decapsulation are functions and the oracle keeps its table. The vector that an event rebuilds from the
last state is the one that was sent, since a process keeps its points and its share. The forgers of ML-DSA-65 are those of the ordinary claims, and
`Gyre.Records.Asks` counts their requests. The claims here have no form for quantum queries, for strong forgery, for `t₁` alone or for FIPS 204 on bytes.
`Gyre.Records.Quantum` bounds the mark on typed inputs against quantum queries. -/
noncomputable section
namespace Gyre.Records
open Common Classical
open Finset hiding image
open Gyre.Engine (Setup Party Suite Poly Members gyre)
open Gyre.Reshare (Committee Bounded Short slice luck toOnline)
open Gyre.Keyed (closed)
open scoped BigOperators
variable {p : Setup} {π : Primitives} (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

/-- In some resharing of a fit name, the slices for one party in the vectors that honest members have sent at one transcript lie on no
polynomials of the old committee's degree. A process that has sent at `V` keeps its points and its share, which fix the vector. -/
def State.Disagree (s : State p π) : Prop :=
  ∃ (old : Label p π) (R : Record p π) (r : ℕ) (M : Members p) (V : Script p π) (j : Party p),
    old.bare.Fit ∧ ¬ ∃ P : Fin (5 * 256) → Poly p, ∀ k, old.record.com.cut (P k) = P k ∧
      ∀ x ∈ s.procs, x.job = .reshare old R r → x.members.map (·.1) = some M → .shares V [] ∈ x.said →
        old.record.com.at (P k) x.party = (slice (place Γ H E s { x with script := some V }).1.sent j).getD k 0
/-- Party `j` stores a share `v` from a resharing, and honest givers do not back it. They back it if the old name is fit, more than `f` honest holders of it
have sent at that transcript, and `v` is the value at 0 of polynomials of the old committee's degree through the slices of all of them for `j`. -/
def State.Unbacked (s : State p π) : Prop := ∃ j old R r M V v, (j, .moved old R r M V, v) ∈ s.disk ∧
  let c := old.record.com
  let gave (x : Proc p π) := x ∈ s.procs ∧ x.job = .reshare old R r ∧ x.members.map (·.1) = some M ∧ .shares V [] ∈ x.said
  ¬ (old.bare.Fit ∧ c.Ok ∧ c.f < #{i ∈ c.members \ p.C | (s.stored i old).isSome ∧ ∃ x, gave x ∧ x.party = i} ∧
    ∃ P : Fin (5 * 256) → Poly p, ∀ k, c.cut (P k) = P k ∧ P k 0 = v k ∧
      ∀ x, gave x → c.at (P k) x.party = (slice (place Γ H E s { x with script := some V }).1.sent j).getD k 0)
namespace Givers
/-- The vectors that stand under the names of honest parties lie on polynomials of the committee's degree. -/
def OnDegree (c : Committee p) (got : Party p → Option (List Fq)) : Prop :=
  ∃ P : Fin (5 * 256) → Poly p, ∀ k, c.cut (P k) = P k ∧ ∀ i ∉ p.C, ∀ v ∈ got i, c.at (P k) i = v.getD k 0
/-- Whether the move makes a newcomer read vectors of honest givers that disagree. This runs the newcomer's checks and reads once more. -/
def misread (s : State p π) : In p π ⊕ Move p π → Code p π Prop
  | .inr (.receive j sid V links gifts) => (fun o => ∃ got ∈ o, ¬ OnDegree sid.1.com got) <$> arrive enc s.seeds j sid V links gifts
  | _ => pure False
/-- The parties, with a mark that stays once a newcomer has misread. -/
def marked (x : In p π ⊕ Move p π) (s : State p π × Prop) : Code p π (Two In.Out (fun _ => Sent p π) x × State p π × Prop) := do
  let b ← misread enc s.1 x
  (fun y => (y.1, y.2, s.2 ∨ b)) <$> answer enc Γ H E x s.1
/-- The adversary wins by the rule of `Gyre.Records.client`, or when honest givers disagree, or when the mark is set. -/
def client (NG N : ℕ) (𝒜 : Adversary p π) : Client p.N π := fun keys => do
  let ((name, m, σ), s, mark) ← aside In.law ((𝒜 keys).serve (marked enc Γ H E) (⟨[], [], [], []⟩, False))
  pure (((← closed (accepts (fun x => (pure (H x) : Prog Empty Keyed.Nil Out)) 55 (.of (name.bare.key.1, E name.bare.key.1) name.bare.key.2) m σ)) ∧
    (∃ i, (s.stored i name).isSome) ∧ name.bare.Fit ∧ s.Protects name.root ∧ ¬ s.Excused name.root m ∧ s.born.length ≤ NG ∧
    (s.first.map (·.2.2)).sum ≤ N) ∨ s.Disagree Γ H E ∨ mark)
/-- The parties with the mark and the adversary as one client of the service, which tests the last state and the mark. -/
def observed (φ : State p π × Prop → Prop) (𝒜 : Adversary p π) : Client p.N π := fun keys =>
  (fun r => φ r.2) <$> aside In.law ((𝒜 keys).serve (marked enc Γ H E) (⟨[], [], [], []⟩, False))

/-- If the honest vectors agree and all vectors come from members of a fit committee, then all but `f` of them lie on polynomials of its degree. -/
def AllBut : Prop := ∀ (p : Setup) (c : Committee p) (got : Party p → Option (List Fq)), c.Fit → (∀ i, (got i).isSome → i ∈ c.members) →
  OnDegree c got → ∃ G ⊆ ({i | (got i).isSome} : Finset (Party p)), #{i | (got i).isSome} ≤ #G + c.f ∧
    ∃ P : Fin (5 * 256) → Poly p, ∀ k, c.cut (P k) = P k ∧ ∀ i ∈ G, c.at (P k) i = ((got i).getD []).getD k 0
/-- Each adversary wins the wider game at least as often as the ordinary one, on the real service and on the ideal one. -/
def Wider (Γ : Suite) : Prop := ∀ (p : Setup) (π : Primitives) (enc : Text p π → Bytes) H E (𝒜 : Adversary p π) (NG N : ℕ) (ideal : Prop),
  chance p.C ideal (Records.client enc Γ H E NG N 𝒜) ≤ chance p.C ideal (client enc Γ H E NG N 𝒜)
/-- On the ideal service, an adversary against the real parties in the wider game gives one in the wider ideal game. -/
def Hides (Γ : Suite) : Prop := ∀ (p : Setup) (π : Primitives) (enc : Text p π → Bytes) H E (𝒜 : Adversary p π) (NG N Q a : ℕ),
  Fair p π enc 𝒜 Q a →
  chance p.C True (client enc Γ H E NG N 𝒜) ≤
    (World.plain H E).Pr (Reshare.Givers.game Γ H E NG N (simulator enc Γ H E 𝒜)) + guesses p π Q a ∧
  Bounded (simulator enc Γ H E 𝒜) (Q + p.N * a) a
/-- The bound of `Gyre.Records.Unforgeable` holds for the wider game, with `linkTerms` taken at the wider client. -/
def Unforgeable : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] (enc : Text p π → Bytes) H E (𝒜 : Adversary p π)
  (NG N Q a L : ℕ), Fair p π enc 𝒜 Q a → 6 ≤ L →
  let W := World.plain H E; let B := client enc gyre H E NG N 𝒜; let S := simulator enc gyre H E 𝒜
  chance p.C False B ≤ ∑ g ∈ range NG, (W.euf65 true L (Online.toStock W L (toOnline H E g N S)) +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (toOnline H E g N S) τ)) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299) + linkTerms B + oracleTerms p π Q a
/-- Honest givers agree and the mark stays off, up to the terms of the primitives and of the oracle. -/
def Agree (Γ : Suite) : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] (enc : Text p π → Bytes) H E (𝒜 : Adversary p π)
  (Q a : ℕ), Fair p π enc 𝒜 Q a →
  let B := observed enc Γ H E (fun s => s.1.Disagree Γ H E ∨ s.2) 𝒜
  chance p.C False B ≤ linkTerms B + oracleTerms p π Q a
/-- Honest givers back each share that a newcomer stores, up to terms of the same form. The parties run without the mark. -/
def TrueShare (Γ : Suite) : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] (enc : Text p π → Bytes) H E (𝒜 : Adversary p π)
  (Q a : ℕ), Fair p π enc 𝒜 Q a →
  let B := watched enc Γ H E (State.Unbacked Γ H E) 𝒜
  chance p.C False B ≤ linkTerms B + oracleTerms p π Q a
/-- Outside the events of `TrueShare` and `KeepsKey`, one newcomer that stores a moved name `a` is enough. More than `f` parties then store the old name,
and the shares under all fit names with the root of `a` have one short `s₁` of the public key as their secret. -/
def OfKey : Prop := ∀ (p : Setup) (π : Primitives) Γ H E (s : State p π), ¬ s.Unbacked Γ H E → ¬ s.Loses E →
  ∀ i old R r M V u, let a := Label.moved old R r M V; (i, a, u) ∈ s.disk → old.record.com.f < #{j | (s.stored j old).isSome} ∧
    ∃ key : Pair, Short key ∧ a.bare.key.2 = image (E a.bare.key.1) key ∧ ∀ b : Label p π, b.bare.Fit → b.root = a.root →
      ∃ P : Fin (5 * 256) → Poly p, ∀ k, b.record.com.cut (P k) = P k ∧ P k 0 = modq key.1 k ∧
        ∀ j v, (j, b, v) ∈ s.disk → v k = b.record.com.at (P k) j
/-- The chance of either event that `OfKey` excludes is at most the sum of the bounds of `TrueShare` and `KeepsKey`. -/
def Joined (Γ : Suite) : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] (enc : Text p π → Bytes) H E (𝒜 : Adversary p π)
  (Q a : ℕ), Fair p π enc 𝒜 Q a →
  let B φ := watched enc Γ H E φ 𝒜
  chance p.C False (B fun s => s.Unbacked Γ H E ∨ s.Loses E) ≤
    linkTerms (B (State.Unbacked Γ H E)) + linkTerms (B (State.Loses E)) + 2 * oracleTerms p π Q a
end Givers
end Gyre.Records
