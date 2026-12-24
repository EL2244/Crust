import Adaptive.Statement.Views

/-!
# Sessions that show sums alone

A secret `s` is shared by a uniform polynomial of degree `d` (a trusted dealer), and at most `m ≤ d` parties are corrupted. In each session
every signer draws a nonce. Masks hide single messages, so the adversary sees the sum of the honest signers'
commitments, the sum of their responses, and the share and nonces of each party that it corrupts. The simulator below
answers all of this with no guess of the corrupt set. It reads the secret only in values of one form: a challenge times
the secret plus the sum of a *core* of nonces that is never handed out.

This system answers each challenge that it is asked, so two challenges in one session show the secret in both systems.
`Masked` names one challenge for each session and shows that one such value serves. Each response is released (no
rejection), and the challenge is any linear map that the environment names (no hash function).
-/

namespace Adaptive.Session

open Finset

/-- The points of the parties, the signers of each session, the size of its core, and the maps from the coins of a nonce
to its commitment and to its part of the response. -/
structure Setting (N : ℕ) (L F V W X : Type) where
  point : Fin N → F
  signers : L → Finset (Fin N)
  core : L → ℕ
  commit : X → W
  respond : X → V

variable {N m d : ℕ} {L F V W X : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]

/-- Ask for the sum of commitments, ask for the sum of responses to a challenge, or corrupt a party. -/
inductive Act (N : ℕ) (L F V : Type) [Field F] [AddCommGroup V] [Module F V]
  | commit (ℓ : L)
  | respond (ℓ : L) (c : V →ₗ[F] V)
  | corrupt (i : Fin N)

/-- A sum of commitments, a sum of responses, or the share and nonces of a party. -/
inductive Out (L V W X : Type)
  | commitment (w : W)
  | response (z : V)
  | state (share : Option V) (nonces : L → Option X)

/-- The parties in the order of their first corruption, oldest first. -/
def order : List (Act N L F V) → List (Fin N)
  | [] => []
  | .corrupt i :: as => if i ∈ order as then order as else order as ++ [i]
  | _ :: as => order as

variable (P : Setting N L F V W X)

/-- The Lagrange coefficient at zero of party `i` among the signers. -/
noncomputable def weight (ℓ : L) (i : Fin N) : F := (Lagrange.basis (P.signers ℓ) P.point i).eval 0

/-- The share of party `i`, for the higher coefficients `a`. -/
def share (s : V) (a : Fin d → V) (i : Fin N) : V := s + ∑ k : Fin d, P.point i ^ (k.1 + 1) • a k

/-- Each signer owns its nonce and its share from the start. -/
noncomputable def real (s : V) :
    System (Act N L F V) (Out L V W X) (((ℓ : L) → {i // i ∈ P.signers ℓ} → X) × (Fin d → V))
  | as, .commit ℓ, t => .commitment (∑ i with i.1 ∉ order as, P.commit (t.1 ℓ i))
  | as, .respond ℓ c, t =>
    .response (∑ i with i.1 ∉ order as, (P.respond (t.1 ℓ i) + c (weight P ℓ i.1 • share P s t.2 i.1)))
  | _, .corrupt i, t =>
    .state (some (share P s t.2 i)) fun ℓ => if h : i ∈ P.signers ℓ then some (t.1 ℓ ⟨i, h⟩) else none

/-- Element `j` of a pool, if there is one. -/
def nth {Y : Type} (p : Fin m → Y) (j : ℕ) : Option Y := if h : j < m then some (p ⟨j, h⟩) else none

/-- The corrupted signers of a session, oldest first. -/
def fallen (ℓ : L) (as : List (Act N L F V)) : List (Fin N) := (order as).filter (· ∈ P.signers ℓ)

/-- The simulator. It gets the core's commitment `A ℓ` and the core's response `B ℓ c`, and holds a pool of `m` nonces
for each session and `d` uniform shares. Each corrupted party gets the next share, and the next nonce of the pool of each session that it signs. -/
noncomputable def simulator (A : L → W) (B : L → (V →ₗ[F] V) → V) :
    System (Act N L F V) (Out L V W X) ((L → Fin m → X) × (Fin d → V))
  | as, .commit ℓ, t => .commitment (A ℓ + ∑ j with (fallen P ℓ as).length ≤ j.1, P.commit (t.1 ℓ j))
  | as, .respond ℓ c, t =>
    .response (B ℓ c + ∑ j with (fallen P ℓ as).length ≤ j.1, P.respond (t.1 ℓ j)
      - ∑ i ∈ P.signers ℓ with i ∈ order as, c (weight P ℓ i • (nth t.2 ((order as).idxOf i)).getD 0))
  | as, .corrupt i, t =>
    .state (nth t.2 ((order (.corrupt i :: as)).idxOf i)) fun ℓ =>
      if i ∈ P.signers ℓ then nth (t.1 ℓ) ((fallen P ℓ (.corrupt i :: as)).idxOf i) else none

/-- The simulator beside a core of nonces for each session, the only place where the secret is read. -/
noncomputable def ideal (s : V) :
    System (Act N L F V) (Out L V W X) (((L → Fin m → X) × (Fin d → V)) × ((ℓ : L) → Fin (P.core ℓ) → X)) :=
  fun as a t =>
    simulator P (fun ℓ => ∑ k, P.commit (t.2 ℓ k)) (fun ℓ c => c s + ∑ k, P.respond (t.2 ℓ k)) as a t.1

/-- **Sessions.** Let the points be distinct and nonzero, and let each session have more than `d` signers, `m` more than its
core. Then each event with at most `m` corrupted parties has one chance in both systems, for each adaptive
environment. -/
def Claim : Prop :=
  ∀ (N m d : ℕ) (L F V W X : Type) [Fintype L] [DecidableEq L] [Field F] [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Fintype X] (P : Setting N L F V W X),
    Function.Injective P.point → (∀ i, P.point i ≠ 0) → m ≤ d → d ≤ N →
    (∀ ℓ, (P.signers ℓ).card = m + P.core ℓ ∧ d < (P.signers ℓ).card) →
    ∀ (s : V) (env : Env (Act N L F V) (Out L V W X)) (n : ℕ) (E : List (Act N L F V × Out L V W X) → Prop),
      (∀ v, E v → (order (v.map Prod.fst)).length ≤ m) →
      chance (real (d := d) P s) env n E = chance (ideal (m := m) (d := d) P s) env n E

end Adaptive.Session
