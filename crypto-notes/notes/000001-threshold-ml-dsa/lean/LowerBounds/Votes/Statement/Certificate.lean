import Mathlib
/-!
# A hash-checked certificate holds many secrets

A cheap vote can be a hash preimage: before the vote, a public *pin* `G(a, x a)` fixes a secret `x a` under the label
`a`, and the vote shows the secret. A certificate convinces a verifier that the secrets of a list of `m` labels have
been shown. A BLS certificate is one group element, whatever the quorum. This file states that a certificate checked
by hashes alone cannot be that short: if `g` corrupt parties cannot make one, it has nearly `(g + 1) λ` bits.

The secrets and the parties' states may have any joint distribution, but each secret is fixed by the state of one party,
its owner, which the adversary may read, and no secret, state or public value but the pins is drawn through `G`. So a secret of a trusted dealer, whose state
the adversary cannot read, one that parties share with no dealer, and a hash evaluated inside a secure computation lie outside. Soundness is
asked against an adversary that reads states adaptively. The hash `G` is a random oracle. Calls to it are counted, and
computation is free.
-/
namespace LowerBounds.Votes.Cert
open Finset
open scoped BigOperators Classical
noncomputable section

/-- A deterministic program with calls to an oracle from `I` to `O`. -/
inductive Alg (I O α : Type) : Type
  | ret (a : α) : Alg I O α
  | ask (i : I) (k : O → Alg I O α) : Alg I O α

namespace Alg
variable {I O α : Type}
/-- The result with the oracle `G`. -/
def run (G : I → O) : Alg I O α → α
  | ret a => a
  | ask i k => run G (k (G i))
/-- The points called with the oracle `G`, in order. -/
def asked (G : I → O) : Alg I O α → List I
  | ret _ => []
  | ask i k => i :: asked G (k (G i))
/-- At most `n` calls on every path. -/
def Bound : ℕ → Alg I O α → Prop
  | _, ret _ => True
  | n, ask _ k => ∃ m, n = m + 1 ∧ ∀ o, Bound m (k o)
end Alg

/-- All that is drawn apart from the oracle: outcomes `Ω` with weights `w`, each party's state `st`, the secret `x a`
of each of the `m` labels with an owner `own a` whose state fixes it, and public data. -/
structure World (Ω Party S X Pub : Type) [Fintype Ω] (m : ℕ) where
  w : Ω → ℝ
  w_nonneg : ∀ ω, 0 ≤ w ω
  w_sum : ∑ ω, w ω = 1
  st : Party → Ω → S
  own : Fin m → Party
  x : Fin m → Ω → X
  own_det : ∀ a ω ω', st (own a) ω = st (own a) ω' → x a ω = x a ω'
  pub : Ω → Pub

/-- The oracle's points: a label with a candidate secret, or any other input. -/
abbrev Pt (m : ℕ) (X O : Type) := (Fin m × X) ⊕ O
/-- Certificates are strings of `s` bits. -/
abbrev Cert (s : ℕ) := Fin s → Bool

/-- An adversary reads parties' states adaptively, calls the oracle and outputs a certificate. -/
inductive Adv (Party S P Y C : Type) : Type
  | out (c : C) : Adv Party S P Y C
  | rd (i : Party) (k : S → Adv Party S P Y C) : Adv Party S P Y C
  | call (p : P) (k : Y → Adv Party S P Y C) : Adv Party S P Y C

namespace Adv
variable {Party S P Y C : Type}
/-- The output, with the states `st` and the oracle `G`. -/
def run (st : Party → S) (G : P → Y) : Adv Party S P Y C → C
  | out c => c
  | rd i k => run st G (k (st i))
  | call p k => run st G (k (G p))
/-- At most `q` calls and `r` states read, on every path. -/
def Bnd : ℕ → ℕ → Adv Party S P Y C → Prop
  | _, _, out _ => True
  | q, r, rd _ k => 0 < r ∧ ∀ s, Bnd q (r - 1) (k s)
  | q, r, call _ k => 0 < q ∧ ∀ y, Bnd (q - 1) r (k y)
end Adv

variable {Ω Party S X Pub O Y : Type} [Fintype Ω] [Fintype X] [Fintype O] [Fintype Y] {m : ℕ}

/-- The pins: the oracle at the true secrets. -/
def pinsOf (W : World Ω Party S X Pub m) (G : Pt m X O → Y) (ω : Ω) : Fin m → Y :=
  fun a => G (.inl (a, W.x a ω))

/-- `u` stands in the list before the first `v`, or neither stands in it. -/
def FirstBefore {α : Type} (u v : α) : List α → Prop
  | [] => True
  | y :: L => y = u ∨ (y ≠ v ∧ FirstBefore u v L)

/-- The calls `L` reach every true secret, and first reach them in the order of the labels. -/
def Ordered (xs : Fin m → X) (L : List (Pt m X O)) : Prop :=
  (∀ a, (.inl (a, xs a) : Pt m X O) ∈ L) ∧
    ∀ b a, b < a → FirstBefore (.inl (b, xs b) : Pt m X O) (.inl (a, xs a)) L

/-- A certificate scheme: a verifier with `QV` calls that reads public data, pins and a certificate, and an encoder
with `QE` calls that makes a certificate from the secrets. On the encoder's output the verifier accepts, and hashes
each secret in the order of the labels. -/
structure Scheme (W : World Ω Party S X Pub m) (O Y : Type) (s QV QE : ℕ) where
  V : Pub → (Fin m → Y) → Cert s → Alg (Pt m X O) Y Bool
  enc : Pub → (Fin m → X) → Alg (Pt m X O) Y (Cert s)
  V_bnd : ∀ d π ξ, (V d π ξ).Bound QV
  enc_bnd : ∀ d xs, (enc d xs).Bound QE
  honest : ∀ ω (G : Pt m X O → Y),
    (V (W.pub ω) (pinsOf W G ω) ((enc (W.pub ω) fun a => W.x a ω).run G)).run G = true ∧
    Ordered (fun a => W.x a ω) ((V (W.pub ω) (pinsOf W G ω) ((enc (W.pub ω) fun a => W.x a ω).run G)).asked G)

variable {W : World Ω Party S X Pub m} {s QV QE : ℕ} [DecidableEq X] [DecidableEq O]

/-- The chance that the adversary's certificate is accepted, over the world and a uniform oracle. -/
def prAdv (Sc : Scheme W O Y s QV QE) (A : Pub × (Fin m → Y) → Adv Party S (Pt m X O) Y (Cert s)) : ℝ :=
  ∑ ω, W.w ω * ((univ.filter fun G : Pt m X O → Y =>
    (Sc.V (W.pub ω) (pinsOf W G ω) ((A (W.pub ω, pinsOf W G ω)).run (fun i => W.st i ω) G)).run G = true).card /
      (Fintype.card (Pt m X O → Y) : ℝ))

/-- Security of `λ` bits against `g` corrupt parties: with `Q` calls an adversary succeeds with chance at most
`(1 + Q) 2^(-λ)`. -/
def Sound (Sc : Scheme W O Y s QV QE) (lam g : ℕ) : Prop :=
  ∀ Qb : ℕ, Qb ≤ 2 ^ (lam - 1) → ∀ A : Pub × (Fin m → Y) → Adv Party S (Pt m X O) Y (Cert s),
    (∀ i, (A i).Bnd Qb g) → prAdv Sc A ≤ (1 + Qb) / 2 ^ lam

/-- The bound in bits: `(g + 1) λ' - 3`, where `λ' = λ - log₂(8m) - log₂(e QV/(g + 1)) - 0.02`. -/
def certBits (lam g m QV : ℕ) : ℝ :=
  ((g : ℝ) + 1) * (lam - Real.logb 2 (8 * m) - Real.logb 2 (Real.exp 1 * QV / (g + 1)) - 0.02) - 3

/-- **The size of a certificate.** A scheme that is sound against `g` corrupt parties has certificates of at least
`certBits λ g m QV` bits. If votes hold their owners' secrets and fewer than a quorum of votes must not give a
certificate, read votes for states and the quorum for `g + 1`. -/
def Claim : Prop :=
  ∀ (Ω Party S X Pub O Y : Type) [Fintype Ω] [Fintype X] [Fintype O] [Fintype Y] [DecidableEq X] [DecidableEq O]
    (m s QV QE : ℕ) (W : World Ω Party S X Pub m) (Sc : Scheme W O Y s QV QE) (lam g : ℕ),
    1 ≤ m → 10 ≤ lam → m * QV * 2 ^ 10 ≤ 2 ^ lam → QE * 2 ^ 10 ≤ 2 ^ lam → 2 ^ lam ≤ Fintype.card Y →
    Sound Sc lam g → certBits lam g m QV ≤ s

/-- **Numbers.** At `λ = 192` and 25,000 calls of the verifier the bound passes 734 bytes for 34 secrets against 33
corrupt parties, and 1,447 bytes for 67 secrets against 66 votes. -/
def ClaimBytes : Prop := (734 * 8 : ℝ) < certBits 192 33 34 25000 ∧ (1447 * 8 : ℝ) < certBits 192 66 67 25000

end
end LowerBounds.Votes.Cert
