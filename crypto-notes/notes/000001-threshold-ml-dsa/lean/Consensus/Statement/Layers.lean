import Consensus.Statement.Game
/-! # Layers that hold no vote key

A relay of certificates, an elector of leaders, a timer or a side half beside each vote stands between the network and
the honest parties. It may delay, drop, repeat, rebuild or refuse what passes, and it may keep secrets of its own, drawn apart from the vote keys. It
holds no vote key, so it is part of the adversary, and the bound of `Safety` holds through it. The pair of lists and
a side half is written out as such a layer, with calls that read and set all secrets of the side half. -/
noncomputable section
namespace Consensus
open Common Classical Finset

/-- The bound of `Safety` for one adversary. -/
def Bounded (G : Setting) (n : ℕ) (A : Adversary) : Prop :=
  chance ((fun log => Forked G log ∨ Framed log) <$> play G n A) ≤
    ∑ i ∈ range n, (S G).euf (forger (S G) n i (run G A)) + (S G).coll (finder G n A)

/-- A layer answers calls of its own kind. It keeps a state, draws coins and reaches the honest parties by calls alone. -/
abbrev Layer (Q : Type) (R : Q → Type) (σ : Type) := (x : Q) → σ → Prog Call (fun _ => Option Bytes) (R x × σ)
/-- The adversary A behind a layer whose first state is drawn from `start`. -/
def through {Q σ : Type} {R : Q → Type} (layer : Layer Q R σ) (start : PMF σ) (A : Prog Q R Unit) : Adversary := do
  let s ← sample start
  Prod.fst <$> A.serve layer s

/-- **Layers are network behaviour.** -/
def Layered : Prop := ∀ (G : Setting) (n : ℕ) (Q σ : Type) (R : Q → Type) (layer : Layer Q R σ) (start : PMF σ)
  (A : Prog Q R Unit), 2 ≤ G.length → Bounded G n (through layer start A)

/-! ## Side halves -/

inductive HalfCall (H σ : Type)
  /-- A call of the game, with the side half of each list that it shows. -/
  | with (c : Call) (halves : List H)
  /-- The adversary reads all secrets of the side half. This corrupts no vote key. -/
  | secrets
  /-- The adversary puts secrets of its choice in their place. -/
  | set (ψ : σ)
abbrev HalfCall.Reply {H σ : Type} : HalfCall H σ → Type
  | .with .. => Option (Bytes × Option H)
  | .secrets => σ
  | .set _ => Unit
/-- Validators and clients that check both halves. On the secrets ψ of the side half, `ok` is its test of a certificate,
and `sign` gives the half of member j, or none. A list counts only with a side half that passes, and a vote is cast only
if the voter has a side half, with which it leaves. A scheme whose attestations have no side half gives a fixed value there. -/
def halves {H σ : Type} (ok : σ → Term → Subject → H → Prop) (sign : σ → Term → ℕ → Subject → Option H) (G : Setting) :
    Layer (HalfCall H σ) HalfCall.Reply σ
  | .secrets, ψ => pure (ψ, ψ)
  | .set ψ, _ => pure ((), ψ)
  | .with c hs, ψ =>
    let pass (T : Term) (ls : List (Subject × Cert)) := List.Forall₂ (fun l => ok ψ T l.1) ls hs
    let ask (half : Option H) := (fun r => (r.map (·, half), ψ)) <$> call c
    match c with
    | .vote _ T j s g => if pass T g.lists ∧ (sign ψ T j s).isSome then ask (sign ψ T j s) else pure (none, ψ)
    | .accept T h why => if pass T (why.lists G h) then ask none else pure (none, ψ)
    | _ => ask none

/-- **Safety does not lean on the side half.** For any side half, under any dealing of its secrets and with all of them
in the adversary's hands, the bound of `Safety` holds. -/
def Paired : Prop := ∀ (H σ : Type) (ok : σ → Term → Subject → H → Prop) (sign : σ → Term → ℕ → Subject → Option H)
  (G : Setting) (n : ℕ) (deal : PMF σ) (A : Prog (HalfCall H σ) HalfCall.Reply Unit),
  2 ≤ G.length → Bounded G n (through (halves ok sign G) deal A)

end Consensus
