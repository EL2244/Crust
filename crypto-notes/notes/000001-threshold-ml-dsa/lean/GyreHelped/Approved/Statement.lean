import GyreHelped.Engine.Statement.Lazy
/-! # Helped Gyre's engine with approvals that name the signers

In `Engine.game` a signer's first answer on a message stands for its approval. Here approvals are commands of their own. The
caller of holder `j` approves a message for a run and a set `S` of signers, and `j` answers round 1 only on an attempt that was
handed to `S` in that run, on that message; any other request is refused with no change, as in round 1 of the specification. A
message is *approved* under a run once, for some set of `T` holders, each honest member has approved it for that set. This is
level 4 at approval, read for this game: the run stands for the name of the key, an approval names no attempt and no nonce, and no
claim ties the game to `Common.Threshold`. The adversary gives the approvals, and wins with a signature on a message that is not approved.

The reduction keeps the list of approvals, makes the same test on the name of the attempt, which holds its signers, and passes
all else on. So the bound is that of `Engine.Lazy.Unforgeable65`, in the same model: static corruption, one committee, ideal
links, classical calls. -/
noncomputable section
namespace GyreHelped.Approved
open Classical Finset Function Common Common.Regularity GyreHelped.Engine
open scoped BigOperators
variable {p : Setup} {L : Layer.LockField}

/-- An approval: the holder, the run, the signers and the message. -/
abbrev Word (p : Setup) := Fin p.N × Run p × Finset (Fin p.N) × Bytes
/-- The adversary makes the moves of the engine's game and gives approvals. -/
abbrev Adversary (p : Setup) (L : Layer.LockField) := Prog (Move p L ⊕ Word p) (Two Move.Reply fun _ => Unit) (Run p × Bytes × Sig)
/-- The refusal of a move under the approvals `l`: round 1 with no approval for its holder, run, signers and message. -/
def refusal (l : List (Word p)) : (mv : Move p L) → Option mv.Reply
  | .round1 a j msg => if (j, a.1.rid.run, a.1.req.signers, msg) ∈ l then none else some none
  | _ => none
/-- Each honest member of some set of `T` holders has approved the message for that set under run `r`. -/
def Approved (l : List (Word p)) (r : Run p) (m : Bytes) : Prop :=
  ∃ S : Finset (Fin p.N), #S = p.T ∧ ∀ j ∈ S \ p.Cs, (j, r, S, m) ∈ l

section Game
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The parties of the engine's game behind their callers. -/
def host {Q : Type} {R : Q → Type} (ω : Table p L) : (x : Move p L ⊕ Word p) → List (Word p) × State p L →
    Act p L Q R (Two Move.Reply (fun _ => Unit) x × List (Word p) × State p L)
  | .inl mv, u => match refusal u.1 mv with
    | some v => pure (v, u)
    | none => (fun y => (y.1, u.1, y.2)) <$> answer H expandA sl ω mv u.2
  | .inr w, u => pure ((), w :: u.1, u.2)
/-- The game: as `Engine.game`, with *approved* in place of *signed*. -/
def game (count n : ℕ) (𝒜 : Adversary p L) : (Layer.W H expandA).Prog Prop := do
  let ω ← sample (unif (Table p L))
  let ((r, m, σ), l, s) ← aside Oracle.law (𝒜.serve (host H expandA sl ω) ([], State.empty))
  let pk := keyOf expandA ω s r
  pure ((← accepts (Layer.W H expandA).hash 55 (PK.of pk.1 pk.2) m σ) ∧ r ∈ s.born ∧ ¬ Approved l r m ∧
    s.born.length ≤ count ∧ ∀ r' ∈ s.born, (s.lanes r').length ≤ n)
end Game
/-- The counts of `Engine.Bounded`. -/
def Bounded (𝒜 : Adversary p L) (Qc QG Qb Rk : ℕ) : Prop :=
  𝒜.Calls (fun | .inl (.coin _) => true | _ => false) Qc ∧ 𝒜.Calls (fun | .inl (.oracle _) => true | _ => false) QG ∧
    𝒜.Calls (fun | .inl (.start j ..) => decide (j ∈ p.first) | _ => false) Qb ∧
    𝒜.Calls (fun | .inl (.keygen (.inl j) _) => decide (j ∈ p.first) | _ => false) Rk

/-- The callers alone: they keep the approvals, refuse as the host does, and pass all other moves on. -/
def callers : (x : Move p L ⊕ Word p) → List (Word p) → Prog (Move p L) Move.Reply (Two Move.Reply (fun _ => Unit) x × List (Word p))
  | .inl mv, l => match refusal l mv with
    | some v => pure (v, l)
    | none => (·, l) <$> call (R := Move.Reply) mv
  | .inr w, l => pure ((), w :: l)
/-- The adversary of the engine's game. -/
def toEngine (𝒜 : Adversary p L) : Engine.Adversary p L := Prod.fst <$> 𝒜.serve callers []

/-- **Approvals that name the signers cost nothing.** -/
def Reduces : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (𝒜 : Adversary p L) (count n : ℕ),
  (Layer.W H expandA).Pr (game H expandA sl count n 𝒜) ≤ (Layer.W H expandA).Pr (Engine.game H expandA sl count n (toEngine 𝒜)) ∧
    ∀ Qc QG Qb Rk, Bounded 𝒜 Qc QG Qb Rk → Engine.Bounded (toEngine 𝒜) Qc QG Qb Rk
/-- **Unforgeability at level 4**, with the bound and the solvers of `Engine.Lazy.Unforgeable65`. -/
def Unforgeable65 : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (H : Bytes → Out)
    (expandA : Rho → Mat) (𝒜 : Adversary p lock) (count n Qc QG Qb Rk passes : ℕ), p.Ok → lock.ℓ * sl.d ≤ 3124 →
    Bounded 𝒜 Qc QG Qb Rk → 6 ≤ passes →
  let W : World := .plain H expandA
  let B₁ (g : ℕ) := Layer.toOnline H expandA p.T (Bare.toLayer H expandA lock p.Cs (Lazy.toBare H expandA sl g n (toEngine 𝒜)))
  let B₂ (g : ℕ) := Online.toWrapped H expandA (B₁ g)
  W.Pr (game H expandA sl count n 𝒜) ≤ ∑ g ∈ range count, (W.euf65 true passes (prep.toStock H expandA passes (B₂ g)) +
      ∑ τ ∈ range n, (W.mlwe65 (Ladder.widenM widening (Online.lieTest H expandA true (B₁ g) τ)) -
        W.mlwe65 (Ladder.widenM widening (Online.lieTest H expandA false (B₁ g) τ)) +
        W.mlwe65 (Ladder.widenM widening (prep.test H expandA passes (B₂ g) τ))) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + n / 2 ^ 299 + 2 * QG / Fintype.card lock.F) + luck p Qc Qb Rk
end GyreHelped.Approved
