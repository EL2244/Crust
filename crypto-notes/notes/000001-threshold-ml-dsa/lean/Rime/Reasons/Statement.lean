import Rime.Statement
import Rime.Reasons.Statement.Claims
import Rime.Reasons.Statement.Formulas
import Rime.Reasons.Statement.AnyReason
import Quantum.Lift.Statement.Circuits
/-! # Rime with reasons: the statement

In the game of Rime/Statement.lean a step that fails returns nothing. The code of a party also says why, and may name
another party. At replies 3 and 4 of key generation and at Load the checks read secrets, so the model's names depend on them.
The specification names no kinds of refusal, so these follow the checks of the code, which names fewer parties (the game with reasons in
proofs/order-of-tests.md shows the verdict of each test). Rime.Tie.withReasons
(ties/Refine/Rime/Reasons.lean) carries some of the bounds for these reasons to games on the Rust code, at twice the messages,
on random oracles and under the limits that its statement lists. Up to these names it fixes the value of a reason at a refused reply, Recover or Sign that decodes.
This file states the claim of Rime/Statement.lean for the game in which each refusal of an honest party shows its reason
(Rime/Reasons/Model/Game.lean, with the reasons of Rime/Reasons/Model/Reasons.lean). The premises, the caps, the problems,
the bound with numbers, its values and its other limits are those of that file.

The proof's inner game shows secret values at a failed step. One more layer, explain, computes each reason from these
values and from public ones (Rime/Reasons/Statement/Reductions.lean). It makes under 2^22 (Q_m + 2) calls of its own for
Q_m moves, which the unit ε already covers. The exact bounds stand at gains that count these calls too, and the quantum
bound at the adversary whose branches of chance 0 are cut. The numbers also hold for the game that shows the secret
values themselves, and for each other rule that computes a reason from these values and public data with at most 2^19
calls that the adversary can repeat (Rime/Reasons/Statement/AnyReason.lean).

The claim says that reasons keep unforgeability. It does not say that a named party cheated, since the network can alter
any unsigned message. Bound sessions are not covered, and there the reason of Sign follows a check that reads a secret.
The rows that sign with ML-DSA-87, suites 7 and 11 with repair, the open form, data of other descriptions and the bound
over counted steps have no game with reasons either. -/
noncomputable section
namespace Rime.Reasons
open Classical Finset Function Common
open Model (Counts Output setting)
variable {ρ : Row} {W : World ρ.n}

/-- An adversary gets the honest parties' identity keys, calls the two oracles and makes moves. Beside each reply it gets
the reason, if a step of an honest party ran and refused. -/
abbrev Adversary (w : Encoding.Wire (setting ρ W)) := Player (shakes w) (Option Why) (Output ρ W)
/-- The probability that A forges in the game with reasons. The wins and the counts are those of Rime.forgeChance. -/
def forgeChance (w : Encoding.Wire (setting ρ W)) (k : Counts) (fewest : Prop) (weak : Bool) (A : Adversary w) : ℝ :=
  chance (reasons W) checks (shakes w) k fewest weak A
/-- A makes at most qM moves on each path. -/
def Moves {w : Encoding.Wire (setting ρ W)} (A : Adversary w) (qM : ℕ) : Prop := Sends Sum.isLeft A qM
/-- A makes at most qH calls of the two oracles on each path. -/
def Calls {w : Encoding.Wire (setting ρ W)} (A : Adversary w) (qH : ℕ) : Prop := ∀ keys, Law.Calls Sum.isLeft (A keys) qH

/-- **Unforgeability with numbers, for classical adversaries.** The first bound is the sum over the honest parties. The
second counts the runs of the fixed honest party h and has no such sum. -/
def Numbers : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) U i w k δ d, Premises (W := W) U i w k → Capped W → GivesUp W δ →
  ∀ weak (A : Adversary w) qH qM, Calls A qH → Moves A qM → let ε := unit ρ qH qM
    forgeChance w k True weak A ≤ ∑ h ∈ univ \ W.C, partyTerms (W := Model.counting W h) weak U i (innerAt h A) ε
      (identityTerms (W := Model.counting W h) δ d (innerAt h A) ε qM) ∧
    forgeChance w k False weak A ≤ partyTerms weak U i (direct A) ε (identityTerms δ d (direct A) ε qM)

/-- The same bounds, with the identity keys in the game with named rnd. -/
def NumbersNamedRnd : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) U i w k, Premises (W := W) U i w k → Capped W →
  ∀ weak (A : Adversary w) qH qM, Calls A qH → Moves A qM → let ε := unit ρ qH qM
    forgeChance w k True weak A ≤ ∑ h ∈ univ \ W.C, partyTerms (W := Model.counting W h) weak U i (innerAt h A) ε
      (namedRndTerms (W := Model.counting W h) (innerAt h A)) ∧
    forgeChance w k False weak A ≤ partyTerms weak U i (direct A) ε (namedRndTerms (direct A))

/-- The four bounds above, for the chances pr at both readings of Q_g, with the advantages read at the adversary A of the
game that shows secrets. -/
def Bounded {w : Encoding.Wire (setting ρ W)} (weak : Bool) (U : PieceSet (setting ρ W)) (i : Fin ρ.n) (pr : Prop → ℝ)
    (A : Player (shakes w) ShownValues (Output ρ W)) (ε : ℝ) (qM : ℕ) : Prop :=
  let B (h) := Shown.fromBoth (moved h A); let B₀ := Shown.fromBoth A
  (∀ δ d, GivesUp W δ → pr True ≤ ∑ h ∈ univ \ W.C, partyTerms (W := Model.counting W h) weak U i (B h) ε
      (identityTerms (W := Model.counting W h) δ d (B h) ε qM) ∧
    pr False ≤ partyTerms weak U i B₀ ε (identityTerms δ d B₀ ε qM)) ∧
  pr True ≤ ∑ h ∈ univ \ W.C, partyTerms (W := Model.counting W h) weak U i (B h) ε
    (namedRndTerms (W := Model.counting W h) (B h)) ∧
  pr False ≤ partyTerms weak U i B₀ ε (namedRndTerms B₀)

/-- **The same numbers when secret values are shown.** In this game a refused reply 2 shows the root value, from which
the party's root key comes, the coins of its encapsulations, the seeds that it deals and the opening of the pad on its
images. A refused reply 3 shows the decapsulated keys, and a refused reply 4 the root value, the seeds of the party's
pieces and the values from which its pair keys come. A refused Recover shows the opened box, if Check and the mac pass. The party's seed, its decapsulation
key, its identity key and the secrets of a session are never shown. The unit ε is that of Q_h calls, and has room for
2^24 (Q_m + 2) more. -/
def NumbersShown : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) U i w k, Premises (W := W) U i w k → Capped W →
  ∀ weak (A : Player (shakes w) ShownValues (Output ρ W)) qH qM,
    (∀ keys, Law.Calls Sum.isLeft (A keys) (qH + 2 ^ 24 * (qM + 2))) → Sends Sum.isLeft A qM →
    Bounded weak U i (chance (secrets W) checks (shakes w) k · weak A) A (unit ρ qH qM) qM

/-- **The same numbers for other reasons.** They hold, with the same unit ε, for each rule that computes its reason from
the keys that the checks of replies 3 and 4 read, the values above and public data, with at most 2^19 calls at points
that the adversary can read (Fits). Such a rule may order the checks in another way or say which one failed, within the
limits of AnyReason: not the mac before Check at Recover, and no detail on checks of the secrets of a session. -/
def NumbersForRules : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) U i w k, Premises (W := W) U i w k → Capped W →
  ∀ (D : Type) (g : Rule ρ W D), let read := readBoth (Model.code w); g.Fits (Φ := shakes w) read (2 ^ 19) →
  ∀ weak (A : Player (shakes w) D (Output ρ W)) qH qM, (∀ keys, Law.Calls Sum.isLeft (A keys) qH) → Sends Sum.isLeft A qM →
    Bounded weak U i (g.chance checks (shakes w) k · weak A) (explainBy read g A) (unit ρ qH qM) qM

/-- On both hashes, explain makes under 2^22 (Q_m + 2) calls of its own for Q_m moves. -/
def Count : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) qM, own W 30 qM < 2 ^ 22 * (qM + 2)

/-- The right side at the gains v. It is that of Rime.exactBound for the adversary under explain, at gains that count the
calls of explain too. -/
def exactBound {w : Encoding.Wire (setting ρ W)} (δ : ℝ) (d : W.identity.Sig) (U : PieceSet (setting ρ W)) (i : Fin ρ.n)
    (y : Bound.Choice) (weak : Bool) (A : Adversary w) (v : Gains) (qM : ℕ) : ℝ := onFewest (.hedged δ d) U i y weak A v qM

/-- **Unforgeability for classical adversaries**, at all counts up to 2^256 runs. -/
def ClassicalBound : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) U i w k δ s, Premises (W := W) U i w k → GivesUp W δ →
  ∀ y : Bound.Choice, y.Ok → ∀ weak (A : Adversary w) qH qM, Calls A qH → Moves A qM →
    forgeChance w k True weak A ≤ exactBound δ s U i y weak A (Gains.counted qH) qM

/-- The quantum adversary F, which stops with the output out before a message past the N-th. A message is a call that o
does not mark. -/
abbrev stopped {I Q α : Type} {R : Q → Type} (F : Quantum.Attacker I Q R α) (o : Q → Bool) (out : α) (N : ℕ) :=
  F.trimmed (!o ·) out N

/-- **Unforgeability for quantum adversaries.** The adversary calls both oracles in superposition, sends classical moves and
reads classical reasons. The cap on moves is asked of the branches that can happen. The right side stands at the same
adversary with its other branches cut at this cap, which is the one that Solvers lifts. This bound has no form with
numbers. -/
def QuantumBound : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) U i w k δ s, Premises (W := W) U i w k → GivesUp W δ →
  ∀ y : Bound.Choice, y.Ok → ∀ weak (F : QuantumAdversary (shakes w) (Option Why)) out q d c qM, F.Caps Sum.isLeft 1 q d c →
    Moves F.shadow qM → forgeChance w k True weak F.shadow ≤
      exactBound δ s U i y weak (stopped F Sum.isLeft out qM).shadow (Gains.quantum q d c) qM

/-- The cut changes only branches of chance 0. For an adversary of any game, let the cap on messages hold on the branches
that can happen. Then the cut adversary keeps all counts, has the cap on all branches, and wins each game as often. So each
quantum bound with reasons may be read at the cut adversary, where each clause Lifts gives a cap on all branches. -/
def Trims : Prop := ∀ (I Q α : Type) (R : Q → Type) (F : Quantum.Attacker I Q R α) o out q d c N, F.Caps o 1 q d c →
  Sends o F.shadow N → let G := stopped F o out N
  G.Caps o 1 q d c ∧ (∀ enc, F.Usual o enc q d c → G.Usual o enc q d c) ∧ Sends o (fun i => (G.tree i).skel) N ∧
  Sends o G.shadow N ∧ ∀ (β : Type) (f : α → β) (Γ : Game I R β),
    (Γ.chance fun i => f <$> G.shadow i) = Γ.chance fun i => f <$> F.shadow i

/-- The chain for QuantumBound. B is the tree of the cut adversary under explains. Its shadow is the program at which
exactBound reads the advantages. It has the caps that Shown.Lifts takes, in the usual model too, and the adversary of the
inner game has the cap on messages that the rows of Rime.Solvers take. -/
def Joined : Prop := ∀ (ρ : Row) (W : World ρ.n) (w : Encoding.Wire (setting ρ W)), Model.Wired w →
  ∀ (F : QuantumAdversary (shakes w) (Option Why)) out q d c qM, F.Caps Sum.isLeft 1 q d c → Moves F.shadow qM →
    let G := stopped F Sum.isLeft out qM; let read := readBoth (Model.code w)
    let B : QuantumAdversary (shakes w) ShownValues :=
      ⟨F.S, F.start, fun vk => Model.Hosted.tree (explains read) (fun a _ => .ret a) (G.tree vk) (opened vk)⟩
    B.shadow = explain read G.shadow ∧ B.Caps Sum.isLeft 1 q d (c + own W 30 qM) ∧
    (∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) → F.Usual Sum.isLeft enc q d c →
      B.Usual Sum.isLeft enc' q d (c + own W 30 qM)) ∧ Sends Sum.isLeft (fun i => (B.tree i).skel) qM ∧
    Sends Sum.isLeft B.shadow qM ∧ ∀ h, Sends Wide.mark (innerAt h G.shadow) (2 * qM)

/-- The game answers an oracle call by one call of a random oracle (Host). The layer explain makes a quantum adversary with
the same registers, slots and layers and with more classical calls (Lifts, with the count in Costs). The cap on these calls
holds on all branches if the cap on moves does, which Trims gives, and Joined puts the two together. The layers down to
the inner game take a cap on all branches and keep all counts (Shown.Lifts, and Wide.Lifts of Rime.Solvers for the last
one). Below them the reductions are those of Rime.Solvers. As there, the cap on messages reaches the inner game on the
branches that can happen, so the count of classical calls of a program with one call a slot needs a second cut, which no
clause joins. -/
def Solvers : Prop := Host ∧ Costs ∧ Lifts ∧ Trims ∧ Joined ∧ Shown.Lifts

/-- An adversary that reads no reason forges as often as in the game of Rime/Statement.lean, and no reason draws a coin. -/
def Ties : Prop := (∀ (ρ : Row) (W : World ρ.n) (w : Encoding.Wire (setting ρ W)) k fewest weak (A : Rime.Adversary w), Model.Wired w →
    forgeChance w k fewest weak (forget _ A) = Rime.forgeChance w k fewest weak A) ∧
  ∀ (ρ : Row) (W : World ρ.n) C (y : Model.Move ρ W) s, NoDraw (why C y s).run

/-- Rime's claim for the masked form under static corruption, in the game with reasons. Formulas.Values gives the reasons
as formulas in the values of the oracles. -/
def Claim : Prop := Numbers ∧ NumbersNamedRnd ∧ (NumbersShown ∧ NumbersForRules ∧ AnyReason ∧ Rules ∧ Differ) ∧ Count ∧
  ClassicalBound ∧ QuantumBound ∧ Solvers ∧ Ties ∧ Formulas.Values
end Rime.Reasons
