import Rime.Proof.FlagsClaims
import Rime.Reasons.Model.FlagsGame
import Rime.Reasons.Witness.ToyWorlds
/-! # Rime with accept bits first and reasons: the claims

Tie and Equal say that an adversary has the same chance in this game as the lifted adversary has in the masked game
with reasons. Passes and Lifts say that the layer keeps gains, calls, messages and quantum adversaries. The bounds,
Printed and Closed are those of Rime.Reasons.Statement.Claims for the lifted adversary, under the heads
rime/flags-65/, where N counts each Respond as a move. The party with the fewest runs, Printed and Closed stand on
both hashes alone. Forgets says that an adversary that reads no reason has its chance in Rime.Model.FlagsGame. Met
meets the premises with an adversary that wins with a chance above 0, in the frame of Rime.Reasons.Witness.ToyWorlds.
Numbers stand in Closed alone, for classical adversaries. The limits of Rime.Proof.FlagsClaims and
Rime.Reasons.Statement.Claims hold here. -/
open Rime.Model Rime.Model.Closed Rime.Witness
noncomputable section
namespace Rime.Reasons.Flags
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
variable {ρ : Row} {W : World ρ.n}

/-- The faces, under the heads of this form: typed points, bytes, both hashes and whole streams of both hashes. -/
def Four (P : Face (signer ρ W) → Prop) : Prop := Flags.Faces P ∧ ∀ w, Flags.Wired w → P (Shake.full (code w))

/-- On a steady face, for each verdict on the output and the state of the masked game, an adversary has the same chance as
the lifted adversary has in the masked game with reasons. -/
def Tie : Prop := ∀ (ρ : Row) (W : World ρ.n) (Φ : Face (signer ρ W)) (x : Tests) (α : Type)
  (last : α → Model.State ρ W → Prog Φ.Z Φ.V Bool) (A : Player Φ α), Φ.Steady →
  (Game.on Φ.ν (Flags.opening.via Φ.text) (host x Φ) fun f s => last f s.base).chance A =
    (Game.on Φ.ν (setup.via Φ.text) (Reasons.host (reasons W) x Φ) last).chance (lifted A)
/-- The same on the four faces, for both wins, with and with no count of oracle calls. -/
def Equal : Prop := ∀ (ρ : Row) (W : World ρ.n), Four fun Φ : Face (signer ρ W) => ∀ x k least weak A,
  chance x Φ k least weak A = Reasons.chance (reasons W) x Φ k least weak (lifted A) ∧
  printed x Φ k least weak A = Reasons.printed (reasons W) x Φ k least weak (lifted A)
/-- The lifted adversary keeps the gains and the counts of moves and calls. -/
def Passes : Prop := ∀ (ρ : Row) (W : World ρ.n) (Φ : Face (signer ρ W)) (α : Type) (A : Player Φ α),
  (∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (lifted A)) ∧
  (∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (lifted A) N) ∧
  ∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft (lifted A i) q
/-- On a steady face, an adversary that reads no reason has its chance in Rime.Model.FlagsGame. -/
def Forgets : Prop := ∀ (ρ : Row) (W : World ρ.n) (Φ : Face (signer ρ W)) x k least weak A, Φ.Steady →
  chance x Φ k least weak (forget A) = Model.Flags.chance x Φ k least weak A ∧
  printed x Φ k least weak (forget A) = Model.Flags.printed x Φ k least weak A

/-- The bounds for the adversaries and gains that meet P, with the right sides of the masked game with reasons at the
lifted adversary. -/
def Each (P : Premise) : Prop :=
  EachMasked fun ρ W U dl y => ∀ (m : Notion W.identity) (x : Tests) (k : Model.Counts) weak (v : Gains) N, m.Ok → x.Ok ρ → k.Under W →
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance x (typed _) k False weak A ≤ onTyped m U dl y weak (lifted A) v N) ∧
    ∀ w, Flags.Wired w → (∀ whole A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance x (bytes (code w) whole) k False weak A ≤ onBytes m U dl y weak (lifted A) v N) ∧
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance x (both (code w)) k False weak A ≤ onBoth m U dl y weak (lifted A) v N ∧
      chance x (both (code w)) k True weak A ≤ onFewest m U dl y weak (lifted A) v N) ∧
    ∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance x (Shake.full (code w)) k False weak A ≤ onFull m U dl y weak (lifted A) v N
/-- The win with the count qH of the adversary's oracle calls, on both hashes. -/
def Printed : Prop := EachMasked fun ρ W U dl y => ∀ (m : Notion W.identity) (x : Tests) (k : Model.Counts) weak N, m.Ok → x.Ok ρ → k.Under W →
  ∀ w, Flags.Wired w → ∀ A d, Sends Sum.isLeft A N →
  printed x (both (code w)) k True weak A ≤ onFewest m U dl y weak (capped k d (lifted A)) (Gains.counted k.qH) N
open Rime.Model.Closed in
/-- The bound with numbers, for classical adversaries on both hashes. The first part has Q_g bound the runs of some honest
party, and the second those of the party h. -/
def Closed : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (U : PieceSet (setting ρ W)) dl, Bound.Fit U dl → Capped W →
  ∀ (m : Notion W.identity) (x : Tests) (k : Model.Counts) weak q N w (A : Player (both (code w)) (Output ρ W)), m.Ok → x.Ok ρ →
    k.Under W → Flags.Wired w → (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → let ε := eps (Closed.size ρ q N)
    (∀ a : Fin ρ.n → Advantages, (∀ h ∉ W.C, Covers (W := counting W h) m U dl weak (innerAt h (lifted A)) ε (a h)) →
      chance x _ k True weak A ≤ ∑ h ∈ univ \ W.C, (Closed.side ρ W weak ε (a h) + added m N ε)) ∧
    ∀ a, Covers m U dl weak (direct (lifted A)) ε a → chance x _ k False weak A ≤ Closed.side ρ W weak ε a + added m N ε
/-- The game answers an oracle call by one call of a random oracle, with no draw and no change of state. -/
def Host : Prop := ∀ (ρ : Row) (W : World ρ.n), Four fun Φ : Face (signer ρ W) => ∀ x k least weak o,
  ∃ (z : Φ.Z) (m : Φ.V z → Φ.Rep o), ∀ s, (game x Φ k least weak).host (.inl o) s = .ask (.inr z) fun r => .ret (m r, s)
/-- A quantum adversary of this game. Under Caps it calls the oracles in superposition, and its moves and their replies
are classical. -/
abbrev QuantumAdversary (Φ : Face (signer ρ W)) := _root_.Quantum.Attacker (Keys ρ W) (Φ.O ⊕ Move ρ W) (Replies Φ) (Output ρ W)
/-- The layer lift runs the adversary once under a host that is pointwise on oracle calls. It makes of a quantum adversary
F the one whose tree is F's tree under the same host (Hosted.tree), with F's registers, first vector, acts and counts.
A cap on moves on all branches passes on. -/
def Lifts : Prop := ∀ (ρ : Row) (W : World ρ.n) (Φ : Face (signer ρ W)), ∃ (σ : Type) (s₀ : σ)
    (host : (x : Φ.O ⊕ Move ρ W) → σ → Prog (Φ.O ⊕ Model.Move ρ W) (Reasons.Replies Φ (Option Why)) (Replies Φ x × σ))
    (fin : Output ρ W → σ → Prog (Φ.O ⊕ Model.Move ρ W) (Reasons.Replies Φ (Option Why)) (Output ρ W)),
  (∀ (A : Player Φ (Output ρ W)) i, lifted A i = (A i).serve host s₀ >>= fun r => fin r.1 r.2) ∧
  Law.Pointwise Sum.isLeft Sum.isLeft 1 host ∧ ∀ (F : QuantumAdversary Φ) q d h, F.Caps Sum.isLeft 1 q d h →
    let F' : Reasons.QuantumAdversary Φ (Option Why) := ⟨F.S, F.start, fun i => Hosted.tree host fin (F.tree i) s₀⟩
    F'.shadow = lifted F.shadow ∧ F'.Caps Sum.isLeft 1 q d h ∧
    (∀ N, Sends Sum.isLeft (fun i => (F.tree i).skel) N → Sends Sum.isLeft (fun i => (F'.tree i).skel) N) ∧
    ∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) →
      F.Usual Sum.isLeft enc q d h → F'.Usual Sum.isLeft enc' q d h
/-- For each row, each corrupt set of fewer than T parties and each honest party h, some world meets the premises together
with a quantum adversary that wins with a chance above 0, for the hedged notion at δ = 0. The proof takes toy
primitives. No clause asks that the adversary read a reason or call an oracle. -/
def Met : Prop := Witness.Each fun ρ W Φ x => (∃ w : Encoding.Wire (setting ρ W), Flags.Wired w) ∧ Closed.Capped W ∧
  (∃ d, (Notion.hedged 0 d : Notion W.identity).Ok) ∧ ∀ least weak, ∃ (F : QuantumAdversary Φ) (N : ℕ), F.Caps Sum.isLeft 1 1 1 0 ∧
  Sends Sum.isLeft F.shadow N ∧ Sends Sum.isLeft (fun i => (F.tree i).skel) N ∧ (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧
  (Pos (Gains.counted 1) ∧ (Gains.counted 1).Bounds Sum.isLeft F.shadow) ∧
  0 < chance x Φ (counts ρ) least weak F.shadow ∧ 0 < printed x Φ (counts ρ) least weak F.shadow
/-- All claims of this file. -/
def Claims : Prop := Tie ∧ Equal ∧ Passes ∧ Forgets ∧ Three Each ∧ Printed ∧ Closed ∧ Host ∧ Lifts ∧ Met
end Rime.Reasons.Flags
