import Rime.BoundSessions.Model.FlagsGame
import Rime.BoundSessions.Proof.Game.Sessions.FlagsSpec
import Rime.BoundSessions.Statement.Claims
/-! # Bound sessions with accept bits first: the claims

An attempt that all honest signers flagged counts as released, even if no response was sent. -/
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Pos calls)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Model
export Rime.Model (Counts Tests Keys Output Wired claim wire)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Flags

end Rime.BoundSessions.Model.Flags
namespace Rime.BoundSessions.Bound

end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Bound
export Rime.Bound (EachMasked)
end Rime.BoundSessions.Bound
noncomputable section
namespace Rime.BoundSessions.Model.Flags
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Bound Rime.BoundSessions.Keygen
variable {ρ : Row} {W : World ρ.n}

def Faces (P : _root_.Rime.BoundSessions.Model.Face (signer ρ W) → Prop) : Prop :=
  P (_root_.Rime.BoundSessions.Model.typed _) ∧ ∀ w, Wired w → (∀ whole, P (_root_.Rime.BoundSessions.Model.bytes (code w) whole)) ∧ P (_root_.Rime.BoundSessions.Model.both (code w))

/-- On each face that Steady covers, a run of this game has the law of the run of the lifted adversary in the game with
bound sessions. -/
def Tie : Prop := ∀ (ρ : Row) (W : World ρ.n) (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)) (x : Tests) (α : Type)
  (last : α → Model.State ρ W → Prog Φ.Z Φ.V Bool) (A : Player Φ α), Φ.Steady →
  (Game.on Φ.ν (opening.via Φ.text) (host x Φ) fun f s => last f s.base).chance A =
    (Game.on Φ.ν (setup.via Φ.text) (Model.host x Φ) last).chance (lifted A)
/-- An adversary wins as often as the lifted adversary wins the game with bound sessions. -/
def Equal : Prop := ∀ (ρ : Row) (W : World ρ.n), Faces fun Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W) => ∀ x k least weak A,
  chance x Φ k least weak A = Model.chance x Φ k least weak (lifted A) ∧
  printed x Φ k least weak A = Model.printed x Φ k least weak (lifted A)
/-- Gains, moves and calls do not grow under the lift. -/
def Passes : Prop := ∀ (ρ : Row) (W : World ρ.n) (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)) (α : Type) (A : Player Φ α),
  (∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (lifted A)) ∧
  (∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (lifted A) N) ∧
  ∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft (lifted A i) q

/-- The frame of the bounds, for the adversaries and gains that meet P. The right sides are read at the lifted adversary. -/
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  EachMasked fun ρ W C' ld y => ∀ (x : Tests) (k : Counts) weak (v : Gains) N, x.Ok ρ → k.Under W →
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance x (_root_.Rime.BoundSessions.Model.typed _) k False weak A ≤ onTyped C' ld y weak (lifted A) v N) ∧
    ∀ w, Wired w → (∀ whole A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance x (_root_.Rime.BoundSessions.Model.bytes (code w) whole) k False weak A ≤ onBytes C' ld y weak (lifted A) v N) ∧
    ∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance x (_root_.Rime.BoundSessions.Model.both (code w)) k False weak A ≤ onBoth C' ld y weak (lifted A) v N ∧
      chance x (_root_.Rime.BoundSessions.Model.both (code w)) k True weak A ≤ onFewest C' ld y weak (lifted A) v N
def Bound : Prop := Each fun o A v => Pos v ∧ v.Bounds o A
def Counted : Prop := Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
def Quantum : Prop := Each fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
/-- The bound for the win that counts the adversary's hash calls itself, on both functions. -/
def Printed : Prop := EachMasked fun ρ W C' ld y => ∀ (x : Tests) (k : Counts) weak N, x.Ok ρ → k.Under W → ∀ w, Wired w →
  ∀ A d, Sends Sum.isLeft A N →
  printed x (_root_.Rime.BoundSessions.Model.both (code w)) k True weak A ≤ onFewest C' ld y weak (capped k d (lifted A)) (Gains.counted k.qH) N
/-- The game answers an oracle call by one call of a random oracle, with no draw and no change of state. -/
def Host : Prop := ∀ (ρ : Row) (W : World ρ.n), Faces fun Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W) => ∀ x k least weak o, ∃ (z : Φ.Z) (m : Φ.V z → Φ.Rep o),
  ∀ s, (game x Φ k least weak).host (.inl o) s = .ask (.inr z) fun r => .ret (m r, s)
abbrev Foe (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)) := _root_.Quantum.Attacker (Keys ρ W) (Φ.O ⊕ Move ρ W) (Replies Φ) (Output ρ W)
/-- The layer lift runs the adversary once, with each call and move answered by a host from a state, and ends by fin. The
host is pointwise on oracle calls: it answers one by at most one oracle call below, draws nothing for it and keeps its
state. The layer makes of a quantum adversary F the adversary of the game with bound sessions whose tree is F's tree
under the same host (Hosted.tree), with F's registers, first vector, acts and counts. If F writes each answer by a
code, so does the new adversary. -/
def Lifts : Prop := ∀ (ρ : Row) (W : World ρ.n) (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)), ∃ (σ : Type) (s₀ : σ)
    (host : (x : Φ.O ⊕ Move ρ W) → σ → Prog (Φ.O ⊕ Model.Move ρ W) (Model.Replies Φ) (Replies Φ x × σ))
    (fin : Output ρ W → σ → Prog (Φ.O ⊕ Model.Move ρ W) (Model.Replies Φ) (Output ρ W)),
  (∀ (A : Player Φ (Output ρ W)) i, lifted A i = (A i).serve host s₀ >>= fun r => fin r.1 r.2) ∧
  Law.Pointwise Sum.isLeft Sum.isLeft 1 host ∧ ∀ (F : Foe Φ) q d h, F.Caps Sum.isLeft 1 q d h →
    let F' : QuantumAdversary Φ := ⟨F.S, F.start, fun i => Model.Hosted.tree host fin (F.tree i) s₀⟩
    F'.shadow = lifted F.shadow ∧ F'.Caps Sum.isLeft 1 q d h ∧ ∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) →
      F.Usual Sum.isLeft enc q d h → F'.Usual Sum.isLeft enc' q d h
/-- The claims together. -/
def Claims : Prop := Tie ∧ Equal ∧ Passes ∧ Records ∧ Bound ∧ Counted ∧ Quantum ∧ Printed ∧ Host ∧ Lifts
end Rime.BoundSessions.Model.Flags
