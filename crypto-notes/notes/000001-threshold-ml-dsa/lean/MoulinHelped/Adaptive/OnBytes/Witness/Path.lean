import MoulinHelped.Adaptive.OnBytes.Statement
/-! # Paths of the game on bytes with falls

A table is a fixed choice of all answers of the oracles. A path is a list of moves at one table, where each reply and next state is a possible outcome.
Paths choose the table, the draws and the moves, so they bound no chance from below. -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing)
variable {G : Setup}

/-- The game, with no verdict. -/
abbrev Γ (k : Kit G) : Game (Party G → Bytes) (ByteMove.Reply (G := G)) Unit := onBytes k fun _ _ => pure true
/-- A state: the wire, the steps, the safe and ML-KEM. -/
abbrev St (k : Kit G) := (Γ k).σ
abbrev Tab (k : Kit G) := (z : (Γ k).Z) → (Γ k).V z
abbrev St.wire {k : Kit G} (s : St k) : Wires G := s.1.1
abbrev St.steps {k : Kit G} (s : St k) : Stand G := s.1.2.2
abbrev St.safe {k : Kit G} (s : St k) : Safe G := s.2.1
abbrev St.ring {k : Kit G} (s : St k) : Ring G := s.2.2
/-- Each value of the table is a possible answer. -/
def Fair (k : Kit G) (g : Tab k) : Prop := ∀ z, g z ∈ ((Γ k).ν z).support
/-- At the table g the move x can lead from s to s' with the reply r. -/
def Answers (k : Kit G) (g : Tab k) (s : St k) (x : ByteMove G) (r : x.Reply) (s' : St k) : Prop :=
  (r, s') ∈ (fixed g (raise ((Γ k).host x s))).support
inductive Path (k : Kit G) (g : Tab k) : St k → List (Σ x : ByteMove G, x.Reply) → St k → Prop
  | nil (s : St k) : Path k g s [] s
  | cons (s : St k) (x : ByteMove G) (r : x.Reply) (s' : St k) (l : List (Σ x : ByteMove G, x.Reply)) (s'' : St k) :
      Answers k g s x r s' → Path k g s' l s'' → Path k g s (⟨x, r⟩ :: l) s''
/-- A path leads to s from a first state with the host keys pk. -/
def Reached (k : Kit G) (g : Tab k) (pk : Party G → Bytes) (s : St k) : Prop :=
  ∃ s₀ l, (pk, s₀) ∈ (fixed g (raise ((Γ k).first ()))).support ∧ Path k g s₀ l s
/-- The same by at most n moves. -/
def ReachedIn (k : Kit G) (g : Tab k) (pk : Party G → Bytes) (n : ℕ) (s : St k) : Prop :=
  ∃ s₀ l, (pk, s₀) ∈ (fixed g (raise ((Γ k).first ()))).support ∧ Path k g s₀ l s ∧ l.length ≤ n
/-- The part of the table that answers H, ExpandA and the tie weights. -/
def oraTab (k : Kit G) (g : Tab k) : (z : Box.Ora) → z.Ans := fun z => g (.inl (.inr (.inr z)))
end MoulinHelped.Adaptive.OnBytes.Witness
