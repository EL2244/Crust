import Refine.AllLive.Statement.Game
import AllLive.Statement.Quantum
/-! # The game on the code, with quantum calls of the oracles

The adversary calls the oracles in superposition, and its moves are classical. Its chance is that of its shadow. The front
around it is again such an adversary. It passes the quantum calls on, and its own calls are classical. The adversary does not
call the hash of a dealing, in superposition or not, and no claim prices such calls in this game. -/
noncomputable section
namespace AllLive.Tie
open Common
open AllLive (Ora Figures rows)
variable {Y : Setup}

abbrev QuantumPlayer (Y : Setup) :=
  Quantum.Attacker (Y.r.Party → Option Bytes) (Ora Y.r Y.φ.kem ⊕ Move Y) (Replies Y) (Bytes × Bytes × Bytes)
/-- The quantum adversary of the model's game that the front makes of one against the code. -/
def fronted (A : QuantumPlayer Y) : AllLive.QuantumAdversary Y.G :=
  ⟨A.S, A.start, fun ek => (A.tree fun i => (ek i).map bs).serve (front ek)
    (fun o _ => pure (o.1, o.2.1, Fips204.decodeSig o.2.2)) ⟨false, none, fun _ => false, [], []⟩⟩
/-- **The model's quantum bound holds for the inner calls.** The adversary makes q calls in superposition in d layers, and on each
branch of its measurements h classical calls and M moves at most. The front around it makes the same quantum calls, h + N M
classical calls and M requests, and the chance against the code is at most the model's quantum bound at the front. No
theorem shows that this bound is under 1, at any row. -/
def SecureQuantum : Prop := ∀ (Y : Setup) (K : Calls Y) (A : QuantumPlayer Y) (S : Finset Y.r.Party) (α : ℝ)
  (F : Figures Y.r Y.Cᶜ.card α) (q d h M : ℕ), Y.r ∈ rows → Y.C.card < Y.r.T → Disjoint S Y.C → S.card = Y.r.h → 2 ≤ α →
  0 < Y.r.π → 1 ≤ Y.qs → A.Caps Sum.isLeft 1 q d h → A.Meets (!·.isLeft) (fun _ => True) q d M →
  (fronted A).Caps Sum.isLeft 1 q d (h + Y.r.N * M) ∧ Sends Sum.isLeft (fronted A).shadow M ∧
  chance K A.shadow ≤ AllLive.rooted Y.G S (fronted A).shadow (.quantum q d (h + Y.r.N * M)) M F
end AllLive.Tie
