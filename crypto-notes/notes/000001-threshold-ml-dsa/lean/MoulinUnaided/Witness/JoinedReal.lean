import MoulinUnaided.Statement.JoinedReal
import MoulinUnaided.Witness.EngineWire
/-! # The premises on real messages in all rounds can be met -/
noncomputable section
namespace MoulinUnaided.JoinedReal.Witness
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Joined

/-- An adversary that lists nonces to a run, calls `G` once and returns `φ`. -/
def probe {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {Γ : EngineWire.Suite (Z.setup C R)} {L} (f : Functions) (φ : Forgery τ) :
    Adversary (Real (joined Q Γ L n) (suite f)) (Forgery τ) := fun _ =>
  .ask (.ideal none (.inl (.engine (.begin 0 fun _ => .inl 0)))) fun _ => .ask (.ideal none (.inl (.engine (.G (.crs 0))))) fun _ => .ret φ
/-- **The premises of `Secure` can be met**, with a corrupt party in each committee and tags of 256 bits, whatever the adversary returns. -/
def Meets : Prop := ∃ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (Γ : EngineWire.Suite (Z.setup C R)),
  (0 < Z.n ∧ ∀ j, ∃ i, Z.home i = Z.home j ∧ Z.card i ∈ C) ∧ Z.Ok C ∧
  Q.names = 1 ∧ IdealSigner.Range Q.signer 2 ∧ Fintype.card Γ.Tag = 2 ^ 256 ∧ ∀ L n f φ, let A := probe (Q := Q) (Γ := Γ) (L := L) (n := n) f φ
    Bounded f A 1 1 ∧ (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => true) false fun _ => false) 0) ∧
      ∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => false) true fun _ => true) 2
theorem meets : Meets := by
  refine ⟨⟨1, 1, 1, 1⟩, Joined.Witness.two, {1}, 1, ⟨Fin 32 → Fin 256, Fin 32 → Fin 256, Fin 512 → ZMod 2,
    .ofBijective _ EngineWire.Witness.digits_bijective, 0, fun _ _ => default⟩, by decide, Joined.Witness.fits, rfl,
    ⟨by decide, by decide, by norm_num, by norm_num⟩, ?_, fun L n f φ => ⟨⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, le_rfl⟩,
      fun _ => ?_, fun _ => ?_⟩⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (256 : ℕ) ^ 32 = (2 ^ 8) ^ 32 from rfl, ← pow_mul]
  · exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩
  · exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · exact ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · exact ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
end MoulinUnaided.JoinedReal.Witness
