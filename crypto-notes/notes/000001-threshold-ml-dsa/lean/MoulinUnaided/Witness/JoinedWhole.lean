import MoulinUnaided.Statement.JoinedWhole
import MoulinUnaided.Witness.EngineWire
/-! # The premises with real pads and calls for one part can be met -/
noncomputable section
namespace MoulinUnaided.JoinedWhole.Witness
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Joined

/-- An adversary that lists nonces to a run, calls `G` once for one element of a matrix and returns `φ`. -/
def probe {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {Γ : EngineWire.Suite (Z.setup C R)} {Φ : EngineWire.Wider Γ} {L} (f : Functions)
    (φ : Forgery τ) : Adversary (Real (joined Q Φ L n) (suite f)) (Forgery τ) := fun _ =>
  .ask (.ideal none (.inl (.engine (.inl (.begin 0 fun _ => .inl 0))))) fun _ =>
    .ask (.ideal none (.inl (.engine (.inr ⟨.inr 0, (0, 0, 0)⟩)))) fun _ => .ret φ
/-- **The premises of `Secure` can be met**, with a corrupt party in each committee and tags of 256 bits. Each function for tags and
ciphertexts has an extension to pads, here the zero pad, which shows only that the type is not empty. -/
def Meets : Prop := (∀ (G : Engine.Setup) (Γ : EngineWire.Suite G), Nonempty (EngineWire.Wider Γ)) ∧
  ∃ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (Γ : EngineWire.Suite (Z.setup C R)),
  (0 < Z.n ∧ ∀ j, ∃ i, Z.home i = Z.home j ∧ Z.card i ∈ C) ∧ Z.Ok C ∧
  Q.names = 1 ∧ IdealSigner.Range Q.signer 2 ∧ Fintype.card Γ.Tag = 2 ^ 256 ∧ ∀ Φ L n f φ,
    let A := probe (Q := Q) (Γ := Γ) (Φ := Φ) (L := L) (n := n) f φ
    Bounded f A 1 1 ∧ (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => true) false fun _ => false) 0) ∧
      ∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => false) true fun _ => true) 2
theorem meets : Meets := by
  refine ⟨fun G Γ => ⟨⟨fun k x => (x.elim (Γ.F k) fun _ => (default, 0), 0), fun _ _ => rfl⟩⟩,
    ⟨1, 1, 1, 1⟩, Joined.Witness.two, {1}, 1, ⟨Fin 32 → Fin 256, Fin 32 → Fin 256, Fin 512 → ZMod 2,
    .ofBijective _ EngineWire.Witness.digits_bijective, 0, fun _ _ => default⟩, by decide, Joined.Witness.fits, rfl,
    ⟨by decide, by decide, by norm_num, by norm_num⟩, ?_, fun Φ L n f φ => ⟨⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, le_rfl⟩,
      fun _ => ?_, fun _ => ?_⟩⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (256 : ℕ) ^ 32 = (2 ^ 8) ^ 32 from rfl, ← pow_mul]
  · exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩
  · exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · exact ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · exact ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
end MoulinUnaided.JoinedWhole.Witness
