import Refine.MoulinMajorityFull.Proof.LevelStop
import MoulinMajority.Model.Bytes.MixedQueries
/-! # Levels 1 and 2 for the translated coordinator, with the stop as a number

ConcreteOnCoordinator is CombinedOnCoordinator of Proof.LevelSpec, whose header holds here, with the stop replaced by
stopBound of Proof.LevelStop. It takes the gains of level 0: those for mixed quantum and classical queries against a
quantum attacker, and counted gains against a classical program. The number rests on the pace of the model, which
Main.Levels gives: after each question it asks at most 2^35 points and sends at most 128 messages before the next, and
on each path it asks at most 33 · 2^35 (n + 1)^2 points. -/
open MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
open MoulinMajority.OnBytes (Paced)
variable {G : Setup} {β : Type}

/-- The combined bound at a level, plus stopBound, holds for the translated coordinator, against quantum attackers with at
most 2^180 queries in depth 2^32 and 2^180 classical calls, and against classical programs with at most 2^180 calls.
The premises are a well-formed kit, the game's caps at M messages of the attacker with their two chances of the KEM
(failure and equal ciphertexts), words of 64 bits, and at each table an instance E that has these tables and meets
HeldLaws. The number n of batches has no cap, but at level 2 the bound passes 1 once n reaches 2^22.88. -/
def ConcreteOnCoordinator (level : ℕ) : Prop := ∀ (G : Setup) (k : Kit G) (E : Tables → MoulinMajority.Rust.Ext) (j₀ : Party G) (n M : ℕ)
    (r : Rest), k.Ok → Caps k M → System.Platform.numBits = 64 → (∀ g, (E g).toTables = g) →
    (∀ g, moulin_majority_full.ring.HeldLaws (E g)) → let C := fun g => code (X := E g) j₀
  (∀ (A : Quantum.Attacker (Party G → Bytes) (OnBytes.Play G) Play.Reply OnBytes.Aim) (q d h : ℕ), A.Caps Play.isOra 1 q d h →
    q ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h ≤ 2 ^ 180 → Common.Sends Play.isOra A.shadow M →
    BoundOn k level n C r A.shadow q d h (stopBound (Mix.mixed q d h) (2 ^ 35) (33 * 2 ^ 35) M n)) ∧
  ∀ (A : CombinedAdversary G) h, (∀ i, Law.Calls Play.isOra (A i) h) → h ≤ 2 ^ 180 → Common.Sends Play.isOra A M →
    BoundOn k level n C r A 0 0 h (stopBound (Gains.counted h) (2 ^ 35) (33 * 2 ^ 35) M n)

theorem paced_le {w w' : ℕ} (hw : w ≤ w') {P : β → ℕ → ℕ → Prop}
    (hP : ∀ a o m o' m', P a o m → o ≤ o' → m ≤ m' → P a o' m') : ∀ (p : CoordinatorProg G β) {o m : ℕ},
    Paced w p o m P → Paced w' p o m P := by
  intro p
  induction p with
  | ret a => intro o m h; exact h
  | draw d g ih => intro o m h; exact fun b hb => ih b (h b hb)
  | ask x g ih =>
    intro o m h
    rcases x with x | _ | q
    · exact ⟨h.1, h.2.1, fun y => ih y (h.2.2 y)⟩
    · exact fun y => ih y (h y)
    · exact fun a => (ih a (h a)).mono hw le_rfl hP
theorem steady_le {w w' : ℕ} (hw : w ≤ w') {p : CoordinatorProg G β} (h : OnBytes.Steady w p) : OnBytes.Steady w' p := by
  obtain ⟨o, m, h⟩ := h
  exact ⟨o, m, paced_le hw (fun _ _ _ _ _ _ _ _ => trivial) p h⟩
theorem modelPace_le {w w' c c' : ℕ} (hw : w ≤ w') (hc : c ≤ c') (h : ModelPace w c) : ModelPace w' c' := by
  intro G k n ok
  obtain ⟨h1, h2⟩ := h G k n ok
  exact ⟨steady_le hw h1, Law.calls_mono h2 (Nat.mul_le_mul_right _ hc)⟩
end Refine.MoulinMajorityFull.Level
