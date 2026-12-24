import MoulinMajority.Statement
import MoulinMajority.Model.Check
import MoulinMajority.Live.Reach.Main
import MoulinMajority.Proof.Programs.All
import Common.Hops.Witness.Attackers
/-! # The premises of the main claims hold together -/
noncomputable section
namespace MoulinMajority.Witness.Premises
open Common Finset

/-- It starts a key generation at party j, calls H once and names a forgery. -/
def caller {G : Setup} (j : Party G) : Adversary G Win := fun _ =>
  .ask (.start j (.keygen 0)) fun _ => .ask (.online (.ora (.h []))) fun _ => .ret (.forged 0 [] ⟨[], 0, fun _ => false⟩)
/-- At 17 of 25 with 8 corrupt parties and 2^64 batches, an adversary that moves and calls H meets Classical at 2^128 calls and 2^90 moves, and
an attacker that needs one slot meets the premises of the quantum claims. -/
def Met : Prop := ∃ (G : Setup) (j : Party G) (B : Quantum.Attacker Unit (Move G) Move.Reply Win), G.n = 25 ∧ G.threshold 0 = 17 ∧
  #(G.members 0 ∩ G.corrupt) = 8 ∧ G.maxBatches = 2 ^ 64 ∧ Classical G (caller j) (2 ^ 128) (2 ^ 90) ∧
  B.Caps Move.isOra 1 1 1 1 ∧ ¬ B.Caps Move.isOra 1 0 1 1 ∧ Common.Sends Move.isOra B.shadow (2 ^ 90)
/-- For each plain task, all values, relations and coins, the true sums of the check exist. -/
def SumsExist : Prop := ∀ (G : Setup) (t : Task G), G.Ok → t.Ok → t.slots = 0 → ∀ v l r₀ r₁, ∃ τ₂ τ₄, Check.TrueSums t.plan v l r₀ τ₂ r₁ τ₄

theorem met : Met := by
  obtain ⟨G, ok, -, -, sz, n, b, -, t, e, -⟩ := Live.Main.room_at_caps
  let j : Party G := ⟨0, by omega⟩
  have c (i) : Law.Calls Move.isOra (caller j i) 1 := ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have s : Common.Sends Move.isOra (caller j) (2 ^ 90) := fun _ => ⟨Nat.one_le_two_pow, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩
  obtain ⟨B, x, -, y, z⟩ := Hop.Witness.slot _ _ _ _ Move.isOra (caller j) 1 (.online (.ora (.h []))) rfl c
  exact ⟨G, j, B, n, t, e, b, ⟨ok, ⟨sz.1, sz.2.1, sz.2.2.1, le_rfl⟩, Nat.pow_le_pow_right two_pos (by norm_num),
    fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.one_le_two_pow, fun _ => trivial⟩⟩, s⟩, x, y ⟨()⟩ 1 1, z _ s⟩
theorem sums_exist : SumsExist := fun G t ok ht h v l r₀ r₁ => by
  have k := (planned G ok t ht h).sized.2.2.2
  refine ⟨fun m => t.plan.field2 v l r₀ m, fun m => t.plan.field4 v l r₀ (fun m => t.plan.field2 v l r₀ m) r₁ m, fun m u => ?_, fun m u => ?_⟩ <;>
    exact dif_pos (show m < 6400 by omega)
end MoulinMajority.Witness.Premises
