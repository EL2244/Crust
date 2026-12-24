import MoulinHelped.Witness.Bytes.PartBase
import MoulinHelped.Witness.OnBytes.RunIdealWave
open MoulinMajority
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Witness (small small_ok mem_small_C)
open Common.Hop (fixed_bind fixed_pure fixed_map)

def repOf (key : KeyInfo) : Report := ⟨[], [], key.rho, key.t, []⟩
def stOf (key : KeyInfo) (tags : List (Tag G₁)) (waves : List (ℕ × Transcript G₁ × Bytes × Bytes)) : State G₁ :=
  ⟨[], tags, [(j₁, key, 0)], [], waves, 0, {}⟩
def heldOf (key : KeyInfo) (op : List (Party G₁ × Bytes)) : Hosts G₁ :=
  { pk := fun _ => [], committees := [(0, [])], disk := [(j₁, repOf key)], opened := op }
theorem filedOf (key : KeyInfo) tags waves op : ¬ SharesMisfiled (heldOf key op) (stOf key tags waves) := by
  simp only [SharesMisfiled, not_not]
  refine ⟨by simp [stOf], by simp [heldOf, stOf], fun e he => ⟨key.keyNo, ?_⟩⟩
  simp only [heldOf, List.mem_singleton] at he
  subst he
  exact ⟨by simp [heldOf], by simp [heldOf, repOf]; rfl, (j₁, key, 0), by simp [stOf], rfl, rfl, rfl, rfl⟩
theorem fixed_or (g : Oracles) (p q : X Bool) {a b : Bool} (hp : fixed g p = PMF.pure a) (hq : fixed g q = PMF.pure b) :
    fixed g ((· || ·) <$> p <*> q) = PMF.pure (a || b) := by
  rw [seq_eq_bind_map, fixed_bind, fixed_map, hp, PMF.pure_map, PMF.pure_bind, fixed_map, hq, PMF.pure_map]
theorem unapproved_eq {G : Setup} (g : Oracles) (o : LayerOutput G (ℕ × Bytes × Sig)) (s : State G) (y : Party G × KeyInfo × Vals)
    (e : s.stored[o.1.1]? = some y) : fixed g (unapproved o s) = PMF.pure (decide (Verifies g (y.2.1.pk (g (.a y.2.1.rho)))
      o.1.2.1 o.1.2.2 ∧ ∀ w ∈ s.sessions, w.1 = y.2.1.keyNo → w.2.2.1 = o.1.2.1 → ∃ j ∈ w.2.1.task.signers \ G.corrupt, (j, o.1.2.1) ∉ o.2.2.opened)) := by
  simp only [unapproved, e, Option.elim]
  rw [fixed_call (.a _), fixed_verify]
  rfl
theorem verdict_eq {G : Setup} (g : Oracles) (s : State G) (no : ℕ) (m : Bytes) (σ : Sig) (y : Party G × KeyInfo × Vals)
    (e : s.stored[no]? = some y) : fixed g (adversaryWins false (.forged no m σ) s) = PMF.pure (decide (Verifies g
      (y.2.1.pk (g (.a y.2.1.rho))) m σ ∧ ∀ w ∈ s.sessions, w.1 = y.2.1.keyNo → s.Signed w.2.1 → w.2.2.1 ≠ m)) := by
  simp only [adversaryWins, e, Option.elim]
  rw [fixed_call (.a _), fixed_verify]
  rfl
abbrev flat₀ (g : Oracles) : Oracles := ByteMove.Run.Ideal.flat g
abbrev σ₀ : Sig := ByteMove.Run.Ideal.σ₀
theorem verifies₀ (g : Oracles) (p : PK) (m : Bytes) : Verifies (flat₀ g) p m σ₀ := by
  have h0 (y) : flat₀ g (.h y) = (0 : Out) := rfl
  unfold Verifies; simp only [h0]; simp only [σ₀, ByteMove.Run.Ideal.σ₀, and_true]; simp [size, centred]
end MoulinHelped.OnBytes.Witness
