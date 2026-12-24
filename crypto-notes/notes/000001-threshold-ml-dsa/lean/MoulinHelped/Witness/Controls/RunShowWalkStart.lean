import MoulinHelped.Witness.Controls.GamePass
import MoulinHelped.Witness.Controls.RunShowWalkDet
import MoulinHelped.Witness.Controls.RunShowWalkSteps
open Common.Hop MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem memberC_first (lock fit pad : Bool) (P : Plan) (t : Task G3) (i : Party G3) :
    ∃ k, memberC lock fit pad P t i = .send {} k := ⟨_, rfl⟩

theorem copy_takes (T : Table G3) (δ : Party G3 → ℕ → Pair) (t : Task G3) (j : Party G3) (s : (U1 G3).σ) :
    (copyMode T δ).takes t j s = PMF.pure (true, s) := rfl

theorem t3_old : t3.parties = univ := rfl
theorem t3_min : (t3.parties \ G3.corrupt).min = some s0 := by
  rw [t3_old, show G3.corrupt = ∅ from rfl, sdiff_empty]
  exact le_antisymm (Finset.min_le (mem_univ s0))
    (Finset.le_min fun b _ => WithTop.coe_le_coe.2 (Fin.le_iff_val_le_val.2 (Nat.zero_le _)))
theorem t3_not_leads1 : ¬ t3.IsLeader s1' := fun h => by
  have := h.symm.trans t3_min
  exact absurd (Option.some.inj this) (by decide)
theorem t3_not_leads2 : ¬ t3.IsLeader s2 := fun h => by
  have := h.symm.trans t3_min
  exact absurd (Option.some.inj this) (by decide)

def kOf (mem : Member) (j : Party G3) : Broadcast G3 → (Party G3 → Vals) → PreCommit G3 (PrepResult G3) :=
  match mem (Task.plan t3) t3 j with | .send _ k => k | _ => fun _ _ => .fail
def w3 (mem : Member) : World G3 :=
  ⟨[fresh t3 s0 (kOf mem s0), fresh t3 s1' (kOf mem s1'), fresh t3 s2 (kOf mem s2)], [], [], []⟩

theorem kOf_eq {mem : Member} {j : Party G3} {k : Broadcast G3 → (Party G3 → Vals) → PreCommit G3 (PrepResult G3)}
    (h : mem (Task.plan t3) t3 j = .send {} k) : mem (Task.plan t3) t3 j = .send {} (kOf mem j) := by
  rw [h]; simp only [kOf, h]

theorem val_starts (mem : Member) (lock : Bool) (T : Table G3) (δ : Party G3 → ℕ → Pair) {α : Type}
    (fin : Moulin.Fp → World G3 × (U1 G3).σ → ℝ≥0∞) (s : (U1 G3).σ)
    (hm : ∀ j, ∃ k, mem (Task.plan t3) t3 j = .send {} k) :
    Hop.val (stepC mem lock Task.plan (copyMode T δ)) fin A2 (World.empty, s) =
      Hop.val (stepC mem lock Task.plan (copyMode T δ)) fin (walkRounds 31 0 ![{}, {}, {}]) (w3 mem, s) := by
  have hk (j : Party G3) : mem (Task.plan t3) t3 j = .send {} (kOf mem j) := kOf_eq (hm j).choose_spec
  have hj (j : Party G3) : j ∈ (t3.parties ∪ t3.receivers) \ G3.corrupt := by simp [t3_old, show G3.corrupt = ∅ from rfl]
  unfold A2
  rw [val_ask, walk_start_eq mem lock Task.plan (mode' Task.plan (U1 G3) false (·.redraw Task.plan) 0) T δ World.empty s s0 t3 t3_ok (hj s0)
    (show 0 < 3 by norm_num) (copy_takes T δ t3 s0 s) (fun _ => (Nat.one_pos : 0 < 1)) (hk s0), avg_pmf_pure]
  dsimp only
  rw [val_ask, walk_start_eq mem lock Task.plan (mode' Task.plan (U1 G3) false (·.redraw Task.plan) 0) T δ ({ World.empty with runs := World.empty.runs ++ [fresh t3 s0 (kOf mem s0)] } : World G3) s s1' t3 t3_ok (hj s1')
    (show 1 < 3 by norm_num) (copy_takes T δ t3 s1' s) (fun h => absurd h t3_not_leads1) (hk s1'), avg_pmf_pure]
  dsimp only
  rw [val_ask, walk_start_eq mem lock Task.plan (mode' Task.plan (U1 G3) false (·.redraw Task.plan) 0) T δ ({ ({ World.empty with runs := World.empty.runs ++ [fresh t3 s0 (kOf mem s0)] } : World G3) with runs := ({ World.empty with runs := World.empty.runs ++ [fresh t3 s0 (kOf mem s0)] } : World G3).runs ++ [fresh t3 s1' (kOf mem s1')] } : World G3) s s2 t3 t3_ok (hj s2)
    (show 2 < 3 by norm_num) (copy_takes T δ t3 s2 s) (fun h => absurd h t3_not_leads2) (hk s2), avg_pmf_pure]
  rfl
end MoulinHelped.Ablation.Game
