import MoulinHelped.Witness.Controls.RunShowBlindGood
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open scoped ENNReal

theorem good_pick {β : Type} (q : PMF β) : Good ((U1 G3).pick q) := by
  refine ⟨fun v b => ?_, fun b y hy => ?_⟩
  · show q.map _ = (q.map _).map _
    rw [PMF.map_comp]; rfl
  · change y ∈ (q.map (·, ((some 0, b) : (U1 G3).σ))).support at hy
    rw [PMF.support_map] at hy
    obtain ⟨x, -, rfl⟩ := hy; exact ⟨rfl, id⟩

theorem good_lose {β : Type} (x : β) : Good (fun s => PMF.pure (x, (U1 G3).lose s) : StateT (U1 G3).σ PMF β) := by
  refine ⟨fun v b => ?_, fun b y hy => ?_⟩
  · show PMF.pure _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map]; rfl
  · change y ∈ (PMF.pure (x, ((some 0, true) : (U1 G3).σ))).support at hy
    erw [PMF.mem_support_pure_iff] at hy
    subst hy; exact ⟨rfl, fun _ => rfl⟩

theorem good_enter (T : Table G3) (δ : Party G3 → ℕ → Pair) (e : Entry G3) : Good ((redrawnMode T δ).enter e) := by
  refine ⟨fun v b => ?_, fun b y hy => ?_⟩
  · change (U1 G3).enter e ((some v, b) : (U1 G3).σ) = PMF.map (setV v) ((U1 G3).enter e ((some 0, b) : (U1 G3).σ))
    rw [U1_enter_some e v b, U1_enter_some e 0 b, PMF.pure_map]
  · change y ∈ ((U1 G3).enter e ((some 0, b) : (U1 G3).σ)).support at hy
    rw [U1_enter_some e 0 b] at hy
    erw [PMF.mem_support_pure_iff] at hy
    subst hy; exact ⟨rfl, id⟩

theorem good_first (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3) (a : PrepRun G3) (κ : PrepResult G3) :
    Good ((redrawnMode T δ).firstCommit w a κ) := by
  simp only [redrawnMode, fixedMode, fixDith, Mode.fixT, mode']
  split_ifs
  · exact good_lose _
  · exact good_pick _
  · exact good_pure _

theorem good_table (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3) : Good ((redrawnMode T δ).table w) := by
  simp only [redrawnMode, fixedMode, fixDith, Mode.fixT, mode']
  split_ifs
  all_goals first | exact good_pure _ | exact good_pick _

theorem good_dith (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3) (a : PrepRun G3) :
    Good ((redrawnMode T δ).dither w a) := by
  simp only [redrawnMode, fixedMode, fixDith, Mode.fixT, mode']
  split_ifs
  all_goals first | exact good_pure _ | exact good_pick _

theorem good_takes (T : Table G3) (δ : Party G3 → ℕ → Pair) (t : Task G3) (j : Party G3) :
    Good ((redrawnMode T δ).takes t j) := good_pure _

theorem good_after (T : Table G3) (δ : Party G3 → ℕ → Pair) (x : OnlineMove G3) : Good ((redrawnMode T δ).online x) := by
  cases x with
  | ora z => exact good_pick _
  | look => exact good_pure _
  | next _ _ _ => exact good_pure _
  | sign _ _ _ => exact good_pure _
  | fastSign _ _ _ _ => exact good_pure _
  | fastNext _ _ _ => exact good_pure _
  | peek _ _ => exact good_pure _
theorem good_pass (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3) (a : PrepRun G3) (κ : PrepResult G3) :
    Good (w.commit (redrawnMode T δ) a κ) := by
  rcases hr : a.transcript.sid with _ | I
  · rw [pass_none (h := hr)]; exact good_pure _
  · rw [pass_eq (h := hr)]
    refine good_bind ?_ fun w' => good_map _ (good_enter T δ _)
    unfold World.firstAt
    split_ifs
    · exact good_pure _
    · exact good_map _ (good_first T δ w a κ)

theorem good_settle (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3) (c : ℕ) (a : PrepRun G3)
    (f : PreCommit G3 (PrepResult G3)) : Good (w.settle (redrawnMode T δ) c a f) := by
  cases f with
  | send s k => rw [settle_fly]; exact good_pure _
  | fail => rw [settle_fail]; exact good_pure _
  | done κ => rw [settle_done]; exact good_pass T δ _ _ κ
  | ask x k => exact x.elim

theorem good_answer (mem : Member) (lock : Bool) (T : Table G3) (δ : Party G3 → ℕ → Pair) (x : Move G3) (w : World G3) :
    Good (answerC mem lock Task.plan (redrawnMode T δ) x w) := by
  cases x with
  | online y => exact good_map _ (good_after T δ y)
  | look => exact good_pure _
  | abort c =>
    simp only [answerC]
    split <;> exact good_pure _
  | start j t =>
    simp only [answerC]
    refine good_bind (good_takes T δ t j) fun tk => ?_
    split_ifs
    · exact good_settle T δ _ _ _ _
    · exact good_pure _
  | reply c r q =>
    simp only [answerC]
    repeat' split
    all_goals repeat' (first
      | exact good_pure _
      | exact good_settle T δ _ _ _ _
      | exact good_dith T δ _ _
      | exact good_table T δ _
      | refine good_map _ ?_
      | refine good_bind ?_ fun _ => ?_
      | split)
end MoulinHelped.Ablation.Game
