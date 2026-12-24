import MoulinHelped.Witness.Controls.RunShowBlindVal
open Common.Hop Shared.Gauss Moulin
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open scoped ENNReal

def Lk {α : Type} (f : StateT (U1 G3).σ PMF α) : Prop :=
  ∀ o : Option Fp, ∀ y ∈ (f ((o, true) : (U1 G3).σ)).support, y.2.2 = true

theorem lk_pure {α : Type} (a : α) : Lk (pure a : StateT (U1 G3).σ PMF α) := by
  intro o y hy
  change y ∈ (PMF.pure (a, ((o, true) : (U1 G3).σ))).support at hy
  erw [PMF.mem_support_pure_iff] at hy
  rw [hy]

theorem lk_bind {α β : Type} {f : StateT (U1 G3).σ PMF α} {k : α → StateT (U1 G3).σ PMF β} (hf : Lk f)
    (hk : ∀ a, Lk (k a)) : Lk (f >>= k) := by
  intro o y hy
  change y ∈ ((f ((o, true) : (U1 G3).σ)).bind fun z => k z.1 z.2).support at hy
  rw [PMF.mem_support_bind_iff] at hy
  obtain ⟨z, hz, hy⟩ := hy
  have h2 : z.2 = ((z.2.1, true) : (U1 G3).σ) := Prod.ext rfl (hf o z hz)
  rw [h2] at hy
  exact hk z.1 z.2.1 y hy

theorem lk_map {α β : Type} {f : StateT (U1 G3).σ PMF α} (g : α → β) (hf : Lk f) : Lk (g <$> f) := by
  rw [show g <$> f = f >>= fun a => pure (g a) from (bind_pure_comp g f).symm]
  exact lk_bind hf fun a => lk_pure _

theorem lk_pick {β : Type} (q : PMF β) : Lk ((U1 G3).pick q) := by
  intro o y hy
  change y ∈ (q.map (·, ((o, true) : (U1 G3).σ))).support at hy
  rw [PMF.support_map] at hy
  obtain ⟨x, -, rfl⟩ := hy; rfl

theorem lk_lose {β : Type} (x : β) : Lk (fun s => PMF.pure (x, (U1 G3).lose s) : StateT (U1 G3).σ PMF β) := by
  intro o y hy
  change y ∈ (PMF.pure (x, ((o, true) : (U1 G3).σ))).support at hy
  erw [PMF.mem_support_pure_iff] at hy
  rw [hy]

theorem lk_enter (T : Table G3) (δ : Party G3 → ℕ → Pair) (e : Entry G3) : Lk ((redrawnMode T δ).enter e) := by
  intro o y hy
  change y ∈ ((U1 G3).enter e ((o, true) : (U1 G3).σ)).support at hy
  simp only [U1] at hy
  erw [PMF.mem_support_pure_iff] at hy
  rw [hy]

theorem lk_first (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3) (a : PrepRun G3) (κ : PrepResult G3) :
    Lk ((redrawnMode T δ).firstCommit w a κ) := by
  simp only [redrawnMode, fixedMode, fixDith, Mode.fixT, mode']
  split_ifs
  · exact lk_lose _
  · exact lk_pick _
  · exact lk_pure _

theorem lk_table (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3) : Lk ((redrawnMode T δ).table w) := by
  simp only [redrawnMode, fixedMode, fixDith, Mode.fixT, mode']
  split_ifs
  all_goals first | exact lk_pure _ | exact lk_pick _

theorem lk_dith (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3) (a : PrepRun G3) :
    Lk ((redrawnMode T δ).dither w a) := by
  simp only [redrawnMode, fixedMode, fixDith, Mode.fixT, mode']
  split_ifs
  all_goals first | exact lk_pure _ | exact lk_pick _

theorem lk_after (T : Table G3) (δ : Party G3 → ℕ → Pair) (x : OnlineMove G3) : Lk ((redrawnMode T δ).online x) := by
  cases x with
  | ora z => exact lk_pick _
  | look => exact lk_pure _
  | next _ _ _ => exact lk_pure _
  | sign _ _ _ => exact lk_pure _
  | fastSign _ _ _ _ => exact lk_pure _
  | fastNext _ _ _ => exact lk_pure _
  | peek _ _ => exact lk_pure _

attribute [irreducible] Lk

theorem lk_pass (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3) (a : PrepRun G3) (κ : PrepResult G3) :
    Lk (w.commit (redrawnMode T δ) a κ) := by
  rcases hr : a.transcript.sid with _ | I
  · rw [pass_none (h := hr)]; exact lk_pure _
  · rw [pass_eq (h := hr)]
    refine lk_bind ?_ fun w' => lk_map _ (lk_enter T δ _)
    unfold World.firstAt
    split_ifs
    · exact lk_pure _
    · exact lk_map _ (lk_first T δ w a κ)

theorem lk_settle (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3) (c : ℕ) (a : PrepRun G3)
    (f : PreCommit G3 (PrepResult G3)) : Lk (w.settle (redrawnMode T δ) c a f) := by
  cases f with
  | send s k => rw [settle_fly]; exact lk_pure _
  | fail => rw [settle_fail]; exact lk_pure _
  | done κ => rw [settle_done]; exact lk_pass T δ _ _ κ
  | ask x k => exact x.elim

theorem lk_answer (mem : Member) (lock : Bool) (T : Table G3) (δ : Party G3 → ℕ → Pair) (x : Move G3) (w : World G3) :
    Lk (answerC mem lock Task.plan (redrawnMode T δ) x w) := by
  cases x with
  | online y => exact lk_map _ (lk_after T δ y)
  | look => exact lk_pure _
  | abort c =>
    simp only [answerC]
    split <;> exact lk_pure _
  | start j t =>
    simp only [answerC]
    refine lk_bind (lk_pure _) fun tk => ?_
    split_ifs
    · exact lk_settle T δ _ _ _ _
    · exact lk_pure _
  | reply c r q =>
    simp only [answerC]
    repeat' split
    all_goals repeat' (first
      | exact lk_pure _
      | exact lk_settle T δ _ _ _ _
      | refine lk_bind ?_ fun _ => ?_
      | exact lk_dith T δ _ _
      | exact lk_table T δ _
      | exact lk_map _ (lk_table T δ _)
      | split)

theorem valR_lost' (mem : Member) (lock : Bool) (T : Table G3) (δ : Party G3 → ℕ → Pair) (A : Prog (Move G3) Move.Reply Fp) :
    ∀ (w : World G3) (o : Option Fp), valR mem lock T δ A (w, ((o, true) : (U1 G3).σ)) = 0 := by
  induction A with
  | ret a => intro w o; simp [valR, pay1]
  | draw q k ih =>
    intro w o
    simp only [valR] at ih ⊢
    rw [val_draw]
    simp only [ih]
    exact Tool.Hyb.avg_const _ _
  | ask x k ih =>
    intro w o
    simp only [valR] at ih ⊢
    rw [val_ask]
    refine (avg_congr_supp _ _ (fun _ => 0) fun r hr => ?_).trans (Tool.Hyb.avg_const _ _)
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    have h := lk_answer mem lock T δ x w
    unfold Lk at h
    have h2 := h o z hz
    show Hop.val _ _ (k z.1.1) (z.1.2, z.2) = 0
    rw [show z.2 = ((z.2.1, true) : (U1 G3).σ) from Prod.ext rfl h2]
    exact ih z.1.1 z.1.2 z.2.1
end MoulinHelped.Ablation.Game
