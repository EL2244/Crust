import MoulinHelped.Witness.Controls.RunFitKeeps
import MoulinHelped.Witness.Controls.RunFitSplit
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

def KeepsLost {α : Type} (p : Laws (U3 G3) α) : Prop := ∀ r ∈ (p true).support, r.2 = true

theorem snd_of_pure {α : Type} {x : α × Bool} {r : α × Bool} (hr : r ∈ (PMF.pure x).support) (hx : x.2 = true) :
    r.2 = true := by
  rw [PMF.mem_support_pure_iff] at hr; rw [hr]; exact hx

theorem kl_pure {α : Type} (a : α) : KeepsLost (pure a : Laws (U3 G3) α) := fun _r hr => snd_of_pure (x := (a, true)) hr rfl

theorem kl_bind {α β : Type} {p : Laws (U3 G3) α} {f : α → Laws (U3 G3) β} (hp : KeepsLost p)
    (hf : ∀ a, KeepsLost (f a)) : KeepsLost (p >>= f) := fun r hr => by
  have hr' : r ∈ ((p true).bind fun y => f y.1 y.2).support := hr
  rw [PMF.mem_support_bind_iff] at hr'
  obtain ⟨y, hy, hr⟩ := hr'
  rw [hp y hy] at hr
  exact hf y.1 r hr

theorem kl_map {α β : Type} (g : α → β) {p : Laws (U3 G3) α} (hp : KeepsLost p) : KeepsLost (g <$> p) := by
  rw [← bind_pure_comp]; exact kl_bind hp fun a => kl_pure _

theorem kl_pick {α : Type} (q : PMF α) : KeepsLost ((U3 G3).pick q) := fun r hr => by
  simp only [Above.pick, PMF.mem_support_map_iff] at hr
  obtain ⟨b, -, rfl⟩ := hr; rfl

theorem kl_ite {α : Type} (c : Prop) [Decidable c] {p q : Laws (U3 G3) α} (hp : KeepsLost p) (hq : KeepsLost q) :
    KeepsLost (if c then p else q) := by
  split_ifs; exacts [hp, hq]

variable (T : Table G3)

theorem kl_table (w : World G3) : KeepsLost ((μS.fixT 0 T).table w) := by
  unfold Mode.fixT
  exact kl_ite _ (kl_pure _) (kl_pick _)

theorem kl_first (w : World G3) (a : PrepRun G3) (κ : PrepResult G3) : KeepsLost ((μS.fixT 0 T).firstCommit w a κ) := by
  show KeepsLost ((mode' ρ0 (U3 G3) true aim0 0).firstCommit w a κ)
  unfold mode'
  exact kl_ite _ (fun _r hr => snd_of_pure (x := ((0 : Party G3 → OutputShares), true)) hr rfl) (kl_ite _ (kl_pick _) (kl_pure _))

theorem kl_enter (e : Entry G3) : KeepsLost ((μS.fixT 0 T).enter e) := fun _r hr =>
  snd_of_pure (x := ((Response.quiet : Response G3), true)) hr rfl

theorem kl_after (x : OnlineMove G3) : KeepsLost ((μS.fixT 0 T).online x) := fun r hr => by
  cases x with
  | ora z =>
    have hr' : r ∈ ((Box.Ora.law z).map (·, true)).support := hr
    obtain ⟨y, -, hy⟩ := (PMF.mem_support_map_iff _ _ _).1 hr'
    rw [← hy]
  | look => exact snd_of_pure hr rfl
  | next _ _ _ => exact snd_of_pure hr rfl
  | sign _ _ _ => exact snd_of_pure hr rfl
  | fastSign _ _ _ _ => exact snd_of_pure hr rfl
  | fastNext _ _ _ => exact snd_of_pure hr rfl
  | peek _ _ => exact snd_of_pure hr rfl
theorem kl_takes (t : Task G3) (j : Party G3) : KeepsLost ((μS.fixT 0 T).takes t j) := fun _r hr => snd_of_pure hr rfl

theorem kl_dith (w : World G3) (a : PrepRun G3) : KeepsLost ((μS.fixT 0 T).dither w a) := kl_pick _

theorem kl_pass (w : World G3) (a : PrepRun G3) (κ : PrepResult G3) : KeepsLost (World.commit w (μS.fixT 0 T) a κ) := by
  unfold World.commit
  cases a.transcript.sid with
  | none => exact kl_pure _
  | some I =>
    dsimp only [Option.elim]
    all_goals (repeat (first | exact kl_pure _ | exact kl_pick _ | exact kl_map _ (kl_enter T _) | exact kl_map _ (kl_first T _ _ _) | exact kl_map _ (kl_table T _) | exact kl_dith T _ _ | exact kl_settle T _ _ _ _ | exact kl_pass T _ _ _ | (refine kl_bind ?_ fun _ => ?_) | split))

theorem kl_settle (w : World G3) (c : ℕ) (a : PrepRun G3) (f : PreCommit G3 (PrepResult G3)) :
    KeepsLost (World.settle w (μS.fixT 0 T) c a f) := by
  cases f with
  | send s k => exact kl_pure _
  | done κ => exact kl_pass T _ _ _
  | fail => exact kl_pure _
  | ask x k => exact x.elim

theorem kl_answer (x : Move G3) (w : World G3) : KeepsLost (answerC noFit true ρ0 (μS.fixT 0 T) x w) := by
  cases x with
  | online x => exact kl_map _ (kl_after T x)
  | look => exact kl_pure _
  | abort c =>
    simp only [answerC]
    split <;> exact kl_pure _
  | start j t =>
    simp only [answerC]
    refine kl_bind (kl_takes T t j) fun b => ?_
    split_ifs
    · exact kl_settle T _ _ _ _
    · exact kl_pure _
  | reply c r p =>
    simp only [answerC]
    rcases w.runs[c]? with _ | a
    · exact kl_pure _
    dsimp only
    rcases a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y
    · exact kl_pure _
    dsimp only
    split
    · split
      · split
        · refine kl_bind (kl_pure _) fun _ => ?_
          split
          · exact kl_bind (kl_dith T _ _) fun _ => kl_settle T _ _ _ _
          · exact kl_bind (kl_pure _) fun _ => kl_settle T _ _ _ _
        · refine kl_bind (kl_map _ (kl_table T _)) fun _ => ?_
          split
          · exact kl_bind (kl_dith T _ _) fun _ => kl_settle T _ _ _ _
          · exact kl_bind (kl_pure _) fun _ => kl_settle T _ _ _ _
      · refine kl_bind (kl_pure _) fun _ => ?_
        split
        · exact kl_bind (kl_dith T _ _) fun _ => kl_settle T _ _ _ _
        · exact kl_bind (kl_pure _) fun _ => kl_settle T _ _ _ _
    · exact kl_pure _

theorem lost_step (x : Move G3) (z : World G3 × (U3 G3).σ) (hz : z.2 = true) :
    ∀ r ∈ (stepC noFit true ρ0 (μS.fixT 0 T) x z).support, r.2.2 = true := by
  obtain ⟨w, s⟩ := z
  simp only at hz
  subst hz
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact kl_answer T x w y hy

theorem lost_ends (A : Prog (Move G3) Move.Reply Unit) (z : World G3 × (U3 G3).σ) (hz : z.2 = true) :
    ∀ r ∈ (lawWith (stepC noFit true ρ0 (μS.fixT 0 T)) A z).support, r.2.2 = true :=
  lawWith_keeps _ (fun z : World G3 × (U3 G3).σ => z.2 = true) (fun x s hs r hr => lost_step T x s hs r hr) A z hz
end MoulinHelped.Ablation.Game.Fit
