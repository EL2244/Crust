import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Witness.Controls.RunFitKeeps
import MoulinHelped.Witness.Controls.RunShowSplitDith
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Ablation.Game (Member answerC stepC fixDith)
open MoulinHelped.Ablation.Game.Fit (U3 pay3)
open scoped ENNReal
variable {G : Setup}

def KeepsLost {α : Type} (p : Laws (U3 G) α) : Prop := ∀ r ∈ (p true).support, r.2 = true

theorem snd_of_pure' {α : Type} {x : α × Bool} {r : α × Bool} (hr : r ∈ (PMF.pure x).support) (hx : x.2 = true) : r.2 = true := by
  rw [PMF.mem_support_pure_iff] at hr; rw [hr]; exact hx
theorem kl_pure {α : Type} (a : α) : KeepsLost (pure a : Laws (U3 G) α) := fun _r hr => snd_of_pure' (x := (a, true)) hr rfl
theorem kl_bind {α β : Type} {p : Laws (U3 G) α} {f : α → Laws (U3 G) β} (hp : KeepsLost p)
    (hf : ∀ a, KeepsLost (f a)) : KeepsLost (p >>= f) := fun r hr => by
  have hr' : r ∈ ((p true).bind fun y => f y.1 y.2).support := hr
  rw [PMF.mem_support_bind_iff] at hr'
  obtain ⟨y, hy, hr⟩ := hr'
  rw [hp y hy] at hr
  exact hf y.1 r hr
theorem kl_map {α β : Type} (g : α → β) {p : Laws (U3 G) α} (hp : KeepsLost p) : KeepsLost (g <$> p) := by
  rw [← bind_pure_comp]; exact kl_bind hp fun a => kl_pure _
theorem kl_pick {α : Type} (q : PMF α) : KeepsLost ((U3 G).pick q) := fun r hr => by
  simp only [Above.pick, PMF.mem_support_map_iff] at hr
  obtain ⟨b, -, rfl⟩ := hr; rfl
theorem kl_ite {α : Type} (c : Prop) [Decidable c] {p q : Laws (U3 G) α} (hp : KeepsLost p) (hq : KeepsLost q) :
    KeepsLost (if c then p else q) := by
  split_ifs; exacts [hp, hq]

structure LostMode (μ : Mode G (Laws (U3 G))) : Prop where
  table : ∀ w, KeepsLost (μ.table w)
  dith : ∀ w a, KeepsLost (μ.dither w a)
  takes : ∀ t j, KeepsLost (μ.takes t j)
  first : ∀ w a κ, KeepsLost (μ.firstCommit w a κ)
  enter : ∀ e, KeepsLost (μ.enter e)
  after : ∀ x, KeepsLost (μ.online x)

theorem lostMode' (ρ : Task G → Plan) (stop : Bool) (aim : Aim G) (k : ℕ) : LostMode (mode' ρ (U3 G) stop aim k) := by
  refine ⟨fun w => kl_pick _, fun w a => kl_pick _, fun t j => fun _r hr => snd_of_pure' hr rfl, fun w a κ => ?_,
    fun e => fun _r hr => snd_of_pure' (x := ((Response.quiet : Response G), true)) hr rfl, fun x => ?_⟩
  · unfold mode'
    exact kl_ite _ (fun _r hr => snd_of_pure' (x := ((0 : Party G → OutputShares), true)) hr rfl) (kl_ite _ (kl_pick _) (kl_pure _))
  · intro r hr
    cases x with
    | ora z =>
      have hr' : r ∈ ((Box.Ora.law z).map (·, true)).support := hr
      obtain ⟨y, -, hy⟩ := (PMF.mem_support_map_iff _ _ _).1 hr'
      rw [← hy]
    | look => exact snd_of_pure' hr rfl
    | next _ _ _ => exact snd_of_pure' hr rfl
    | sign _ _ _ => exact snd_of_pure' hr rfl
    | fastSign _ _ _ _ => exact snd_of_pure' hr rfl
    | fastNext _ _ _ => exact snd_of_pure' hr rfl
    | peek _ _ => exact snd_of_pure' hr rfl

theorem LostMode.fixT {μ : Mode G (Laws (U3 G))} (h : LostMode μ) (k : ℕ) (T : Table G) : LostMode (μ.fixT k T) :=
  ⟨fun w => kl_ite _ (kl_pure _) (h.table w), h.dith, h.takes, h.first, h.enter, h.after⟩
theorem LostMode.fixDith {μ : Mode G (Laws (U3 G))} (h : LostMode μ) (j : Party G) (v : ℕ → Pair) : LostMode (Ablation.Game.fixDith μ j v) :=
  ⟨h.table, fun w a => kl_ite _ (kl_pure _) (h.dith w a), h.takes, h.first, h.enter, h.after⟩

section
variable {μ : Mode G (Laws (U3 G))} (hμ : LostMode μ)
include hμ
theorem kl_pass (w : World G) (a : PrepRun G) (κ : PrepResult G) : KeepsLost (World.commit w μ a κ) := by
  unfold World.commit
  cases a.transcript.sid with
  | none => exact kl_pure _
  | some I =>
    dsimp only [Option.elim]
    split
    · exact kl_bind (kl_pure _) fun w' => kl_map _ (hμ.enter _)
    · exact kl_bind (kl_map _ (hμ.first _ _ _)) fun w' => kl_map _ (hμ.enter _)
theorem kl_settle (w : World G) (c : ℕ) (a : PrepRun G) (f : PreCommit G (PrepResult G)) : KeepsLost (World.settle w μ c a f) := by
  cases f with
  | send s k => exact kl_pure _
  | done κ => exact kl_pass hμ _ _ _
  | fail => exact kl_pure _
  | ask x k => exact x.elim
theorem kl_answer (mem : Member) (lock : Bool) (ρ : Task G → Plan) (x : Move G) (w : World G) :
    KeepsLost (answerC mem lock ρ μ x w) := by
  cases x with
  | online x => exact kl_map _ (hμ.after x)
  | look => exact kl_pure _
  | abort c =>
    simp only [answerC]
    split <;> exact kl_pure _
  | start j t =>
    simp only [answerC]
    refine kl_bind (hμ.takes t j) fun b => ?_
    split_ifs
    · exact kl_settle hμ _ _ _ _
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
          · exact kl_bind (hμ.dith _ _) fun _ => kl_settle hμ _ _ _ _
          · exact kl_bind (kl_pure _) fun _ => kl_settle hμ _ _ _ _
        · refine kl_bind (kl_map _ (hμ.table _)) fun _ => ?_
          split
          · exact kl_bind (hμ.dith _ _) fun _ => kl_settle hμ _ _ _ _
          · exact kl_bind (kl_pure _) fun _ => kl_settle hμ _ _ _ _
      · refine kl_bind (kl_pure _) fun _ => ?_
        split
        · exact kl_bind (hμ.dith _ _) fun _ => kl_settle hμ _ _ _ _
        · exact kl_bind (kl_pure _) fun _ => kl_settle hμ _ _ _ _
    · exact kl_pure _
theorem lost_ends (mem : Member) (lock : Bool) (ρ : Task G → Plan) {α : Type} (A : Prog (Move G) Move.Reply α)
    (z : World G × (U3 G).σ) (hz : z.2 = true) :
    ∀ r ∈ (lawWith (stepC mem lock ρ μ) A z).support, r.2.2 = true :=
  Ablation.Game.lawWith_keeps _ (fun z : World G × (U3 G).σ => z.2 = true) (fun x s hs r hr => by
    obtain ⟨w, s⟩ := s
    simp only at hs
    subst hs
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact kl_answer hμ mem lock ρ x w y hy) A z hz
end
end MoulinHelped.Packed.Ablation.Game.Fit
