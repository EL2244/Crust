-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.SumHop`.
import MoulinHelped.Adaptive.Static.Proof.Simulation.WideAll
open Common.Hop
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Round
open Classical Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {α : Type} {U : Above G} {μ μ' : Mode G (Laws U)} {w : World G} {c : ℝ≥0∞}

def batches (w : World G) : ℕ := w.committed.countP (·.1.1.cap.1 = 1)
theorem batches_le (passed : AllCommitted) (planned : Planned) (hG : G.Ok) (hw : w.Sane Task.plan) : batches w ≤ G.maxBatches := by
  by_cases h0 : batches w = 0
  · omega
  obtain ⟨y, -, hy⟩ := List.countP_pos_iff.1 (Nat.pos_of_ne_zero h0)
  have cap : y.1.1.cap = (1, G.maxBatches) := by
    revert hy; generalize y.1.1 = t; cases t <;> simp [Task.cap]
  have := rids_le (w := w) _ (hw.passed.1.filter fun J => J.1.cap.1 = 1) (fun b => b.transcript.task.IsLeader b.party ∧ b.transcript.task.cap.1 = 1) fun J hJ => by
    obtain ⟨hJ, hcap⟩ := List.mem_filter.1 hJ
    obtain ⟨b, hb, e, hk⟩ := (hw.passed.2 J).1 hJ
    obtain ⟨κb, hκb⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨cb, hcb⟩ := List.mem_iff_getElem?.1 hb
    obtain ⟨h, hh⟩ := Finset.min_of_nonempty (honest_holder hG (hw.runs cb b hcb).task.1)
    have hm := Finset.mem_sdiff.1 (Finset.mem_of_min hh)
    obtain ⟨e', he', -⟩ := passed G _ _ hG (planned G hG) hw b hb κb hκb h (Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ (b.transcript.task.holders_subset hm.1), hm.2⟩)
    refine ⟨e', (mate_spec he').1, ?_, (mate_spec he').2.2.2.trans e⟩
    rw [decide_eq_true_eq, mate_task he', (mate_spec he').2.1, ← front_task e]
    exact ⟨(front_task e).symm ▸ hh, of_decide_eq_true hcap⟩
  have h' := hw.count.2.2 y.1.1
  rw [← List.countP_eq_length_filter, List.countP_map] at this
  rw [cap] at h'
  exact this.trans h'

variable (keeps : Keeps) (planned : Planned) (passed : AllCommitted) (hG : G.Ok) (plain : μ.Plain) (plain' : μ'.Plain)
  (first : ∀ w a κ s F, a.transcript.task.Ok → avg (μ.firstCommit w a κ s) F ≤ (if a.transcript.task.cap.1 = 1 then c else 1) * avg (μ'.firstCommit w a κ s) F)
include keeps planned passed hG plain plain' first
theorem hop_step {x : Move G} {F F' : x.Reply × World G × U.σ → ℝ≥0∞}
    (H : ∀ r w s, w.Sane Task.plan → F (r, w, s) ≤ c ^ (G.maxBatches - batches w) * F' (r, w, s)) (hw : w.Sane Task.plan) (s : U.σ) :
    avg (step Task.plan μ x (w, s)) F ≤ c ^ (G.maxBatches - batches w) * avg (step Task.plan μ' x (w, s)) F' := by
  rw [(parts G).1 U μ x w s plain, (parts G).1 U μ' x w s plain', Up.mean_bind, Up.mean_bind, ← Up.mean_mul]
  refine Up.mean_mono _ fun y hy => ?_
  have facts := (fronts_of keeps planned G w _ x hG hw).2 y hy
  cases y with
  | said r w' =>
    obtain ⟨sane, goes, -⟩ := facts
    have := H r w' s sane
    rw [batches, goes.passed] at this
    exact (Up.mean_pure ..).trans_le (this.trans_eq (congrArg _ (Up.mean_pure ..).symm))
  | late y f =>
    exact (Up.mean_map ..).trans_le ((Up.mean_mono _ fun r _ => H _ w r.2 hw).trans_eq ((Up.mean_mul ..).trans
      (congrArg _ (Up.mean_map ..).symm)))
  | pass w' a κ f =>
    obtain ⟨I, h⟩ := facts
    have hp := h.grows.passed
    have sane := h.sane
    rw [mean_pass μ w s f h.run.2.2, mean_pass μ' w s f h.run.2.2]
    rw [← hp] at sane
    split_ifs at sane ⊢ with hl
    · rw [← Up.mean_mul]
      refine Up.mean_mono _ fun r _ => (H _ w' r.2 sane).trans_eq ?_
      rw [batches, batches, hp]
    · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 h.run.1
      have ok := ((sane 0).runs n a hn).task.1
      have count (v) : batches (w'.with I v) = batches w + if a.transcript.task.cap.1 = 1 then 1 else 0 := by
        simp only [batches, World.with, hp, List.countP_append, List.countP_singleton, front_task h.run.2.2, decide_eq_true_eq]
      have most := batches_le passed planned hG (sane 0)
      rw [count] at most
      refine (Up.mean_mono _ (fun r _ => (Up.mean_mono _ fun y _ => H _ _ y.2 (sane r.1)).trans_eq
        ((Up.mean_mul ..).trans (by rw [count])))).trans ?_
      rw [Up.mean_mul]
      refine (mul_le_mul_right (first w' a κ s _ ok) _).trans_eq ?_
      rw [← mul_assoc]
      congr 1
      split_ifs at most ⊢
      · rw [← pow_succ]; congr 1; omega
      · simp
theorem hop (hc : 1 ≤ c) (pay : α → U.σ → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) (s : U.σ) :
    worth Task.plan μ pay A s ≤ c ^ G.maxBatches * worth Task.plan μ' pay A s := by
  have all : ∀ (w : World G) s, w.Sane Task.plan → val (step Task.plan μ) (fun a z => pay a z.2) A (w, s) ≤
      c ^ (G.maxBatches - batches w) * val (step Task.plan μ') (fun a z => pay a z.2) A (w, s) := by
    induction A with
    | ret a => exact fun w s _ => (val_ret ..).trans_le ((le_mul_of_one_le_left' (one_le_pow₀ hc)).trans_eq
        (congrArg _ (val_ret (step Task.plan μ') (fun a z => pay a z.2) a (w, s)).symm))
    | draw q k ih => exact fun w s hw => (val_draw ..).trans_le ((Up.mean_mono _ fun b _ => ih b w s hw).trans_eq
        ((Up.mean_mul ..).trans (congrArg _ (val_draw ..).symm)))
    | ask x k ih => exact fun w s hw => (val_ask ..).trans_le ((hop_step keeps planned passed hG plain plain' first
        (F := fun r => val _ _ (k r.1) r.2) (F' := fun r => val _ _ (k r.1) r.2) (fun r w s hw => ih r w s hw) hw s).trans_eq
        (congrArg _ (val_ask ..).symm))
  exact all .empty s (keeps G _ hG (planned G hG)).1
end MoulinHelped.Adaptive.Round
