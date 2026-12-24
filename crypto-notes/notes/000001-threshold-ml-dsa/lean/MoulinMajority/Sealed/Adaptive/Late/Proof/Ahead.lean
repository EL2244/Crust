import MoulinMajority.Sealed.Adaptive.Late.Proof.Sane
import MoulinMajority.Adaptive.Proof.Ahead
/-! # Late draws against one draw for each session, with late names -/
open Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.Late
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open MoulinMajority.Check (avg_swap)
open scoped ENNReal
variable {G : Setup} {g : Oracles} (C : Finset (Party G))

theorem unread_late {z : Stand G} {x : Act G} {n ν κ} (h : LateUnread z.w n ν κ) : LateUnread (z.late x).w n ν κ := by
  let _ := Bad.of z.fallen
  refine h.goes (fun c b hb => ?_) late_w_tables late_w_committed fun a ha => ?_
  · rw [late_w] at hb
    obtain ⟨a, ha, r, -⟩ := late_back hb
    have f := h.fair c a ha
    exact ⟨by rw [r.transcript, r.party]; exact f.task, by rw [r.transcript, r.party]; exact f.nonce,
      by rw [r.transcript, late_w_tables]; exact f.table, by rw [r.wait, r.result]; exact f.wait⟩
  · obtain ⟨b, hb, r⟩ := late_mem (ρ := Task.plan) (x := naming x) ha
    exact ⟨b, late_w ▸ hb, r.party, by rw [r.transcript], by rw [r.transcript], by rw [r.result]; exact id⟩
/-- After a fall outside C the value is 0. -/
theorem ahead_deadL {pay : Win → SimStand G × Bool → ℝ≥0∞} (off : ∀ o s, s.1.1.falls.toFinset ≠ C → pay o s = 0)
    (A : Prog (Act G) Act.Reply Win) (s : SimStand G × Bool) (j) (hj : j ∈ s.1.1.falls) (hC : j ∉ C) :
    Hop.val (flagged (lateOf (boxed g (Sim.late C)))) pay A s = 0 := by
  refine nonpos_iff_eq_zero.1 ((val_le_falls (fun s => if j ∈ s.1.1.falls then 0 else ⊤) (fun o s => ?_) (fun x s => ?_) A s).trans_eq (if_pos hj))
  · split_ifs with h
    · exact (off o s fun e => hC (e ▸ List.mem_toFinset.2 h)).le
    · exact le_top
  · obtain ⟨⟨z, n, l⟩, b⟩ := s
    dsimp only
    split_ifs with h
    swap
    · exact le_top
    rw [flagged_late, ahead_flagged]
    rw [← late_falls (x := x)] at h
    dsimp only
    generalize z.late x = z at h ⊢
    cases x with
    | move x =>
      obtain ⟨β, p, f, e, same, -⟩ := ahead_move_form (g := g) z.fallen (z.fallen ∪ C) x z
      refine (ahead_moved (e _) n l _).trans_le ?_
      simp only [same, if_pos h, avg_const, le_refl]
    | fall i =>
      refine (avg_pure ..).trans_le ?_
      by_cases m : z.May i
      · simp [m, Stand.without, h]
      · simp [m, h]
theorem ahead_fromL {pay : Win → SimStand G × Bool → ℝ≥0∞} (off : ∀ o s, s.1.1.falls.toFinset ≠ C → pay o s = 0)
    (blind : ∀ o z n n' l b, pay o ((z, n, l), b) = pay o ((z, n', l), b)) (A : Prog (Act G) Act.Reply Win) :
    ∀ z n l b ν κ, LateUnread z.w n ν κ →
      Hop.val (flagged (lateOf (boxed g (Sim.late C)))) pay A ((z, n, l), b) ≤
      avg ν fun c => Hop.val (flagged (lateOf (boxed g (Sim.answer C)))) pay A
        ((z, n.recast c κ, l), b) := by
  induction A with
  | ret o => intro z n l b ν κ _; simp only [val_ret, blind o z _ n]; exact (avg_const ..).ge
  | draw q k ih => intro z n l b ν κ h; simp only [val_draw]; rw [avg_swap]; exact avg_le_avg fun y _ => ih y z n l b ν κ h
  | ask x k ih =>
    intro z n l b ν κ h
    simp only [val_ask, flagged_late, ahead_flagged]
    replace h := unread_late (x := x) h
    generalize z.late x = z at h ⊢
    cases x with
    | move x =>
      obtain ⟨β, p, f, e, -, le⟩ := ahead_move_form (g := g) z.fallen (z.fallen ∪ C) x z
      refine (ahead_moved (e _) n l _).trans_le (Eq.trans_ge (congrArg _ (funext fun c => ahead_moved (e _) _ l _)) ?_)
      exact le z.s n l ν κ h _ _ fun y s n l ν κ h => ih _ _ n l _ ν κ (h s)
    | fall j =>
      refine (avg_pure ..).trans_le ?_
      by_cases m : z.May j
      · by_cases hj : j ∈ C
        · simp only [if_pos m]
          refine (ih _ _ n l _ ν κ (h.without j)).trans_eq (congrArg _ (funext fun c => Eq.symm ((avg_pure ..).trans ?_)))
          simp only [if_pos m, if_pos hj]
        · simp only [if_pos m]
          exact (ahead_deadL C off _ _ j (by simp [Stand.without]) hj).trans_le zero_le
      · simp only [if_neg m]
        refine (ih _ _ n l _ ν κ h).trans_eq (congrArg _ (funext fun c => Eq.symm ((avg_pure ..).trans ?_)))
        simp only [if_neg m]
theorem aheadLate : AheadLate := by
  intro G g C A _ _
  unfold simOn
  refine (ahead_fromL C (fun o s e => ?_) (fun _ _ _ _ _ _ => ?_) A .init ⟨[], []⟩ [] false (.pure []) id
    ⟨nofun, rfl, rfl, fun c hc => ?_, nofun, nofun⟩).trans_eq (avg_pure ..)
  · exact if_neg fun z => e z.2
  · rfl
  · rw [(PMF.mem_support_pure_iff _ _).1 hc]; rfl
end MoulinMajority.Adaptive.Late
