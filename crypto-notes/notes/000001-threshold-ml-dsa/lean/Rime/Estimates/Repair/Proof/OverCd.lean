import Rime.Estimates.Repair.Proof.OverShape
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Keygen.Cd
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves Rime.Estimates.Repair.Moves.Count
open Rime.Estimates.Repair.Still.Keygen.Shape (hashes steps_less)
open Rime.Estimates.Repair.Still.Keygen.Cd (spends_more steps_more)
variable {G : Setting} {T : Signer G} [M : Caps]
theorem reads_calls (d : Opened G) (z : Ora T) :
    Law.Calls (Sum.elim (hashes (T := T)) fun _ => false) (Still.Keygen.Cd.reads d z) (hashes z).toNat := by
  unfold Still.Keygen.Cd.reads
  split
  · split
    · exact calls_call _ le_rfl
    · exact calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun _ => Law.calls_map.2 (calls_call _ le_rfl)
  · split
    · split
      · exact calls_call _ le_rfl
      · split
        · exact calls_pure _
        · exact calls_call _ le_rfl
    · exact calls_call _ le_rfl
  · exact calls_call _ le_rfl
variable (ld : Party G)
theorem answer_calls (d : Opened G × Data G) (z : Ora T) :
    Law.Calls (onBelow Dealt.Call.isOra) ((Still.Keygen.Cd.reads d.1 z).via fun
      | .inl z => right (answerOf (T := T) ld d.2 z) | .inr z => call (Sum.inr (Sum.inl z))) (hashes z).toNat := by
  refine Law.calls_mono (calls_via (k := 1) (reads_calls d.1 z) fun
    | .inl y => Law.calls_mono (calls_right' (C := onBelow Dealt.Call.isOra) (V₀ := Still.Keygen.Cd.Spot.Ans)
        (Keygen.answer_calls ld d.2 y)) (by simp)
    | .inr y => calls_call _ (Nat.zero_le _)) (by simp)
theorem answer_msgs (d : Opened G × Data G) (z : Ora T) :
    Law.Calls (onBelow (!Dealt.Call.isOra ·)) ((Still.Keygen.Cd.reads d.1 z).via fun
      | .inl z => right (answerOf (T := T) ld d.2 z) | .inr z => call (Sum.inr (Sum.inl z))) 0 := by
  refine Law.calls_mono (calls_via (c := fun _ => false) (k := 0) (calls_false _) fun
    | .inl y => Law.calls_mono (calls_right' (C := onBelow (!Dealt.Call.isOra ·)) (V₀ := Still.Keygen.Cd.Spot.Ans)
        (Keygen.answer_msgs ld d.2 y)) (by simp)
    | .inr y => calls_call _ (Nat.zero_le _)) (by simp)
variable {ld}
theorem profiled_of (tl : Tools) (h : Still.Keygen.Cd.Profiled) : Profiled := by
  intro G T C' ld w r fit
  have cnt := Moves.counts G T 7
  obtain ⟨prd, Inv, fits, pall, pora, pmsg⟩ := h G T C' ld w r fit
  have R := (tl.solves _ _ _ _ _ _ _ _ _ (toStill T) _ _ _ _ _ cnt.1).2.1 _ _ _ _ _ _ _ _ _ _ prd
  have ppro := (tl.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ prd).1
  have hn : G.n ≤ G.width := Nat.le_add_right _ _
  have ora (z : Ora T) (t : (Still.Keygen.Cd.toDealt T C' ld r).σ) : (Still.Keygen.Cd.toDealt T C' ld r).host (.ora z) t =
      (·, t) <$> Still.Keygen.Cd.readsOf ld (data C' ld t.2) (.ora z) := prd.host t (.ora z) rfl
  have below {D : Dealt.Call T → Bool} (y : Still.Call T) (t : (Still.Keygen.Cd.toDealt T C' ld r).σ)
      (hy : (y matches .spare .. | .name _ | .start _ | .away ..) = true) (ht : Inv t) :
      Law.Spends (onBelow D) ((Still.Keygen.Cd.toDealt T C' ld r).host y t) 0 fun r _ => Inv r.2 :=
    spends_both (calls_sub (fun y h => by cases y <;> simp_all [onBelow]) (Still.Keygen.Cd.light r y t hy))
      (pall.host y t (by cases y <;> simp_all [Still.Call.isOra]) ht)
  refine ⟨⟨fun s x hx => R.host s x hx, fun d x k hx => R.weigh ((), d) x k hx⟩, fun s => True ∧ Inv s.2,
    fun s h => fits _ h.2, ?_, ?_, ?_⟩
  · have st := tl.steps _ _ _ _ _ _ _ _ _ _ _ _ (toStill T) _ _ _ _ _ _ _ _ _ _ ppro (steps_less cnt.2.1 _) cnt.2.2.1 pall
    refine steps_more st ?_
    have hS : 8 * G.n + 16 ≤ Still.Keygen.work G w := by
      simp only [Still.Keygen.work]; nlinarith [hn, Nat.zero_le w, Nat.zero_le (G.n * (G.n + 1)), Nat.zero_le G.width]
    simp only [work]
    norm_num
    nlinarith [hS, Nat.zero_le (Still.Keygen.work G w)]
  · refine comp_stepsI (toStill T) _ Call.isOra _ (onBelow Heavy) sf 0 1 (w + 1) (w + 1) Inv cnt.2.2.2.2.1 cnt.2.2.2.2.2
      (fun x s hx => Law.calls_mono (host_calls marks_sf 7 s x hx) (by simp [bound]))
      (fun x s hx => Law.calls_mono (host_calls marks_heavy 7 s x hx) (by simp [bound])) ?_ ?_
      (fun i => spends_right' (pora.first i)) (fun x t ht => calls_right' (pora.last x t ht)) (by omega)
    · rintro (y | z) t hy ht
      · exact spends_right' (pora.host y t (by cases y <;> simp_all [Heavy, onBelow, Still.Call.isOra]) ht)
      · cases hy
    · rintro (y | z) t hy ht
      · cases y
        case ora z =>
          show Law.Spends _ (right ((Still.Keygen.Cd.toDealt T C' ld r).host (.ora z) t)) _ _
          rw [ora]
          exact spends_right' (spends_of (Law.calls_map.2 (calls_right' (answer_calls ld _ z))) (leaves_map _ fun _ => ht))
        case name p => exact spends_right' (below _ t rfl ht)
        case start i => exact spends_right' (below _ t rfl ht)
        case away i x => exact spends_right' (below _ t rfl ht)
        case spare n o q => exact spends_right' (below _ t rfl ht)
        all_goals simp [Heavy, onBelow] at hy
      · exact ⟨le_rfl, fun _ => ht⟩
  · refine comp_stepsI (toStill T) _ Call.isOra _ (onBelow Heavy) (fun _ => false) 0 1 1 1 Inv cnt.2.2.2.2.1 cnt.2.2.2.2.2
      (fun x s _ => calls_false _) (fun x s hx => Law.calls_mono (host_calls marks_heavy 7 s x hx) (by simp [bound])) ?_ ?_
      (fun i => spends_right' (pmsg.first i)) (fun x t ht => calls_right' (pmsg.last x t ht)) (by omega)
    · rintro (y | z) t hy ht
      · exact spends_right' (pmsg.host y t (by cases y <;> simp_all [Heavy, onBelow, Still.Call.isOra]) ht)
      · cases hy
    · rintro (y | z) t hy ht
      · cases y
        case ora z =>
          show Law.Spends _ (right ((Still.Keygen.Cd.toDealt T C' ld r).host (.ora z) t)) _ _
          rw [ora]
          exact spends_right' (spends_of (Law.calls_map.2 (calls_right' (answer_msgs ld _ z))) (leaves_map _ fun _ => ht))
        case name p => exact spends_right' (below _ t rfl ht)
        case start i => exact spends_right' (below _ t rfl ht)
        case away i x => exact spends_right' (below _ t rfl ht)
        case spare n o q => exact spends_right' (below _ t rfl ht)
        all_goals simp [Heavy, onBelow] at hy
      · exact ⟨le_rfl, fun _ => ht⟩
end Rime.Estimates.Repair.Keygen.Cd
