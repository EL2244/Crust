import MoulinHelped.LateNames.Proof.SimBase
/-! # The tag test, with late names -/
open Common.Hop
noncomputable section
namespace MoulinHelped.Tags
open MoulinMajority
set_option exponentiation.threshold 400
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.LateNames
open Common.Hop (val_ret val_draw val_ask val_le_falls)
open Moulin.Proof.Box (X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {pad : Pad G} {aim : Aim G}

variable (g) in
def stepOnL (η : Hooks G X) (aim : Aim G) (x : Move G) (z : Z3 G) : PMF (x.Reply × Z3 G) := stepOnP g η aim x (z.1.late Task.plan x, z.2)
theorem late_world (Δ : Tags.Gap G) (w : World G) (x : Move G) : (Δ.world w).late Task.plan x = Δ.world (w.late Task.plan x) := by cases x <;> rfl
theorem late_shift (w : World G) (x : Move G) (ε) : shift (w.late Task.plan x) ε = shift w ε := by cases x <;> rfl
theorem good_renamed (hG : G.Ok) (x : Move G) {s Γ w ds} (good : Good s Γ g w ds) : let w' := w.late Task.plan x
    Good s Γ g w' ds ∧ pot s Γ w' ds ≤ pot s Γ w ds ∧ ∀ n, member s Γ w' ds n = ((member s Γ w ds n).1.late Task.plan x, (member s Γ w ds n).2) ∧
      ideal s Γ w' ds n = ((ideal s Γ w ds n).1.late Task.plan x, (ideal s Γ w ds n).2) := by
  have v : (virt w s).late Task.plan x = virt (w.late Task.plan x) s := by rw [virt, virt, late_world, late_shift]
  have go := late_goes (ρ := Task.plan) (x := x) good.well.sane.toTidy fun _ _ => true
  have W := late_well (x := x) hG good.well
  rw [v] at W go
  obtain ⟨a, b, c⟩ := (stays G g s s Γ w (w.late Task.plan x) ds hG good W late_committed go.parted).1 ⟨rfl, .inl rfl⟩
  refine ⟨a, b, fun n => ?_⟩
  simp only [member, ideal, (c n).1, (c n).2, late_shift, late_world, and_self]
theorem family_leL (hG : G.Ok) (L : Local g pad) (aims : Aims aim) {α : Type} {pay pay' : α → State G × Bool → ℝ≥0∞} (one : ∀ a z, pay a z ≤ 1)
    (lost : ∀ a s, pay a (s, true) = 0)
    (last : ∀ a s Γ w ds n, Good s Γ g w ds → ¬ Bad s Γ w ds → pay a (member s Γ w ds n).2 ≤ pay' a (ideal s Γ w ds n).2)
    (A : Prog (Move G) Move.Reply α) : ∀ s Γ w ds, Good s Γ g w ds →
    avg (unif (Noise G)) (fun n => Hop.val (stepOnL g (plainly pad) aim) (fun a z => pay a z.2) A (member s Γ w ds n)) ≤
      avg (unif (Noise G)) (fun n => Hop.val (stepOnL g (ideally pad) aim.untagged) (fun a z => pay' a z.2) A (ideal s Γ w ds n)) + pot s Γ w ds := by
  have falls (A : Prog (Move G) Move.Reply α) (z) :
      Hop.val (stepOnL g (plainly pad) aim) (fun a z => pay a z.2) A z ≤ if z.2.2 = true then 0 else 1 := by
    refine val_le_falls (fun z : Z3 G => if z.2.2 = true then 0 else 1) (fun a z => ?_) (fun x z => ?_) A z
    · obtain ⟨w, s, _ | _⟩ := z
      exacts [one .., (lost a s).le]
    · obtain ⟨w, s, _ | _⟩ := z
      · exact Up.mean_le _ fun r _ => by rw [if_neg (show ¬ false = true from nofun)]; split_ifs; exacts [zero_le, le_rfl]
      · refine Up.mean_le _ fun r hr => ?_
        have e : r.2.2.2 = true := by
          obtain ⟨c, y, rfl⟩ | h := MoulinHelped.peek_or x
          · rw [(PMF.mem_support_pure_iff ..).1 hr]
          · have hr' : r ∈ (stepOnP g (plainly pad) aim x (w.late Task.plan x, s, true)).support := hr
            exact lost_step _ _ MoulinHelped.parts x r (stepOnP_other (g := g) (plainly pad) aim h _ ▸ hr')
        rw [if_pos e]; exact zero_le
  induction A with
  | ret a =>
    intro s Γ w ds good
    simp only [val_ret]
    by_cases bad : Bad s Γ w ds
    exacts [bad_le bad _ (fun n => one ..) _, (Up.mean_mono _ fun n _ => last a s Γ w ds n good bad).trans le_self_add]
  | draw q k ih =>
    intro s Γ w ds good
    simp only [val_draw]
    rw [Up.mean_comm, Up.mean_comm (unif _), ← Up.mean_const q (pot s Γ w ds), ← Up.mean_add]
    exact Up.mean_mono _ fun b _ => ih b s Γ w ds good
  | ask x k ih =>
    intro s Γ w ds good
    simp only [val_ask]
    obtain ⟨good', less, same⟩ := good_renamed hG x good
    have := step_leP stays (laters_of stays turns (blinds_of enters_holds) (draws_of enters_holds) bumps truth kept_holds)
      (entries_of stays (blinds_of enters_holds) enters_holds kept_holds) (passes firsts_holds kept_holds) hG MoulinHelped.parts fronts_holds firsts_holds kept_holds
      L aims x (F := fun r => Hop.val (stepOnL g (plainly pad) aim) (fun a z => pay a z.2) (k r.1) r.2)
      (F' := fun r => Hop.val (stepOnL g (ideally pad) aim.untagged) (fun a z => pay' a z.2) (k r.1) r.2)
      ⟨fun r => (falls ..).trans (by split_ifs; exacts [zero_le, le_rfl]), fun r w s => le_zero_iff.1 ((falls ..).trans_eq (if_pos rfl)), fun r => ih r⟩ good'
    simp only [(same _).1, (same _).2] at this
    exact this.trans (add_le_add le_rfl less)
theorem retagsL {α : Type} (pay pay' : α → State G × Bool → ℝ≥0∞) (A) (hG : G.Ok) (L : Local g pad) (aims : Aims aim)
    (one : ∀ a z, pay a z ≤ 1) (lost : ∀ a s, pay a (s, true) = 0) (last : ∀ a s Γ w ds n, Good s Γ g w ds → ¬ Bad s Γ w ds →
      pay a (member s Γ w ds n).2 ≤ pay' a (ideal s Γ w ds n).2) :
    playL g (plainly pad) aim pay A ≤ playL g (ideally pad) aim.untagged pay' A + G.maxRuns / 2 ^ 337 := by
  have := family_leL hG L aims one lost last A (GameState.init (G := G)).2 ⟨0, 0, 0, fun _ => False⟩
    World.empty [] ⟨(kept_holds G g hG).1, Nat.zero_le _, ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩, nofun⟩
  refine ((Up.mean_const _ _).symm.trans_le this).trans (add_le_add (Up.mean_const ..).le ?_)
  have nb : ¬ Bad (GameState.init (G := G)).2 ⟨0, 0, 0, fun _ => False⟩ World.empty [] := fun ⟨_, h, _⟩ => nomatch h
  rw [pot, if_neg nb, zero_add, budget]
  simp only [List.length_nil, range_zero, sum_empty, Nat.sub_zero, add_zero, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_comm 200, mul_assoc, div_eq_mul_inv (G.maxRuns : ℝ≥0∞)]
  refine mul_le_mul_right ?_ _
  rw [one_div, show (2 : ℝ≥0∞) ^ 346 = 2 ^ 9 * 2 ^ 337 by rw [← pow_add], ENNReal.mul_inv (.inl (by simp)) (.inl (by simp)), ← mul_assoc]
  refine mul_le_of_le_one_left' ?_
  rw [← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul (by norm_num)
end MoulinHelped.Tags
namespace MoulinHelped.LateNames
open Classical Shared.Games Moulin.Proof Common Tags
theorem tagsL : TagsL := fun G α g pay A hG fair =>
  retagsL pay pay A hG (locals G g).2 aims_unguarded fair.most (fun a s => fair.void a _ (.inl rfl)) fun a s Γ w ds n good _ =>
    (fair.seen a _ _ false (lasts_of enters_holds G g s Γ w ds n hG good).1).le
theorem handsSplitL : HandsSplitL := fun G g A hG => by
  have := retagsL (payOn g State.Split) (fun _ _ => 0) (A ()) hG (locals G g).1 aims_ideal
    (fun _ _ => by unfold payOn; split_ifs; exacts [zero_le, le_rfl, zero_le]) (fun _ _ => if_pos rfl) fun _ s Γ w ds n good un =>
      (if_neg nofun).trans_le (if_neg ((lasts_of enters_holds G g s Γ w ds n hG good).2 un)).le
  refine this.trans ((add_le_add (Hop.val_le_falls (fun _ => 0) (fun _ _ => le_rfl) (fun _ _ => (Up.mean_const ..).le) _ _) le_rfl).trans ?_)
  rw [zero_add]
  exact ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two (by decide)) _
end MoulinHelped.LateNames
