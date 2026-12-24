import MoulinHelped.Probed.Proof.Plan
/-! # The tag test beside tests of a verdict -/
open Common.Hop
noncomputable section
namespace MoulinHelped.Tags
set_option exponentiation.threshold 400
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common.Hop (val_ret val_draw val_ask val_le_falls)
open Moulin.Proof.Box (X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {pad : Pad G} {aim : Aim G}

theorem probed_state (Δ : Gap G) (s : State G) (c r) : (Δ.state s).probed g c r = s.probed g c r := by
  show (match (s.runs.map Δ.run)[c]?, s.fast.waits.lookup c with
    | some a, some k => (match (k r 0).head g with
      | .send f _ => if f.holds ((s.fast.marks.lookup (a.party, a.transcript)).getD 0) then f.step else Step.commit
      | _ => Step.other)
    | _, _ => Step.other) = _
  rw [List.getElem?_map, State.probed]
  cases s.runs[c]? <;> cases s.fast.waits.lookup c <;> rfl
theorem probed_ideal (s : State G) (Γ w ds n c r) : tests g (ideal s Γ w ds n).2 c r = s.probed g c r := probed_state _ s c r
theorem probed_member (s : State G) (Γ w ds n c r) : tests g (member s Γ w ds n).2 c r = s.probed g c r :=
  (probed_state (g := g) (realGap s Γ (crowds s w ds) n) (ideal s Γ w ds n).2.1 c r).trans (probed_ideal s Γ w ds n c r)

def RetagsP : Prop := ∀ (G : Setup) (α : Type) g pad (aim : Aim G) (pay pay' : α → State G × Bool → ℝ≥0∞) A, G.Ok → Local g pad → Aims aim →
  (∀ a z, pay a z ≤ 1) → (∀ a s, pay a (s, true) = 0) → (∀ a s Γ w ds n, Good s Γ g w ds → ¬ Bad s Γ w ds →
    pay a (member s Γ w ds n).2 ≤ pay' a (ideal s Γ w ds n).2) →
  playP g (plainly pad) aim pay A ≤ playP g (ideally pad) aim.untagged pay' A + G.maxRuns / 2 ^ 337
variable (g) in
def stepOnP (η : Hooks G X) (aim : Aim G) (x : Move G) (z : Z3 G) : PMF (x.Reply × Z3 G) := stepP (modeOn g η aim) (tests g) x z
theorem stepOnP_other (η : Hooks G X) (aim : Aim G) {x : Move G} (h : ∀ c r, x ≠ .online (.peek c r)) (z : Z3 G) :
    stepOnP g η aim x z = stepOn g η aim x z := stepP_other (modeOn g η aim) (tests g) h z
theorem peek_or (x : Move G) : (∃ c r, x = .online (.peek c r)) ∨ ∀ c r, x ≠ .online (.peek c r) := by
  by_cases h : ∃ c r, x = .online (.peek c r)
  exacts [.inl h, .inr fun c r e => h ⟨c, r, e⟩]

section
variable (stays : Stays) (laters : Laters) (entries : Entries) (passes : Passes) (hG : G.Ok) (parts : Parts) (fronts : Fronts)
  (firsts : Firsts) (kept : Kept') (L : Local g pad) (aims : Aims aim)
include stays laters entries passes hG parts fronts firsts kept L aims
theorem step_leP (x : Move G) {F F' : x.Reply × Z3 G → ℝ≥0∞} (B : Bounds g F F') {s Γ w ds} (good : Good s Γ g w ds) :
    avg (unif (Noise G)) (fun n => avg (stepOnP g (plainly pad) aim x (member s Γ w ds n)) F) ≤
      avg (unif (Noise G)) (fun n => avg (stepOnP g (ideally pad) aim.untagged x (ideal s Γ w ds n)) F') + pot s Γ w ds := by
  obtain ⟨c, r, rfl⟩ | h := peek_or x
  · refine le_trans (le_of_eq (congrArg _ (funext fun n => ?_))) ((B.fam (s.probed g c r) s Γ w ds good).trans_eq
      (congrArg (· + _) (congrArg _ (funext fun n => ?_))))
    · exact (Up.mean_pure ..).trans (congrArg (fun y => F (y, _)) (probed_member s Γ w ds n c r))
    · exact ((Up.mean_pure ..).trans (congrArg (fun y => F' (y, _)) (probed_ideal s Γ w ds n c r))).symm
  · simp only [stepOnP_other _ _ h]
    exact step_le stays laters entries passes hG parts fronts firsts kept L aims x B good
theorem family_leP {α : Type} {pay pay' : α → State G × Bool → ℝ≥0∞} (one : ∀ a z, pay a z ≤ 1) (lost : ∀ a s, pay a (s, true) = 0)
    (last : ∀ a s Γ w ds n, Good s Γ g w ds → ¬ Bad s Γ w ds → pay a (member s Γ w ds n).2 ≤ pay' a (ideal s Γ w ds n).2)
    (A : Prog (Move G) Move.Reply α) : ∀ s Γ w ds, Good s Γ g w ds →
    avg (unif (Noise G)) (fun n => Hop.val (stepOnP g (plainly pad) aim) (fun a z => pay a z.2) A (member s Γ w ds n)) ≤
      avg (unif (Noise G)) (fun n => Hop.val (stepOnP g (ideally pad) aim.untagged) (fun a z => pay' a z.2) A (ideal s Γ w ds n)) + pot s Γ w ds := by
  have falls (A : Prog (Move G) Move.Reply α) (z) :
      Hop.val (stepOnP g (plainly pad) aim) (fun a z => pay a z.2) A z ≤ if z.2.2 = true then 0 else 1 := by
    refine val_le_falls (fun z : Z3 G => if z.2.2 = true then 0 else 1) (fun a z => ?_) (fun x z => ?_) A z
    · obtain ⟨w, s, _ | _⟩ := z
      exacts [one .., (lost a s).le]
    · obtain ⟨w, s, _ | _⟩ := z
      · exact Up.mean_le _ fun r _ => by rw [if_neg (show ¬ false = true from nofun)]; split_ifs; exacts [zero_le, le_rfl]
      · refine Up.mean_le _ fun r hr => ?_
        have e : r.2.2.2 = true := by
          obtain ⟨c, y, rfl⟩ | h := peek_or x
          · rw [(PMF.mem_support_pure_iff ..).1 hr]
          · exact lost_step _ _ parts x r (stepOnP_other _ _ h _ ▸ hr)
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
    exact step_leP stays laters entries passes hG parts fronts firsts kept L aims x
      ⟨fun r => (falls ..).trans (by split_ifs; exacts [zero_le, le_rfl]), fun r w s => le_zero_iff.1 ((falls ..).trans_eq (if_pos rfl)), fun r => ih r⟩ good
omit hG L aims in
theorem retagsP_of : RetagsP := fun G α g pad aim pay pay' A hG L aims one lost last => by
  have := family_leP stays laters entries passes hG parts fronts firsts kept L aims one lost last A (GameState.init (G := G)).2 ⟨0, 0, 0, fun _ => False⟩
    World.empty [] ⟨(kept G g hG).1, Nat.zero_le _, ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩, nofun⟩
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
end
theorem retagsP : RetagsP := retagsP_of stays
  (laters_of stays turns (blinds_of enters_holds) (draws_of enters_holds) bumps truth kept_holds)
  (entries_of stays (blinds_of enters_holds) enters_holds kept_holds) (passes firsts_holds kept_holds) MoulinHelped.parts fronts_holds firsts_holds kept_holds
end MoulinHelped.Tags
namespace MoulinHelped
open Classical Shared.Games Moulin.Proof Common Tags
theorem tagsP : TagsP := fun G α g pay A hG fair =>
  retagsP G α g _ _ pay pay A hG (locals G g).2 aims_unguarded fair.most (fun a s => fair.void a _ (.inl rfl)) fun a s Γ w ds n good _ =>
    (fair.seen a _ _ false (lasts_of enters_holds G g s Γ w ds n hG good).1).le
theorem handsSplitP : HandsSplitP := fun G g A hG => by
  have := retagsP G Unit g _ _ (payOn g State.Split) (fun _ _ => 0) (A ()) hG (locals G g).1 aims_ideal
    (fun _ _ => by unfold payOn; split_ifs; exacts [zero_le, le_rfl, zero_le]) (fun _ _ => if_pos rfl) fun _ s Γ w ds n good un =>
      (if_neg nofun).trans_le (if_neg ((lasts_of enters_holds G g s Γ w ds n hG good).2 un)).le
  refine this.trans ((add_le_add (Hop.val_le_falls (fun _ => 0) (fun _ _ => le_rfl) (fun _ _ => (Up.mean_const ..).le) _ _) le_rfl).trans ?_)
  rw [zero_add]
  exact ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two (by decide)) _
end MoulinHelped
