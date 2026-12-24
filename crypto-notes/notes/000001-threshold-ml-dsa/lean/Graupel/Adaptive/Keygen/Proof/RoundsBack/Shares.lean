import Graupel.Adaptive.Keygen.Proof.NetBack.Shares
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Costs
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Gathers
/-! # Part (b) on real messages: the shares of the cells lie inside the forger that makes no guess -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Share
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Moulin.Engine (Crs Trapdoor Q0 distM learning)
open Moulin.Engine.End (stringP plantP lawM_string)
open Graupel.Keygen.Whole (Made lead)
open Net (Seat Base)
open Back (lowered)
open NetBack (Kernel Kernels trapdoors strings total_blind sure_three lowered_eq wins_draws)
open Graupel.Keygen.Links (guesses)
open Rounds (tosses)
open Cost (reduced)
open Back.Gather (low)
open After.Exact
open scoped ENNReal
variable {T N : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {J : Rounds.Joint N} {h : Seat N}
  {A : Rounds.Adversary T J F}

/-! ## The reading of h does not read the trapdoors at h -/
theorem dummy_blind (s π y keep κ) : dummy T loads F J s (update π h y) (· = h) keep κ A = dummy T loads F J s π (· = h) keep κ A := by
  have e (P d b o e z) : deck T loads F J P d b o e z s (update π h y) (· = h) = deck T loads F J P d b o e z s π (· = h) := by
    funext x u
    obtain ⟨t, g, f, l, u⟩ := u
    rcases x with x | (x | x) | (⟨i, x⟩ | ⟨i, x⟩) <;> simp only [deck, total_blind]
  unfold dummy; simp only [e]

/-! ## The cells of one run -/
variable (loads A) in
/-- The run on dummy secrets, up to its last state. -/
def whole (s : Crs (Base N)) (π : Trapdoor (Base N)) (who : Seat N → Prop) (κ : Made) (t : Table) :
    Below T N F ((Forgery types × Rounds.Front J × Finset Party) × Deck J) := do
  let P ← sample (Back.publics t)
  let d : Keygen.Whole.Drawn := ⟨κ, ← sample (unif _), P.coin, ← sample (unif _), ← sample (unif _)⟩
  let b ← (Back.rounding κ.s).elim (pure none) fun x => call (Sum.inl (Sum.inr x))
  let o := Back.offset P (Back.moved t.A t.t κ.s); let e ← sample Wire.Spare.law; let y ← sample tapes
  tabled (carried loads P d (b.getD 0) o e y s π who A)
theorem worth_dummy (U : Back.Under T N F) (u s π who keep κ t) : U.worth (dummy T loads F J s π who keep κ A (t, fun _ => none)) u =
    mean (lawWith (low U) (whole loads A s π who κ t) (fun _ => none, u)) fun r => U.wins
      (if ¬ r.1.2.2.2.2.1 ∧ keep r.1.2.2.2.2.2.desk.fallen then r.1.1.1 else { r.1.1.1 with sig := ⟨[], 0, fun _ => false⟩ }) r.2.2 := by
  have e : dummy T loads F J s π who keep κ A (t, fun _ => none) = aside Keygen.Whole.Stream.dist
      ((fun r => if ¬ r.2.2.2.2.1 ∧ keep r.2.2.2.2.2.desk.fallen then r.1.1 else { r.1.1 with sig := ⟨[], 0, fun _ => false⟩ }) <$>
        whole loads A s π who κ t) := by
    simp only [dummy, whole, carried, map_eq_pure_bind, LawfulMonad.bind_assoc]
  rw [e, Back.Gather.worth_aside]
  exact mean_lawWith_map ..
theorem cells_le (most : N ≤ 128) (U : Back.Under T N F) (u s π who κ t) :
    ∑ h : Seat N with h.val < T, U.worth (dummy T loads F J s π who (lead N · = h.party) κ A (t, fun _ => none)) u ≤
      U.worth (dummy T loads F J s π who (fun _ => True) κ A (t, fun _ => none)) u := by
  simp only [worth_dummy, ← mean_sum]
  refine mean_mono _ fun r _ => (sum_le_sum_of_subset (subset_univ _)).trans ?_
  by_cases e : ∃ h : Seat N, lead N r.1.2.2.2.2.2.desk.fallen = h.party
  · obtain ⟨h, e⟩ := e
    rw [sum_eq_single h (fun j _ ne => (congrArg (U.wins · _) (if_neg fun m => ne (Net.party_inj most (m.2.symm.trans e)))).trans (U.spoilt ..))
      fun m => absurd (mem_univ _) m]
    simp only [e, and_true, le_refl]
  · exact (sum_eq_zero fun j _ => (congrArg (U.wins · _) (if_neg fun m => e ⟨j, m.2⟩)).trans (U.spoilt ..)).trans_le zero_le

/-! ## Means over strings -/
variable (loads c A) in
/-- The chance below the run on dummy secrets, in the mean over these secrets. -/
def below (who : Seat N → Prop) (keep : Finset Party → Prop) (s : Crs (Base N)) (π : Trapdoor (Base N)) : ℝ≥0∞ :=
  mean (given Made.law (·.bit = 1)) fun κ => lowered T N F c κ (dummy T loads F J s π who keep κ A)
theorem below_le_one (who keep s π) : below loads c A who keep s π ≤ 1 := mean_le_one _ fun _ => Back.game_le_one ..
variable (loads c A) in
/-- The same on a string with trapdoors at all places. -/
def full (who : Seat N → Prop) (keep : Finset Party → Prop) : ℝ≥0∞ := mean (stringP (Base N)) fun s =>
  mean (plantP (Base N) (gauss 3.2 0)) fun π => below loads c A who keep (NetBack.planted s π fun _ _ => True) π
theorem full_le_one (who keep) : full loads c A who keep ≤ 1 := mean_le_one _ fun _ => mean_le_one _ fun _ => below_le_one ..
theorem solver_eq (g x) : NetBack.Hop.sure (toTrapdoor T loads F c J h g A x) =
    NetBack.Hop.given' h (below loads c A (· = h) (lead N · = h.party)) g x := by
  unfold toTrapdoor
  rw [sure_three, lawM_string, NetBack.Hop.trapdoors_law]
  simp only [NetBack.Hop.given', below, lowered_eq]
variable (hosts : Hosts) (room : T ≤ N) (most : N ≤ 128) (lt : h.val < T)
include hosts room most lt
theorem gathered (gathers : Gathers) {qH q M m : ℕ} (u : Rounds.Counted T J F A qH q M m) :
    Back.portion T N h.party F c (wired T N loads F c J.late h.party (reduced T loads F c J h A)) ≤
      NetBack.Hop.upTo h (below loads c A (· = h) (lead N · = h.party)) 0 + .ofReal (tosses q m + guesses q M + 2 ^ (-200 : ℝ)) := by
  have one (κ) : lowered T N F c κ (Back.trueAll T N h.party F c (wired T N loads F c J.late h.party (reduced T loads F c J h A)) κ) ≤
      (mean (strings N h) fun y => lowered T N F c κ (dummy T loads F J y.1 y.2 (· = h) (lead N · = h.party) κ A)) +
        .ofReal (tosses q m + guesses q M + 2 ^ (-200 : ℝ)) := by
    obtain ⟨U, μ, keeps, start, host⟩ := hosts T N E F c κ
    simp only [host]
    rw [mean_comm, ← mean_add_const]
    exact mean_mono _ fun y l => gathers T N J loads E F c h A qH q M m κ U y.2 y.1 keeps
      ⟨room, most, (Net.party_val most h).trans_lt lt⟩ (start y l) u
  refine (mean_mono _ fun κ _ => one κ).trans ((mean_add_const ..).trans_le (add_le_add_left (le_of_eq ?_) _))
  rw [mean_comm, strings, mean_bind, lawM_string, NetBack.Hop.trapdoors_law]
  simp only [mean_map, NetBack.Hop.upTo, below, Nat.not_lt_zero, or_false]
theorem widened (widens : Widens) (kernels : Kernels) : NetBack.Hop.upTo h (below loads c A (· = h) (lead N · = h.party)) 32 ≤
    full loads c A (fun _ => True) (lead N · = h.party) + .ofReal (2 ^ (-200 : ℝ)) := by
  have all := kernels N
  rw [lawM_string] at all
  simp only [NetBack.Hop.upTo, Fin.is_lt, or_true]
  refine (mean_le_add_bad _ (B := fun s => ¬ Kernel s) (fun s => mean_le_one _ fun _ => below_le_one ..) fun s _ k =>
    mean_mono _ fun π _ => mean_mono _ fun κ _ => ?_).trans (add_le_add_right all _)
  obtain ⟨U, μ, keeps, start, host⟩ := hosts T N E F c κ
  simp only [host]
  exact mean_mono _ fun y m => widens T N J loads E F h A κ U y.2 y.1 _ π room most lt (start y m) (not_not.1 k)
/-- The share of one cell. -/
theorem share_le (gathers : Gathers) (widens : Widens) (kernels : Kernels) {qH q M m : ℕ} (u : Rounds.Counted T J F A qH q M m) {a : ℝ}
    (rows : ∑ g, learning 16 Q0 6 6 (toTrapdoor T loads F c J h g A) ≤ a) :
    (Back.portion T N h.party F c (wired T N loads F c J.late h.party (reduced T loads F c J h A))).toReal ≤
      (full loads c A (fun _ => True) (lead N · = h.party)).toReal + a + (tosses q m + guesses q M) + 2 * 2 ^ (-200 : ℝ) := by
  have top (g) : NetBack.Hop.upTo h (below loads c A (· = h) (lead N · = h.party)) g ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_le_one _ fun _ => below_le_one ..)
  have plus {x y : ℝ≥0∞} {z : ℝ} (z0 : 0 ≤ z) (t : y ≠ ⊤) (l : x ≤ y + .ofReal z) : x.toReal ≤ y.toReal + z := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t, ENNReal.ofReal_ne_top⟩) l
    rwa [ENNReal.toReal_add t ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal z0] at this
  have a := plus (by unfold tosses guesses; positivity) (top 0) (gathered (A := A) (loads := loads) (c := c) hosts room most lt gathers u)
  have b := NetBack.Hop.rows_le h (φ := below loads c A (· = h) (lead N · = h.party)) (fun s π y => by simp only [below, dummy_blind]) solver_eq
  have d := plus (by positivity) (ne_top_of_le_ne_top ENNReal.one_ne_top (full_le_one ..))
    (widened (A := A) (loads := loads) (c := c) hosts room most lt widens kernels)
  linarith
omit lt in
attribute [local irreducible] Law.Calls Leaves dummy in
/-- All cells. -/
theorem shares_le (ends : Back.Ends) (pos : 1 ≤ T) {qH q M m : ℕ} (u : Rounds.Counted T J F A qH q M m)
    (top : Back.reach (qH + 3 * M) (M + 1) ≤ 2 ^ 256) :
    ∑ h : Seat N with h.val < T, (full loads c A (fun _ => True) (lead N · = h.party)).toReal ≤
      Back.core c (oblivious T loads F c J A) := by
  have c0 : 0 ≤ Back.factor c.late := by unfold Back.factor; split_ifs <;> positivity
  let K (κ : Made) (s π) : Ladder.KeyOnly .rom := (Back.toForger c.late).run
    (NetBack.lower T N F κ (dummy T loads F J (NetBack.planted s π fun _ _ => True) π (fun _ => True) (fun _ => True) κ A))
  have one (κ s π) : lowered T N F c κ (dummy T loads F J (NetBack.planted s π fun _ _ => True) π (fun _ => True) (fun _ => True) κ A) ≤
      .ofReal (Back.factor c.late) * wins (K κ s π) + .ofReal (2 ^ (-197 : ℝ)) := by
    have few (i) := (Back.central_costs pos room most (Back.reseeded_bounded (Cost.dummy_bounded (loads := loads) u
      (NetBack.planted s π fun _ _ => True) π (fun _ => True) (fun _ => True) κ)) (fun _ => ringElement κ.ok) 1 1 1 i).calls
        (c := fun _ => true) Back.marks_le
    exact (ENNReal.ofReal_le_ofReal (ends c.late _ _ (calls_fresh (After.calls_tableless (D := Back.exactly) few))
      (hinted_fresh (hinted_core (Back.central_hinted _))) top (short_fresh (short_core _)))).trans
        (ENNReal.ofReal_add_le.trans (add_le_add_left (ENNReal.ofReal_mul c0).le _))
  have law : wins (oblivious T loads F c J A) = mean (stringP (Base N)) fun s => mean (plantP (Base N) (gauss 3.2 0)) fun π =>
      mean (given Made.law (·.bit = 1)) fun κ => wins (K κ s π) := by
    refine (wins_draw _ fun κ i => Moulin.Engine.draws Moulin.Engine.crs >>= fun s => Moulin.Engine.draws (trapdoors N) >>= fun π => K κ s π i).trans
      (Eq.trans (congrArg (mean _) (funext fun κ => (wins_draws _ fun s i => Moulin.Engine.draws (trapdoors N) >>= fun π => K κ s π i).trans
        (congrArg (mean _) (funext fun s => wins_draws _ (K κ s))))) ?_)
    rw [lawM_string, NetBack.Hop.trapdoors_law, mean_comm]
    exact congrArg _ (funext fun s => mean_comm ..)
  rw [← ENNReal.toReal_sum fun h _ => ne_top_of_le_ne_top ENNReal.one_ne_top (full_le_one ..)]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (mul_nonneg c0 (Env.pr_nonneg ..)) (by positivity)) ?_
  refine le_trans (b := full loads c A (fun _ => True) fun _ => True) ?_ ?_
  · simp only [full, below, ← mean_sum]
    refine mean_mono _ fun s _ => mean_mono _ fun π _ => mean_mono _ fun κ _ => ?_
    obtain ⟨U, μ, keeps, start, host⟩ := hosts T N E F c κ
    simp only [host]
    exact (mean_sum ..).symm.trans_le (mean_mono _ fun y _ => cells_le most U ..)
  · refine (mean_mono _ fun s _ => mean_mono _ fun π _ => mean_mono _ fun κ _ => one κ s π).trans ?_
    simp only [mean_add_const, mean_mul]
    rw [← law]
    exact (add_le_add_left (ENNReal.ofReal_mul c0).ge _).trans (ENNReal.ofReal_add (mul_nonneg c0 (Env.pr_nonneg ..)) (by positivity)).ge
end Graupel.Adaptive.Keygen.RoundsBack.Share
