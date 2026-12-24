import Graupel.Adaptive.Keygen.Proof.NetBack.Plan
import Graupel.Adaptive.Keygen.Proof.NetBack.Hops
import Graupel.Adaptive.Keygen.Proof.NetBack.Costs
import Graupel.Adaptive.Keygen.Proof.Back.Join
import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Sum
/-! # Part (b) on the lattice engine: the shares of the cells lie inside the forger that makes no guess -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Moulin.Engine (Crs Trapdoor Q0 distM learning)
open Moulin.Engine.End (stringP plantP lawM_string)
open Graupel.Keygen.Whole (Made lead)
open Net (Seat Base)
open Back (lowered)
open Back.Gather (low)
open After.Exact
open scoped ENNReal
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N}
  {A : Net.Padded.Adversary T N D F}

/-! ## The reading of h does not read the trapdoors at h -/
theorem total_blind (s : Crs (Base N)) (π : Trapdoor (Base N)) (y) : total s (update π h y) (· = h) = total s π (· = h) := by
  funext w f C d
  refine congrArg (List.findSome? · _) (funext fun j => ?_)
  by_cases e : j = h
  · subst e
    have key (V x) : otherKey s (update π j y) V j x = otherKey s π V j x := by
      have : ∀ g, ∑ i with i ≠ j, ∑ e, (update π j y i g).1 e * V (.line (.ua i e)) = ∑ i with i ≠ j, ∑ e, (π i g).1 e * V (.line (.ua i e)) :=
        fun g => sum_congr rfl fun i m => by rw [update_of_ne (mem_filter.1 m).2]
      simp only [otherKey, this]
    have phase (V x) : otherPhase s (update π j y) V j x = otherPhase s π V j x := funext fun i => by rw [otherPhase, key, otherPhase]
    have short (V x) : Short s (update π j y) V j x = Short s π V j x := by rw [Short, Short, key, phase]
    simp only [short, phase]
  · have stop {β : Type} {_ : Decidable False} (g : Unit → Option β) : (guard False >>= g) = none := by rw [guard, if_neg not_false]; rfl
    simp only [e, false_and, stop]
theorem dummy_blind (s π y keep κ) : dummy T N loads D F n s (update π h y) (· = h) keep κ A = dummy T N loads D F n s π (· = h) keep κ A := by
  have e (P d b o) : answer T N loads D F n P d b o s (update π h y) (· = h) = answer T N loads D F n P d b o s π (· = h) := by
    unfold answer; rw [total_blind]
  unfold dummy; simp only [e]

/-! ## The cells of one run -/
variable (loads n A) in
/-- The run on dummy secrets, up to its last state. -/
def whole (s : Crs (Base N)) (π : Trapdoor (Base N)) (who : Seat N → Prop) (κ : Made) (t : Table) : Under T N F (Forgery types × Stage N D) := do
  let P ← sample (Back.publics t)
  let d : Keygen.Whole.Drawn := ⟨κ, ← sample (unif _), P.coin, ← sample (unif _), ← sample (unif _)⟩
  let b ← (Back.rounding κ.s).elim (pure none) fun x => call (Sum.inl (Sum.inl (Sum.inr x)))
  let o := Back.offset P (Back.moved t.A t.t κ.s); let f ← sample (Back.fitted D); let x ← sample (unif _)
  (A s).serve (answer T N loads D F n P d (b.getD 0) o s π who) ⟨⟨fun _ => [], [], fun _ => [], false⟩, fun _ => [],
    .start (Back.carrier N o), 0, 0, ⟨fun j => (f j).2, .start (fun j => (f j).1) x 0, ∅⟩, false⟩
theorem worth_dummy (U : Back.Under T N F) (u s π who keep κ t) : U.worth (dummy T N loads D F n s π who keep κ A (t, fun _ => none)) u =
    mean (lawWith (under (low U) (keeps (laws (fun _ => unif _) fun _ => unif _))) (whole loads n A s π who κ t) (fun _ => none, fun _ => none, u))
      fun r => U.wins (if ¬ r.1.2.lost ∧ keep r.1.2.desk.fallen then r.1.1 else { r.1.1 with sig := ⟨[], 0, fun _ => false⟩ }) r.2.2.2 := by
  have e : dummy T N loads D F n s π who keep κ A (t, fun _ => none) = aside Keygen.Whole.Stream.dist (aside (laws (fun _ => unif _) fun _ => unif _)
      ((fun r => if ¬ r.2.lost ∧ keep r.2.desk.fallen then r.1 else { r.1 with sig := ⟨[], 0, fun _ => false⟩ }) <$> whole loads n A s π who κ t)) := by
    simp only [dummy, whole, map_eq_pure_bind, LawfulMonad.bind_assoc]
  rw [e, Back.Gather.worth_aside]
  exact (mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans (mean_lawWith_map ..))
theorem cells_le (most : N ≤ 128) (U : Back.Under T N F) (u s π who κ t) :
    ∑ h : Seat N with h.val < T, U.worth (dummy T N loads D F n s π who (lead N · = h.party) κ A (t, fun _ => none)) u ≤
      U.worth (dummy T N loads D F n s π who (fun _ => True) κ A (t, fun _ => none)) u := by
  simp only [worth_dummy, ← mean_sum]
  refine mean_mono _ fun r _ => (sum_le_sum_of_subset (subset_univ _)).trans ?_
  by_cases e : ∃ h : Seat N, lead N r.1.2.desk.fallen = h.party
  · obtain ⟨h, e⟩ := e
    rw [sum_eq_single h (fun j _ ne => (congrArg (U.wins · _) (if_neg fun m => ne (Net.party_inj most (m.2.symm.trans e)))).trans (U.spoilt ..))
      fun m => absurd (mem_univ _) m]
    simp only [e, and_true, le_refl]
  · exact (sum_eq_zero fun j _ => (congrArg (U.wins · _) (if_neg fun m => e ⟨j, m.2⟩)).trans (U.spoilt ..)).trans_le zero_le

/-! ## Means over strings -/
variable (loads c n A) in
/-- The chance below the run on dummy secrets, in the mean over these secrets. -/
def below (who : Seat N → Prop) (keep : Finset Party → Prop) (s : Crs (Base N)) (π : Trapdoor (Base N)) : ℝ≥0∞ :=
  mean (given Made.law (·.bit = 1)) fun κ => lowered T N F c κ (dummy T N loads D F n s π who keep κ A)
theorem below_le_one (who keep s π) : below loads c n A who keep s π ≤ 1 := mean_le_one _ fun _ => Back.game_le_one ..
variable (loads c n A) in
/-- The same on a string with trapdoors at all places. -/
def full (who : Seat N → Prop) (keep : Finset Party → Prop) : ℝ≥0∞ := mean (stringP (Base N)) fun s =>
  mean (plantP (Base N) (gauss 3.2 0)) fun π => below loads c n A who keep (planted s π fun _ _ => True) π
theorem full_le_one (who keep) : full loads c n A who keep ≤ 1 := mean_le_one _ fun _ => mean_le_one _ fun _ => below_le_one ..
theorem sure_three {α β γ : Type} (μ : PMF α) (p : Moulin.Engine.M β) (q : Moulin.Engine.M γ) (f : α → β → γ → Closed Bool) :
    Hop.sure (sample μ >>= fun a => Moulin.Engine.draws p >>= fun b => Moulin.Engine.draws q >>= fun d => f a b d) =
      mean (distM 0 p) fun b => mean (distM 0 q) fun d => mean μ fun a => Hop.sure (f a b d) := by
  refine (PMF.bind_apply ..).trans ((congrArg (mean _) (funext fun a => (Hop.sure_draws ..).trans (congrArg (mean _)
    (funext fun b => Hop.sure_draws ..)))).trans ((mean_comm ..).trans (congrArg _ (funext fun b => mean_comm ..))))
theorem chance_eq {I Q α : Type} {R : Q → Type} (Γ : Common.Game I R α) (B) :
    .ofReal (Γ.chance B) = Hop.sure (Γ.run B ()) := ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)
theorem lowered_eq (κ B) : lowered T N F c κ B = Hop.sure ((Back.judge c.late).run (lower T N F κ B) ()) := by
  rw [lowered, lower]; exact chance_eq ..
theorem solver_eq (g x) : Hop.sure (toTrapdoor T N loads D F c n h g A x) =
    Hop.given' h (below loads c n A (· = h) (lead N · = h.party)) g x := by
  unfold toTrapdoor
  rw [sure_three, lawM_string, Hop.trapdoors_law]
  simp only [Hop.given', below, lowered_eq]
variable (hosts : Back.Hosts) (room : T ≤ N) (most : N ≤ 128) (lt : h.val < T)
include hosts room most lt
theorem gathered (gathers : Gathers) : Back.portion T N h.party F c (soloist T N loads D F c 1 h A) ≤
    Hop.upTo h (below loads c 1 A (· = h) (lead N · = h.party)) 0 + .ofReal (2 ^ (-200 : ℝ)) := by
  have one (κ) : lowered T N F c κ (Back.trueAll T N h.party F c (soloist T N loads D F c 1 h A) κ) ≤ (mean (strings N h) fun y =>
      lowered T N F c κ (dummy T N loads D F 1 y.1 y.2 (· = h) (lead N · = h.party) κ A)) + .ofReal (2 ^ (-200 : ℝ)) := by
    obtain ⟨U, μ, start, host⟩ := hosts T N E F c κ
    simp only [host]
    rw [mean_comm, ← mean_add_const]
    refine mean_mono _ fun y m => ?_
    simpa only [Nat.cast_one, one_mul, soloist] using gathers T N loads D E F c 1 h A κ U y.2 y.1 rfl room most lt (start y m)
  refine (mean_mono _ fun κ _ => one κ).trans ((mean_add_const ..).trans_le (add_le_add_left (le_of_eq ?_) _))
  rw [mean_comm, strings, mean_bind, lawM_string, Hop.trapdoors_law]
  simp only [mean_map, Hop.upTo, below, Nat.not_lt_zero, or_false]
theorem widened (widens : Widens) (kernels : Kernels) : Hop.upTo h (below loads c n A (· = h) (lead N · = h.party)) 32 ≤
    full loads c n A (fun _ => True) (lead N · = h.party) + .ofReal (2 ^ (-200 : ℝ)) := by
  have all := kernels N
  rw [lawM_string] at all
  simp only [Hop.upTo, Fin.is_lt, or_true]
  refine (mean_le_add_bad _ (B := fun s => ¬ Kernel s) (fun s => mean_le_one _ fun _ => below_le_one ..) fun s _ k =>
    mean_mono _ fun π _ => mean_mono _ fun κ _ => ?_).trans (add_le_add_right all _)
  obtain ⟨U, μ, start, host⟩ := hosts T N E F c κ
  simp only [host]
  exact mean_mono _ fun y m => widens T N loads D E F n h A κ U y.2 y.1 _ π room most lt (start y m) (not_not.1 k)
/-- The share of one cell. -/
theorem share_le (gathers : Gathers) (widens : Widens) (kernels : Kernels) {a : ℝ}
    (rows : ∑ g, learning 16 Q0 6 6 (toTrapdoor T N loads D F c 1 h g A) ≤ a) :
    (Back.portion T N h.party F c (soloist T N loads D F c 1 h A)).toReal ≤
      (full loads c 1 A (fun _ => True) (lead N · = h.party)).toReal + a + (1 + 1) * 2 ^ (-200 : ℝ) := by
  have top (g) : Hop.upTo h (below loads c 1 A (· = h) (lead N · = h.party)) g ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_le_one _ fun _ => below_le_one ..)
  have plus {x y : ℝ≥0∞} (t : y ≠ ⊤) (l : x ≤ y + .ofReal (2 ^ (-200 : ℝ))) : x.toReal ≤ y.toReal + 2 ^ (-200 : ℝ) := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t, ENNReal.ofReal_ne_top⟩) l
    rwa [ENNReal.toReal_add t ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at this
  have a := plus (top 0) (gathered (A := A) (loads := loads) (c := c) hosts room most lt gathers)
  have b := Hop.rows_le h (φ := below loads c 1 A (· = h) (lead N · = h.party)) (fun s π y => by simp only [below, dummy_blind]) solver_eq
  have d := plus (ne_top_of_le_ne_top ENNReal.one_ne_top (full_le_one ..))
    (widened (A := A) (loads := loads) (c := c) (n := 1) hosts room most lt widens kernels)
  linarith
omit hosts room most lt in
theorem wins_draws {α : Type} (p : Moulin.Engine.M α) (B : α → Ladder.KeyOnly .rom) :
    wins (fun i => Moulin.Engine.draws p >>= fun a => B a i) = mean (distM 0 p) fun a => wins (B a) := by
  induction p with
  | ret a => exact (mean_pure a fun a => wins (B a)).symm
  | coin m k ih => exact (wins_draw _ fun j i => Moulin.Engine.draws (k j) >>= fun a => B a i).trans ((congrArg (mean _) (funext ih)).trans (mean_bind ..).symm)
  | ask x k ih =>
    cases x with
    | hash y => exact ih _
    | gauss a b => exact (wins_draw _ fun j i => Moulin.Engine.draws (k j) >>= fun a => B a i).trans ((congrArg (mean _) (funext ih)).trans (mean_bind ..).symm)
    | pick μ => exact (wins_draw _ fun j i => Moulin.Engine.draws (k j) >>= fun a => B a i).trans ((congrArg (mean _) (funext ih)).trans (mean_bind ..).symm)
omit lt in
attribute [local irreducible] Law.Calls Leaves dummy in
/-- All cells. -/
theorem shares_le (ends : Back.Ends) (pos : 1 ≤ T) {qH M : ℕ} (u : Net.Padded.Counted T N D F A qH M)
    (top : Back.reach (qH + 6 * M) (M + 1) ≤ 2 ^ 256) :
    ∑ h : Seat N with h.val < T, (full loads c n A (fun _ => True) (lead N · = h.party)).toReal ≤
      Back.core c (oblivious T N loads D F c n A) := by
  have c0 : 0 ≤ Back.factor c.late := by unfold Back.factor; split_ifs <;> positivity
  let K (κ : Made) (s π) : Ladder.KeyOnly .rom := (Back.toForger c.late).run
    (lower T N F κ (dummy T N loads D F n (planted s π fun _ _ => True) π (fun _ => True) (fun _ => True) κ A))
  have one (κ s π) : lowered T N F c κ (dummy T N loads D F n (planted s π fun _ _ => True) π (fun _ => True) (fun _ => True) κ A) ≤
      .ofReal (Back.factor c.late) * wins (K κ s π) + .ofReal (2 ^ (-197 : ℝ)) := by
    have few (i) := (Back.central_costs pos room most (Back.reseeded_bounded (dummy_bounded (loads := loads) (n := n) u
      (planted s π fun _ _ => True) π (fun _ => True) (fun _ => True) κ)) (fun _ => ringElement κ.ok) 1 1 1 i).calls
        (c := fun _ => true) Back.marks_le
    exact (ENNReal.ofReal_le_ofReal (ends c.late _ _ (calls_fresh (After.calls_tableless (D := Back.exactly) few))
      (hinted_fresh (hinted_core (Back.central_hinted _))) top (short_fresh (short_core _)))).trans
        (ENNReal.ofReal_add_le.trans (add_le_add_left (ENNReal.ofReal_mul c0).le _))
  have law : wins (oblivious T N loads D F c n A) = mean (stringP (Base N)) fun s => mean (plantP (Base N) (gauss 3.2 0)) fun π =>
      mean (given Made.law (·.bit = 1)) fun κ => wins (K κ s π) := by
    refine (wins_draw _ fun κ i => Moulin.Engine.draws Moulin.Engine.crs >>= fun s => Moulin.Engine.draws (trapdoors N) >>= fun π => K κ s π i).trans
      (Eq.trans (congrArg (mean _) (funext fun κ => (wins_draws _ fun s i => Moulin.Engine.draws (trapdoors N) >>= fun π => K κ s π i).trans
        (congrArg (mean _) (funext fun s => wins_draws _ (K κ s))))) ?_)
    rw [lawM_string, Hop.trapdoors_law, mean_comm]
    exact congrArg _ (funext fun s => mean_comm ..)
  rw [← ENNReal.toReal_sum fun h _ => ne_top_of_le_ne_top ENNReal.one_ne_top (full_le_one ..)]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (mul_nonneg c0 (Env.pr_nonneg ..)) (by positivity)) ?_
  refine le_trans (b := full loads c n A (fun _ => True) fun _ => True) ?_ ?_
  · simp only [full, below, ← mean_sum]
    refine mean_mono _ fun s _ => mean_mono _ fun π _ => mean_mono _ fun κ _ => ?_
    obtain ⟨U, μ, start, host⟩ := hosts T N E F c κ
    simp only [host]
    exact (mean_sum ..).symm.trans_le (mean_mono _ fun y _ => cells_le most U ..)
  · refine (mean_mono _ fun s _ => mean_mono _ fun π _ => mean_mono _ fun κ _ => one κ s π).trans ?_
    simp only [mean_add_const, mean_mul]
    rw [← law]
    exact (add_le_add_left (ENNReal.ofReal_mul c0).ge _).trans (ENNReal.ofReal_add (mul_nonneg c0 (Env.pr_nonneg ..)) (by positivity)).ge
end Graupel.Adaptive.Keygen.NetBack
