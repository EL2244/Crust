import Ml87.Glaze.Joined.Proof.Core.Costs
import Ml87.Glaze.Centred.JointTest.Proof.LoopSteps
import Ml87.Glaze.Joined.Proof.Core.LoopRound
import Ml87.Glaze.Centred.JointTest.Proof.MidStep
-- A copy of `Glaze.Joined.Proof.Core.PickLoop` at the constants of ML-DSA-87.
/-! # The middle host against the simulator: the pick loop -/
noncomputable section
namespace Glaze.Game.Joined.Test
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest Core Units Glaze.Game.Joined.Loop
open JointTest.Proof (spread widened three above_three coset_sum given_shift le_widened)
open JointTest.Proof.Loop (smooth_range map_event)
open Finset hiding image
open scoped ENNReal
variable {T : Test} {good : T.Known → Key → Prop} {F : Figures} (meets : T.Meets good F) {κ : T.Known} {k : Key} (hk : good κ k) (ball : Dig → Out)
attribute [local irreducible] writes picked givenPick Rules.pick challenges
variable (κ k)
/-- The plan with the summed response `s`. -/
def withSum (z : T.Plan) (s : Pair) : T.Plan := { z with sum := s }
/-- The planned pick is one that steering can give. -/
def Planned (z : T.Plan) : Prop := ∀ p, z.pick = some p → p.2 = sampleInBall (ball p.1) ∧ Fit p.2
/-- The summed response of a crew, given its images. -/
def target (A : T.Team) (w : T.Member → Option (Common.Vec 8 Fq)) (c : Chal) : PMF Pair :=
  given (spread (widened #(T.crew A) (three (T.dev A) (T.dev₀ A))) (-shifted c (T.off (T.seen κ) A)))
    (image k.1.2 · = ∑ i ∈ T.crew A, (w i).getD 0 + scale c k.pub.2)
/-- The plan after a call `last` that shows the image `w`. -/
def closing (A : T.Team) (z : T.Plan) (i : T.Member) (w : Common.Vec 8 Fq) : T.Plan :=
  { z with images := update z.images i (some w), closed := some (z.pick.map (·.2), T.Others A i (z.images · ≠ none)) }
theorem fake_last (L : ℕ) (A i tw msg shift) (z : T.Plan) (s : Pair) : T.fakeStep κ k ball L A (.last i tw msg shift) (withSum z s) =
    ((fixed ball (z.pick.elim (pure none) fun p => firstSome (T.round (T.seen κ) k.pub A z.toShot shift p) L)).bind
      fun o => o.elim (inside.map (·, z.values, 0)) PMF.pure).map fun a =>
        ((some a.1, T.writes A k.pub msg (cells a.1 + shift) a.2.1), withSum (closing A z i a.1) a.2.2) := by
  rw [fakeStep, fake, PMF.map_bind]
  simp only [fixed_bind, writes]
  refine congrArg _ (funext fun o => ?_)
  cases o
  · simp only [Option.elim, fixed_map, fixed_sample]; rfl
  · rfl
theorem target_closing {A} {z : T.Plan} {i} (hi : i ∈ T.crew A) (no : z.images i = none) (p : Dig × Chal) (w : Common.Vec 8 Fq) :
    target κ k A (update z.images i (some w)) p.2 = given (wide T (T.seen κ) A p) (solved T k.pub A z.toShot p · = w) := by
  have e : ∑ l ∈ T.crew A, (update z.images i (some w) l).getD 0 = w + ∑ l ∈ T.crew A, (z.images l).getD 0 := by
    rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hi, update_self, no, Option.getD_some, Option.getD_none, zero_add]
    exact congrArg _ (sum_congr rfl fun l hl => by rw [update_of_ne (ne_of_mem_erase hl)])
  rw [target, e]
  simp only [solved, sub_eq_iff_eq_add]; rfl
/-- A draw, and then the same draw given a function of it. -/
theorem split_given {α β γ : Type} (S : PMF α) (f : α → β) (φ : β → α → γ) :
    (S.map f).bind (fun c => (given S (f · = c)).map (φ c)) = S.map fun s => φ (f s) s := ext_mean fun g => by
  rw [mean_map, JointTest.Test.View.mean_split S f fun c s => g (φ c s), mean_bind, mean]
  exact tsum_congr fun c => by rw [map_event, mean_map]
variable {κ k}
include meets hk in
/-- **A release.** The sum of the nonces on their cosets, with the key's part, against the summed response. -/
theorem release_ratio (A : T.Team) (w : T.Member → Option (Common.Vec 8 Fq)) (c : Chal) :
    RatioLe (.ofReal (smoothFactor F.η) ^ F.h)
      ((T.onCosets κ k A c fun i => (w i).getD 0).map fun y => ∑ i, y i + shifted c k.2) (target κ k A w c) := by
  obtain ⟨-, -, -, -, -, -, h0, h1, s1, s2, s0⟩ := meets.ranges
  obtain ⟨some, few⟩ := meets.crews A
  have : Nonempty (T.crew A) := some.to_subtype
  have p1 := two_pos.trans_le (s1 A); have p2 := two_pos.trans_le (s2 A)
  have r := (coset_sum h0 (by linarith) p1 p2 (above_three (s0 A)) (meets.even κ k hk A) (fun i : T.crew A => -shifted c (T.rest κ k.2 A i))
    fun i => (w i).getD 0).map (· + shifted c k.2)
  rw [given_shift ((le_widened (above_three (s0 A)) p1 p2 Fintype.card_pos).wide (by positivity) (by positivity)), PMF.map_comp, Fintype.card_coe,
    sum_coe_sort (T.crew A) fun i => (w i).getD 0, sum_coe_sort (T.crew A) fun i => -shifted c (T.rest κ k.2 A i)] at r
  have centre : ∑ i ∈ T.crew A, -shifted c (T.rest κ k.2 A i) + real (shifted c k.2) = -shifted c (T.off (T.seen κ) A) := by
    let f : RealPair →+ RealPair := .mk' (shifted c) fun x y => Prod.ext (Common.scale_add ..) (Common.scale_add ..)
    have e : real (shifted c k.2) = f (real k.2) := Prod.ext (funext (cast_scale c _)) (funext (cast_scale c _))
    rw [sum_neg_distrib, e]
    show -∑ i ∈ T.crew A, f (T.rest κ k.2 A i) + _ = -f _
    rw [← map_sum, meets.sums κ k hk, map_add]; abel
  rw [centre, show image k.1.2 (shifted c k.2) = scale c k.pub.2 from image_scale ..] at r
  exact r.mono (pow_le_pow_right' (ENNReal.one_le_ofReal.2 (smooth_range h0 h1).1) few)

/-- The factor of the loop, and the factor of a release. -/
def atLast (F : Figures) (L : ℕ) : ℝ≥0∞ := .ofReal (smoothFactor F.η) ^ 2 / .ofReal (1 - Real.exp (-L / 262400))
def atRelease (F : Figures) : ℝ≥0∞ := .ofReal (smoothFactor F.η) ^ F.h
/-- The attempts that are not closed, and the factor that a block may still spend. -/
def unclosed (y : T.Blk T.Plan) : Finset ℕ := {n ∈ range (T.size y.1.team) | (y.2 n).closed = none}
def budget (F : Figures) (L : ℕ) (y : T.Blk T.Plan) : ℝ≥0∞ := (if y.1.released then 1 else atRelease F) * atLast F L ^ #(unclosed y)
/-- The plans with the hidden sums `s`. -/
def summed' (y : T.Blk T.Plan) (s : ℕ → Pair) : Option (T.Blk T.Plan) := some (y.1, fun n => withSum (y.2 n) (s n))
variable (F κ k) in
/-- The plans of the middle host, and the same plans in the simulator with hidden sums. -/
def Match (L : ℕ) : Option (T.Blk T.Plan) → ℝ≥0∞ → PMF (Option (T.Blk T.Plan)) → Prop
  | none, K, P => 1 ≤ K ∧ P = .pure none
  | some y, K, P => budget F L y ≤ K ∧ (∀ n, Planned ball (y.2 n)) ∧ ∃ S : PMF (ℕ → Pair), P = S.map (summed' y) ∧
      (¬ y.1.released → ∀ n c, (y.2 n).closed = some (some c, True) → (∀ i ∈ T.crew y.1.team, (y.2 n).images i ≠ none) ∧ S.map (· n) = target κ k y.1.team (y.2 n).images c)
theorem cap_pos {L : ℕ} (hL : 0 < L) : 0 < 1 - Real.exp (-L / 262400) :=
  sub_pos.2 (Real.exp_lt_one_iff.2 (by have : (0 : ℝ) < L := Nat.cast_pos.2 hL; linarith))
theorem summed_update (y : T.Blk T.Plan) (x : T.Act) (n : ℕ) (t : T.Plan) (s : ℕ → Pair) :
    summed' (y.1.after x, update y.2 n t) s = some (y.1.after x, update (fun m => withSum (y.2 m) (s m)) n (withSum t (s n))) := by
  refine congrArg (fun f => some (y.1.after x, f)) (funext fun m => ?_)
  by_cases e : m = n
  · rw [e, update_self]; exact congrArg (withSum · _) (update_self ..)
  · rw [update_of_ne e]; exact congrArg (withSum · _) (update_of_ne e ..)
theorem unclosed_update (y : T.Blk T.Plan) (x : T.Act) (n : ℕ) {t : T.Plan} (e : t.closed = (y.2 n).closed) : unclosed (y.1.after x, update y.2 n t) = unclosed y := by
  refine filter_congr fun m _ => ?_
  by_cases c : m = n
  · subst c; simp only [update_self, e]
  · simp only [update_of_ne c]
theorem unclosed_close (y : T.Blk T.Plan) (x : T.Act) {n : ℕ} (l : n < T.size y.1.team) (o : (y.2 n).closed = none) {t : T.Plan} (e : t.closed ≠ none) :
    #(unclosed (y.1.after x, update y.2 n t)) + 1 = #(unclosed y) := by
  rw [← card_erase_add_one (s := unclosed y) (a := n) (mem_filter.2 ⟨mem_range.2 l, o⟩)]
  refine congrArg (#· + 1) (Finset.ext fun m => ?_)
  by_cases c : m = n
  · subst c; simp [unclosed, e]
  · simp [unclosed, c, Head.after]
/-- An allowed call, from the steps to the units. -/
theorem allowed {L : ℕ} {c : (x : T.Call) → Shows x.Reply → ℝ≥0∞} {b n : ℕ} {x : T.Act} {y : T.Blk T.Plan} (ok : n < T.size y.1.team ∧ y.1.Allows n (y.2 n).toShot x)
    (S : PMF (ℕ → Pair)) {B : Type} (p : PMF B) (r : B → Shows (Option x.Ans)) (t : B → T.Plan) (G : B → PMF (ℕ → Pair)) {f K K' : ℝ≥0∞}
    (mid : (T.midStep κ k ball y.1.team x (y.2 n)).map (fun a => (a.1.1, a.2)) = p.map fun a => (r a, t a)) (pay : K' * f ≤ K) (free : ∀ r, c (.act b n x) r = 1)
    (rel : ∀ a ∈ p.support, Match F κ k ball L (some (y.1.after x, update y.2 n (t a))) K' ((G a).map (summed' (y.1.after x, update y.2 n (t a)))))
    (ratio : RatioLe f (p.bind fun a => (G a).map fun s => (r a, update (fun m => withSum (y.2 m) (s m)) n (withSum (t a) (s n))))
      (S.bind fun s => (T.fakeStep κ k ball L y.1.team x (withSum (y.2 n) (s n))).map fun a => (a.1, update (fun m => withSum (y.2 m) (s m)) n a.2))) :
    ∃ (B : Type) (p : PMF B) (g : B → Shows (Call.act b n x).Reply × Option (T.Blk T.Plan)) (G : B → PMF (Option (T.Blk T.Plan))) (f K' : ℝ≥0∞),
      T.shows (T.midUnit κ k ball) (.act b n x) (some y) = p.map g ∧ (∀ a ∈ p.support, K' * f ≤ K * c (.act b n x) (g a).1 ∧ Match F κ k ball L (g a).2 K' (G a)) ∧
      RatioLe f (p.bind fun a => (G a).map ((g a).1, ·)) ((S.map (summed' y)).bind (T.fakeUnit κ k ball L (.act b n x))) := by
  refine ⟨B, p, fun a => (r a, some (y.1.after x, update y.2 n (t a))), _, f, K', ?_, fun a ha => ⟨by rw [free, mul_one]; exact pay, rel a ha⟩, ?_⟩
  · have := congrArg (PMF.map fun a => (a.1, some (y.1.after x, update y.2 n a.2))) mid
    rw [PMF.map_comp, PMF.map_comp] at this
    rw [shows, midUnit, unit, if_pos ok, PMF.map_comp]
    exact this
  · have := ratio.map fun a => (a.1, some (y.1.after x, a.2))
    rw [PMF.map_bind, PMF.map_bind] at this
    rw [PMF.bind_map]
    simp only [PMF.map_comp] at this ⊢
    have e : T.fakeUnit κ k ball L (.act b n x) ∘ summed' y = fun s =>
        (T.fakeStep κ k ball L y.1.team x (withSum (y.2 n) (s n))).map fun a => (a.1, some (y.1.after x, update (fun m => withSum (y.2 m) (s m)) n a.2)) := funext fun s => if_pos ok
    rw [e]
    simpa only [comp_def, summed_update] using this
include meets
theorem one_le_smooth : 1 ≤ smoothFactor F.η := (smooth_range meets.ranges.2.2.2.2.2.2.1 meets.ranges.2.2.2.2.2.2.2.1).1
theorem one_le_atLast (L : ℕ) : 1 ≤ atLast F L := by
  rw [atLast, div_eq_mul_inv]
  exact one_le_mul (one_le_pow₀ (ENNReal.one_le_ofReal.2 (one_le_smooth meets)))
    (ENNReal.one_le_inv.2 (ENNReal.ofReal_le_one.2 (sub_le_self _ (Real.exp_pos _).le)))
theorem one_le_atRelease : 1 ≤ atRelease F := one_le_pow₀ (ENNReal.one_le_ofReal.2 (one_le_smooth meets))
theorem one_le_budget (L : ℕ) (y : T.Blk T.Plan) : 1 ≤ budget F L y := by
  refine one_le_mul ?_ (one_le_pow₀ (one_le_atLast meets L))
  split_ifs
  exacts [le_rfl, one_le_atRelease meets]
theorem loop_eq {L : ℕ} (hL : 0 < L) : ENNReal.ofReal (loopFactor F L) = atRelease F * atLast F L := by
  have := one_le_smooth meets
  rw [loopFactor, show (2 ^ 18 + 2 ^ 8 : ℝ) = 262400 by norm_num, ENNReal.ofReal_div_of_pos (cap_pos hL), ENNReal.ofReal_pow (by linarith), pow_add, mul_div_assoc]
  rfl
theorem one_le_loopFactor {L : ℕ} (hL : 0 < L) : 1 ≤ loopFactor F L :=
  ENNReal.one_le_ofReal.1 (loop_eq meets hL ▸ one_le_mul (one_le_atRelease meets) (one_le_atLast meets L))
end Glaze.Game.Joined.Test
