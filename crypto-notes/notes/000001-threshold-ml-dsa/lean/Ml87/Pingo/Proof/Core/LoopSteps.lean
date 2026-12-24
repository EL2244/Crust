import Ml87.Pingo.Proof.Core.LoopRound
import Ml87.Glaze.Common.Tools.Ring
-- A copy of `Ml87.Glaze.JointTest.Proof.LoopSteps` with the bits of a cell free.
/-! # The steps of the middle host and of the simulator, side by side -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Ml87.Pingo.Proof.Loop
open _root_.JointTest hiding Test Rules cells summed Forges ForgerCalls CellsUniform
open Common Common.KeyOnly Function Classical Ml87.Pingo.Test _root_.JointTest.Proof.Loop
open _root_.JointTest.Proof hiding high_injective high_rare pick_fit pick_none pick_first inside_cells inside_low fixed_picking picked_some picked_none cellsUniform card_cell cells_uniform cell_high
open Finset hiding image
open scoped ENNReal
variable {T : Test} [T.Sized] (κ : T.Known) (k : Key) (ball : Dig → Out)

/-- The plan with the summed response `s`. -/
def withSum (z : T.Plan) (s : Pair) : T.Plan := { z with sum := s }
/-- The planned pick is one that steering can give. -/
def Planned (z : T.Plan) : Prop := ∀ p, z.ahead.bind (·.pick) = some p → p.2 = sampleInBall (ball p.1) ∧ Fit p.2
/-- The summed response of a crew, given its images. -/
def target (A : T.Team) (w : T.Member → Option (Common.Vec 8 Fq)) (c : Chal) : PMF Pair :=
  given (around (widened #(T.crew A) (T.dev A)) (-shifted c (T.off (T.seen κ) A)))
    (image k.1.2 · = ∑ i ∈ T.crew A, (w i).getD 0 + scale c k.pub.2)
/-- The calls on which both hosts run the same step. -/
def Quiet : T.Act → Prop | .last .. | .release _ => False | _ => True

theorem fake_toss (L : ℕ) (e : T.Entries) (z : T.Plan) : T.fakeStep κ k ball L (.toss e) z =
    if z.shown ≠ none then (T.toss z.team).map fun ω => ((some ω, []), { z with tossed := some (e, ω) })
    else (fixed ball (T.picking z.team k.pub)).bind fun a =>
      (a.1.elim (do pure (← T.toss z.team, (← T.total z.team).1)) fun p => T.tilted z.team e p.2).map fun b =>
        ((some b.1, []), { z with tossed := some (e, b.1), ahead := some ⟨a.1, a.2, b.2⟩ }) := by
  rw [fakeStep, fake]
  split_ifs
  · rfl
  · rw [fixed_bind]; rfl
theorem fake_draw (L : ℕ) (i tw) (z : T.Plan) : T.fakeStep κ k ball L (.draw i tw) z =
    inside.map fun w => ((some w, []), { z with images := update z.images i (some w) }) := rfl
theorem fake_score (L : ℕ) (i c) (z : T.Plan) : T.fakeStep κ k ball L (.score i c) z =
    if z.Others i (z.scored · ≠ none) then (z.ahead.elim ((T.total z.team).map (·.1)) fun a => PMF.pure a.v).map fun v =>
      ((some v, []), { z with scored := update z.scored i (some c), shown := some v })
    else PMF.pure ((none, []), { z with scored := update z.scored i (some c) }) := by
  rw [fakeStep, fake]
  split_ifs
  · rw [fixed_bind]
    cases z.ahead
    · rw [Option.elim, fixed_map, fixed_sample]; rfl
    · rfl
  · rfl
theorem mid_quiet {x : T.Act} (hx : Quiet x) (z : T.Plan) :
    T.midStep κ k ball x z = (T.fakeStep κ k ball 0 x z).map fun r => ((r.1, 0, False), r.2) := by
  cases x <;> first | rfl | exact hx.elim
theorem fake_quiet {x : T.Act} (hx : Quiet x) (L : ℕ) (z : T.Plan) (s : Pair) :
    T.fakeStep κ k ball L x (withSum z s) = (T.fakeStep κ k ball 0 x z).map fun r => (r.1, withSum r.2 s) := by
  cases x with
  | start A => exact (PMF.pure_map (fun r : (Act.start A).Shows × T.Plan => (r.1, withSum r.2 s)) (((), []), z)).symm
  | toss e =>
    rw [fake_toss, fake_toss]
    by_cases c : z.shown ≠ none
    · rw [if_pos c, if_pos (show (withSum z s).shown ≠ none from c), PMF.map_comp]; rfl
    · rw [if_neg c, if_neg (show ¬ (withSum z s).shown ≠ none from c), PMF.map_bind]
      simp only [PMF.map_comp]; rfl
  | draw i tw => rw [fake_draw, fake_draw, PMF.map_comp]; rfl
  | score i c =>
    rw [fake_score, fake_score]
    by_cases c : z.Others i (z.scored · ≠ none)
    · rw [if_pos c, if_pos (show (withSum z s).Others i ((withSum z s).scored · ≠ none) from c), PMF.map_comp]; rfl
    · rw [if_neg c, if_neg (show ¬ (withSum z s).Others i ((withSum z s).scored · ≠ none) from c), PMF.pure_map]; rfl
  | last => exact hx.elim
  | release => exact hx.elim
theorem quiet_keeps {x : T.Act} (hx : Quiet x) {z : T.Plan} (ok : z.Allows x) (pl : Planned ball z) {r}
    (hr : r ∈ (T.fakeStep κ k ball 0 x z).support) : r.2.closed = z.closed ∧ r.2.released = z.released ∧ r.2.team = z.team ∧
      Planned ball r.2 ∧ (r.2.images = z.images ∨ ∃ i ∈ T.crew z.team, z.images i = none) := by
  cases x with
  | start A => exact ok.elim
  | toss e =>
    rw [fake_toss] at hr
    split_ifs at hr
    · obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ⟨rfl, rfl, rfl, pl, .inl rfl⟩
    · obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      rw [fixed_picking] at ha
      obtain ⟨x, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
      exact ⟨rfl, rfl, rfl, fun p hp => picked_some _ _ _ hp, .inl rfl⟩
  | draw i tw =>
    obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (fake_draw κ k ball 0 i tw z ▸ hr)
    exact ⟨rfl, rfl, rfl, pl, .inr ⟨i, ok⟩⟩
  | score i c =>
    rw [fake_score] at hr
    split_ifs at hr
    · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ⟨rfl, rfl, rfl, pl, .inl rfl⟩
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      exact ⟨rfl, rfl, rfl, pl, .inl rfl⟩
  | last => exact hx.elim
  | release => exact hx.elim

/-- The plan after a call `last` that shows the image `w`. -/
def closing (z : T.Plan) (i : T.Member) (w : Common.Vec 8 Fq) : T.Plan :=
  { z with images := update z.images i (some w), closed := some ((z.ahead.bind (·.pick)).map (·.2), z.Others i (z.images · ≠ none)) }
theorem fake_last (L : ℕ) (i tw msg shift) (z : T.Plan) (s : Pair) : T.fakeStep κ k ball L (.last i tw msg shift) (withSum z s) =
    ((fixed ball ((z.ahead.bind (·.pick)).elim (pure none) fun p => firstSome (T.round (T.seen κ) k.pub z.toSeen shift p) L)).bind
      fun o => o.elim (inside.map (·, z.ahead.elim 0 (·.values), 0)) PMF.pure).map fun a =>
        ((some a.1, T.writes z.team k.pub msg (cells T.bits a.1 + shift) a.2.1), withSum (closing z i a.1) a.2.2) := by
  rw [fakeStep, fake, PMF.map_bind]
  simp only [fixed_bind]
  refine congrArg _ (funext fun o => ?_)
  cases o
  · simp only [Option.elim, fixed_map, fixed_sample]; rfl
  · rfl
theorem target_closing {z : T.Plan} {i} (hi : i ∈ T.crew z.team) (no : z.images i = none) (p : Dig × Chal) (w : Common.Vec 8 Fq) :
    target κ k z.team (update z.images i (some w)) p.2 =
      given (wide T (T.seen κ) z.toSeen p) (solved T k.pub z.toSeen p · = w) := by
  have e : ∑ l ∈ T.crew z.team, (update z.images i (some w) l).getD 0 = w + ∑ l ∈ T.crew z.team, (z.images l).getD 0 := by
    rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hi, update_self, no, Option.getD_some, Option.getD_none, zero_add]
    exact congrArg _ (sum_congr rfl fun l hl => by rw [update_of_ne (ne_of_mem_erase hl)])
  rw [target, e]
  simp only [solved, sub_eq_iff_eq_add]; rfl

variable {κ k} {good : T.Known → Key → Prop} {n : Figures} (meets : T.Meets good n) (hk : good κ k)
include meets hk
/-- **A release.** The sum of the nonces on their cosets, with the key's part, against the summed response. -/
theorem release_ratio (A : T.Team) (w : T.Member → Option (Common.Vec 8 Fq)) (c : Chal) :
    RatioLe (.ofReal (smoothFactor n.η) ^ n.h)
      ((T.onCosets κ k A c fun i => (w i).getD 0).map fun y => ∑ i, y i + shifted c k.2) (target κ k A w c) := by
  obtain ⟨-, -, -, -, -, h0, h1, s1, s2⟩ := meets.ranges
  obtain ⟨some, few⟩ := meets.crews A
  have : Nonempty (T.crew A) := some.to_subtype
  have pos : (0 : ℝ) < √(Fintype.card (T.crew A)) := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  have r := (coset_sum h0 (by linarith) (s1 A) (s2 A) (meets.even κ k hk A) (fun i : T.crew A => -shifted c (T.rest κ k.2 A i))
    fun i => (w i).getD 0).map (· + shifted c k.2)
  rw [given_shift (mul_pos pos (by linarith [s1 A, s2 A])).ne' (mul_pos pos (by linarith [s1 A, s2 A])).ne', PMF.map_comp, Fintype.card_coe,
    sum_coe_sort (T.crew A) fun i => (w i).getD 0, sum_coe_sort (T.crew A) fun i => -shifted c (T.rest κ k.2 A i)] at r
  have centre : ∑ i ∈ T.crew A, -shifted c (T.rest κ k.2 A i) + real (shifted c k.2) = -shifted c (T.off (T.seen κ) A) := by
    let f : RealPair →+ RealPair := .mk' (shifted c) fun x y => Prod.ext (scale_add ..) (scale_add ..)
    have e : real (shifted c k.2) = f (real k.2) := Prod.ext (funext (cast_scale c _)) (funext (cast_scale c _))
    rw [sum_neg_distrib, e]
    show -∑ i ∈ T.crew A, f (T.rest κ k.2 A i) + _ = -f _
    rw [← map_sum, meets.sums κ k hk, map_add]; abel
  rw [centre, show image k.1.2 (shifted c k.2) = scale c k.pub.2 from image_scale ..] at r
  exact r.mono (pow_le_pow_right' (ENNReal.one_le_ofReal.2 (smooth_range h0 h1).1) few)
end Ml87.Pingo.Proof.Loop
