import Ml87.Glaze.JointTest.Proof.LoopSim
import Ml87.Pingo.Proof.Core.LoopSteps
-- A copy of `Ml87.Glaze.JointTest.Proof.PickLoop` with the bits of a cell free.
/-! # The middle host against the simulator: the pick loop -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Ml87.Pingo.Proof
open _root_.JointTest hiding Test Rules cells summed Forges ForgerCalls CellsUniform
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical Ml87.Pingo.Test _root_.JointTest.Units _root_.JointTest.Proof.Loop
open _root_.JointTest.Proof hiding high_injective high_rare pick_fit pick_none pick_first inside_cells inside_low fixed_picking picked_some picked_none cellsUniform card_cell cells_uniform cell_high
open Finset hiding image
open scoped ENNReal
variable {T : Test} [T.Sized] {good : T.Known → Key → Prop} {n : Figures} (meets : T.Meets good n) {κ : T.Known} {k : Key} (hk : good κ k)
  (ball : Dig → Out)
namespace Loop
/-- The factor of the loop. -/
def atLast (n : Figures) (L : ℕ) : ℝ≥0∞ := .ofReal (smoothFactor n.η) ^ 2 / .ofReal (1 - Real.exp (-L / 1025))
/-- The factor of a release. -/
def atRelease (n : Figures) : ℝ≥0∞ := .ofReal (smoothFactor n.η) ^ n.h
/-- The factor that an attempt may still spend. -/
def budget (n : Figures) (L : ℕ) (closed released : Prop) : ℝ≥0∞ :=
  (if released then 1 else atRelease n) * if closed then 1 else atLast n L
variable (n κ k) in
/-- A plan of the middle host, and the same plan in the simulator with a hidden sum. -/
def Match (L : ℕ) : Option T.Plan → ℝ≥0∞ → PMF (Option T.Plan) → Prop
  | none, K, P => budget n L False False ≤ K ∧ P = .pure none
  | some z, K, P => budget n L (z.closed ≠ none) z.released ≤ K ∧ Planned ball z ∧ ∃ S : PMF Pair,
      P = S.map (fun s => some (withSum z s)) ∧ ∀ c, z.closed = some (some c, True) → ¬ z.released →
        (∀ i ∈ T.crew z.team, z.images i ≠ none) ∧ S = target κ k z.team z.images c
theorem cap_pos {L : ℕ} (hL : 0 < L) : 0 < 1 - Real.exp (-L / 1025) :=
  sub_pos.2 (Real.exp_lt_one_iff.2 (by have : (0 : ℝ) < L := Nat.cast_pos.2 hL; linarith))
include meets
theorem one_le_smooth : 1 ≤ smoothFactor n.η := (smooth_range meets.ranges.2.2.2.2.2.1 meets.ranges.2.2.2.2.2.2.1).1
theorem one_le_atLast (L : ℕ) : 1 ≤ atLast n L := by
  rw [atLast, div_eq_mul_inv]
  exact one_le_mul (one_le_pow₀ (ENNReal.one_le_ofReal.2 (one_le_smooth meets)))
    (ENNReal.one_le_inv.2 (ENNReal.ofReal_le_one.2 (sub_le_self _ (Real.exp_pos _).le)))
theorem one_le_budget (L : ℕ) (c r : Prop) : 1 ≤ budget n L c r := by
  refine one_le_mul ?_ ?_ <;> split_ifs
  exacts [le_rfl, one_le_pow₀ (ENNReal.one_le_ofReal.2 (one_le_smooth meets)), le_rfl, one_le_atLast meets L]
theorem budget_start {L : ℕ} (hL : 0 < L) : budget n L False False = .ofReal (loopFactor n L) := by
  have := one_le_smooth meets
  rw [budget, if_neg id, if_neg id, loopFactor, ENNReal.ofReal_div_of_pos (cap_pos hL), ENNReal.ofReal_pow (by linarith), pow_add,
    mul_div_assoc]
  rfl
omit meets in
/-- An allowed call, from the steps to the units. -/
theorem allowed {L : ℕ} {x : T.Act} {z : T.Plan} (ok : z.Allows x) (S : PMF Pair) {B : Type} (p : PMF B) (r : B → x.Shows)
    (t : B → T.Plan) (G : B → PMF Pair) {f K K' : ℝ≥0∞}
    (mid : (T.midStep κ k ball x z).map (fun a => (a.1.1, a.2)) = p.map fun b => (r b, t b)) (b : K' * f ≤ K)
    (rel : ∀ b ∈ p.support, Match n κ k ball L (some (t b)) K' ((G b).map fun s => some (withSum (t b) s)))
    (ratio : RatioLe f (p.bind fun b => (G b).map fun s => (r b, withSum (t b) s))
      (S.bind fun s => T.fakeStep κ k ball L x (withSum z s))) :
    ∃ (B : Type) (p : PMF B) (g : B → x.Shows × Option T.Plan) (G : B → PMF (Option T.Plan)) (f K' : ℝ≥0∞),
      T.midShows κ k ball x (some z) = p.map g ∧ K' * f ≤ K ∧ (∀ b ∈ p.support, Match n κ k ball L (g b).2 K' (G b)) ∧
      RatioLe f (p.bind fun b => (G b).map ((g b).1, ·))
        ((S.map fun s => some (withSum z s)).bind (T.fakeUnit κ k ball L x)) := by
  refine ⟨B, p, fun b => (r b, some (t b)), _, f, K', ?_, b, rel, ?_⟩
  · have := congrArg (PMF.map fun a => (a.1, some a.2)) mid
    rw [PMF.map_comp, PMF.map_comp] at this
    rw [midShows, midUnit, unit, if_pos ok, PMF.map_comp]
    exact this
  · have := ratio.map fun a => (a.1, some a.2)
    rw [PMF.map_bind, PMF.map_bind] at this
    rw [PMF.bind_map]
    simp only [PMF.map_comp] at this ⊢
    have e : T.fakeUnit κ k ball L x ∘ (fun s => some (withSum z s)) = fun s =>
        (T.fakeStep κ k ball L x (withSum z s)).map fun a => (a.1, some a.2) := funext fun s => if_pos ok
    rw [e]
    exact this
include hk
theorem match_step {L : ℕ} (hL : 0 < L) (s K P) (x : T.Act) (m : Match n κ k ball L s K P) :
    ∃ (B : Type) (p : PMF B) (g : B → x.Shows × Option T.Plan) (G : B → PMF (Option T.Plan)) (f K' : ℝ≥0∞),
      T.midShows κ k ball x s = p.map g ∧ K' * f ≤ K ∧ (∀ b ∈ p.support, Match n κ k ball L (g b).2 K' (G b)) ∧
      RatioLe f (p.bind fun b => (G b).map ((g b).1, ·)) (P.bind (T.fakeUnit κ k ball L x)) := by
  obtain _ | z := s
  · obtain ⟨b, rfl⟩ := m
    refine ⟨Unit, .pure (), fun _ => (x.noShow, match x with | .start A => some { team := A } | _ => none),
      fun _ => .pure (match x with | .start A => some { team := A } | _ => none), 1, K, ?_, (mul_one K).le, fun _ _ => ?_,
      .of_eq ?_ le_rfl⟩
    · rw [PMF.pure_map]; cases x <;> exact PMF.pure_map _ _
    · cases x
      case start A => exact ⟨by simpa using b, fun _ h => (nomatch h), .pure 0, by rw [PMF.pure_map]; rfl, fun _ h => nomatch h⟩
      all_goals exact ⟨b, rfl⟩
    · rw [PMF.pure_bind, PMF.pure_bind, PMF.pure_map]; cases x <;> rfl
  obtain ⟨b, pl, S, rfl, tie⟩ := m
  by_cases ok : z.Allows x
  swap
  · refine ⟨Unit, .pure (), fun _ => (x.noShow, some z), fun _ => _, 1, K, ?_, (mul_one K).le, fun _ _ => ⟨b, pl, S, rfl, tie⟩,
      .of_eq ?_ le_rfl⟩
    · rw [PMF.pure_map, midShows, midUnit, unit, if_neg ok]; exact PMF.pure_map _ _
    · rw [PMF.pure_bind, PMF.bind_map, PMF.map_comp]
      exact congrArg _ (funext fun s => (if_neg ok).symm)
  by_cases quiet : Quiet x
  · refine allowed ball ok S (T.fakeStep κ k ball 0 x z) (·.1) (·.2) (fun _ => S) ?_ (mul_one K).le (fun r hr => ?_) (.of_eq ?_ le_rfl)
    · rw [mid_quiet κ k ball quiet, PMF.map_comp]; rfl
    · obtain ⟨e1, e2, e3, pl', e4⟩ := quiet_keeps κ k ball quiet ok pl hr
      refine ⟨by rwa [e1, e2], pl', S, rfl, fun c hc hr => ?_⟩
      obtain ⟨full, e⟩ := tie c (e1 ▸ hc) (e2 ▸ hr)
      obtain e4 | ⟨i, hi, no⟩ := e4
      · rw [e3, e4]; exact ⟨full, e⟩
      · exact (full i hi no).elim
    · simp only [fake_quiet κ k ball quiet]
      exact PMF.bind_comm ..
  cases x with
  | release π =>
    obtain ⟨no, e, ω, c, v, -, hc, -⟩ := id ok
    refine allowed ball ok S (T.onCosets κ k z.team c fun i => (z.images i).getD 0) (fun y => (some (∑ i, y i + shifted c k.2), []))
      (fun _ => { z with released := True }) (fun y => .pure (∑ i, y i + shifted c k.2)) (f := atRelease n) (K' := 1) ?_ ?_
      (fun y _ => ⟨?_, pl, _, rfl, fun _ _ h => (h trivial).elim⟩) ?_
    · rw [midStep, PMF.map_comp, hc]; rfl
    · simpa [budget, no, hc] using b
    · simp [budget, hc]
    · have := (release_ratio meets hk z.team z.images c).map
        fun s => (((some s, []), withSum { z with released := True } s) : (Act.release π).Shows × T.Plan)
      rw [PMF.map_comp, ← (tie c hc no).2] at this
      simp only [PMF.pure_map]
      exact this
  | last i tw msg shift =>
    obtain ⟨hi, no, -, op⟩ := id ok
    have b' : budget n L True z.released * atLast n L ≤ K := by simpa [budget, op] using b
    have full (w) (c) (h : (closing z i w).closed = some (some c, True)) : (z.ahead.bind (·.pick)).map (·.2) = some c ∧
        ∀ j ∈ T.crew z.team, (closing z i w).images j ≠ none := by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨h1, fun j hj => ?_⟩
      by_cases e : j = i
      · simp [closing, e]
      · simpa [closing, e] using of_eq_true h2 j hj e
    cases hp : z.ahead.bind (·.pick) with
    | none =>
      refine allowed ball ok S inside (fun w => (some w, T.writes z.team k.pub msg (cells T.bits w + shift) (z.ahead.elim 0 (·.values))))
        (closing z i) (fun _ => .pure 0) (K' := budget n L True z.released) ?_ b'
        (fun w _ => ⟨by simp [closing], pl, _, rfl, fun c h _ => by simpa [hp] using (full w c h).1⟩) (.of_eq ?_ (one_le_atLast meets L))
      · simp only [midStep, closing, hp, Option.elim, PMF.map_comp]; rfl
      · simp only [fake_last, hp, Option.elim, fixed_pure, PMF.pure_bind, PMF.bind_const, PMF.map_comp, PMF.pure_map]; rfl
    | some p =>
      refine allowed ball ok S (T.givenPick ball z.team k.pub shift p) (fun r => (some r.1, T.writes z.team k.pub msg (cells T.bits r.1 + shift) r.2))
        (fun r => closing z i r.1) (fun r => target κ k z.team (update z.images i (some r.1)) p.2) (K' := budget n L True z.released) ?_ b'
        (fun r _ => ⟨by simp [closing], pl, _, rfl, fun c h _ => ⟨(full _ c h).2, ?_⟩⟩) ?_
      · simp only [midStep, closing, hp, Option.elim, PMF.map_comp]; rfl
      · have := (full _ c h).1
        rw [hp] at this
        rw [← Option.some.inj this]; rfl
      · obtain ⟨-, -, -, -, -, h0, h1, s1, s2⟩ := meets.ranges
        simp only [fake_last, hp, Option.elim_some, PMF.bind_const, target_closing κ k hi no]
        have d0 : ENNReal.ofReal (1 - Real.exp (-L / 1025)) ≠ 0 := (ENNReal.ofReal_pos.2 (cap_pos hL)).ne'
        have r : RatioLe (atLast n L) ((T.givenPick ball z.team k.pub shift p).bind fun r =>
            (given (wide T (T.seen κ) z.toSeen p) (solved T k.pub z.toSeen p · = r.1)).map fun s => (r.1, r.2, s))
            ((fixed ball (firstSome (T.round (T.seen κ) k.pub z.toSeen shift p) L)).bind fun o =>
              o.elim (inside.map (·, z.ahead.elim 0 (·.values), 0)) PMF.pure) := fun a => by
          rw [atLast, ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl d0) (.inl (by simp))]
          refine (loop_ratio T _ k.pub z.toSeen shift (pl p hp) h0 h1 (s1 _) (s2 _) (meets.even κ k hk _) (meets.crews _).1 L a).trans
            (mul_le_mul_right ?_ _)
          rw [PMF.bind_apply]
          exact le_trans (by simp) (ENNReal.le_tsum (some a))
        have := r.map fun a => (((some a.1, T.writes z.team k.pub msg (cells T.bits a.1 + shift) a.2.1), withSum (closing z i a.1) a.2.2) :
          (Act.last i tw msg shift).Shows × T.Plan)
        rw [PMF.map_bind] at this
        simp only [PMF.map_comp] at this
        exact this
  | _ => exact (quiet trivial).elim
end Loop
open Loop
include meets hk
theorem mid_fake {L : ℕ} (hL : 0 < L) (u : Prog T.Act Act.Shows Unit) (hu : NoDraw u) :
    Under (T.midShows κ k ball) (T.fakeUnit κ k ball L) (.ofReal (loopFactor n L)) u (point none) (point none) := by
  have := under_sim (Match n κ k ball L) (fun s K P m => by cases s <;> exact (one_le_budget meets L _ _).trans m.1)
    (match_step meets hk ball hL) u none _ _ ⟨(budget_start meets hL).le, rfl⟩
  convert this using 1
  funext t
  rw [PMF.pure_apply, point]
omit hk in
theorem one_le_loopFactor {L : ℕ} (hL : 0 < L) : 1 ≤ loopFactor n L :=
  ENNReal.one_le_ofReal.1 (budget_start meets hL ▸ one_le_budget meets L _ _)
end Ml87.Pingo.Proof
