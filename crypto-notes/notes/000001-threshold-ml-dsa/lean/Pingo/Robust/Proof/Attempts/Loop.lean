import Pingo.Robust.Proof.Attempts.Steps
import JointTest.Proof.PickLoop
/-! # The middle host against the simulator: the pick loop, turned back -/
noncomputable section
namespace Pingo.Robust.Proof
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest JointTest.Test JointTest.Proof Units
open Finset hiding image
open scoped ENNReal
open JointTest.Proof.Loop
variable {T : Test} (a : Turn T)

section Round
variable (o : T.Open) (k : Public) (ball : Seed → Out) (z : T.Seen) (i : T.Member) (shift : Pad 10) (p : Seed × Chal)
/-- The last image that a summed response gives. -/
def solvedT (s : Pair) : Common.Vec 6 Fq :=
  rot (-a z.team i) (image k.1.2 s - scale p.2 k.2 - ∑ l ∈ T.crew z.team, rot (a z.team l) ((z.images l).getD 0))
def choiceT (w : Common.Vec 6 Fq) (y : Fin 64 → Out) : Option (Fin 64) := T.rules.pick k (opened a z.team i shift w) (chals ball y)
theorem solvedT_eq (s : Pair) (w : Common.Vec 6 Fq) : solvedT a k z i p s = w ↔
    image k.1.2 s = rot (a z.team i) w + ∑ l ∈ T.crew z.team, rot (a z.team l) ((z.images l).getD 0) + scale p.2 k.2 := by
  rw [← sub_eq_iff_eq_add, ← sub_eq_iff_eq_add, solvedT]
  exact ⟨fun h => by rw [← h, rot_rot_neg], fun h => by rw [h, rot_neg_rot]⟩
theorem round_eq : fixed ball (round a o k z i shift p) = turn (Common.unif (Fin 64)) (wide T o z p) (solvedT a k z i p) Inside
    (fun j => (Common.unif (Fin 64 → Out)).map (plant p.1 j)) (choiceT a k ball z i shift) := by
  simp only [Robust.round, fixed_bind, fixed_sample, fixed_challenges, fixed_pure, turn, PMF.map_comp, PMF.pure_bind,
    show ∀ (α : Type) (a : α), (pure a : PMF α) = PMF.pure a from fun _ _ => rfl]
  refine congrArg _ (funext fun j => congrArg _ (funext fun s => congrArg _ (funext fun y => congrArg PMF.pure ?_)))
  exact ite_same _ _ _ _ _
theorem opened_low : mean inside (fun w => ind ((opened a z.team i shift w 0).val % 16 = 0)) = 1 / 16 :=
  (mean_turned (a z.team i) shift fun x => ind ((x 0).val % 16 = 0)).trans (inside_low shift)
variable {ball p} (hp : p.2 = sampleInBall (ball p.1) ∧ Fit p.2)
include hp
theorem givenPick_eq : givenPick (T := T) ball k (opened a z.team i shift) p = given (inside.bind fun w => (Common.unif (Fin 64 → Out)).map (w, ·))
    (Hit (choiceT a k ball z i shift) fun j y => seedOf (y j) = p.1) := by
  rw [givenPick]
  congr 1; funext r
  simp only [picked, Option.map_eq_some_iff, Hit, choiceT, eq_iff_iff]
  refine exists_congr fun j => and_congr_right fun _ => ⟨fun e => congrArg Prod.fst e, fun e => Prod.ext e ?_⟩
  rw [hp.1, ← e, chals]
theorem choice_first {w : Common.Vec 6 Fq} {y : Fin 64 → Out} (hy : seedOf (y 0) = p.1)
    (low : (opened a z.team i shift w 0).val % 16 = 0) : choiceT a k ball z i shift w y = some 0 :=
  pick_first _ _ low (by rw [chals, hy, ← hp.1]; exact hp.2)
variable {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 10 ^ 4) (s1 : 2 ≤ T.dev.1) (s2 : 2 ≤ T.dev.2)
  (even : Smoothing.Even η (T.dev.1 / √2) (T.dev.2 / √2) k.1.2) (crew : (T.crew z.team).Nonempty)
include h0 h1 s1 s2 even crew
/-- **The loop against its target.** -/
theorem loop_ratio (L : ℕ) (x : Common.Vec 6 Fq × (Fin 64 → Out) × Pair) :
    ((givenPick (T := T) ball k (opened a z.team i shift) p).bind fun r =>
      (given (wide T o z p) (solvedT a k z i p · = r.1)).map fun s => (r.1, r.2, s)) x *
      .ofReal (1 - Real.exp (-L / 1025)) ≤ .ofReal (smoothFactor η) ^ 2 * fixed ball (firstSome (round a o k z i shift p) L) (some x) := by
  obtain ⟨e1, e2⟩ := smooth_range h0 h1
  have e0 : ENNReal.ofReal (smoothFactor η) ≠ 0 := by simp; linarith
  have band (w) : (.ofReal (smoothFactor η))⁻¹ * ((q : ℝ≥0∞) ^ 1536)⁻¹ ≤ (wide T o z p).map (solvedT a k z i p) w ∧
      (wide T o z p).map (solvedT a k z i p) w ≤ .ofReal (smoothFactor η) * ((q : ℝ≥0∞) ^ 1536)⁻¹ := by
    have := image_band h0 (by linarith) s1 s2 even crew.card_pos (-shifted p.2 (T.off o z.team))
      (rot (a z.team i) w + ∑ l ∈ T.crew z.team, rot (a z.team l) ((z.images l).getD 0) + scale p.2 k.2)
    simpa only [← map_event, solvedT_eq, Loop.wide] using this
  have hν (y : Fin 64 → Out) : Common.unif (Fin 64 → Out) y = Common.unif (Fin 64 → Out) 0 := by
    rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]
  have hit : ∃ w y, Inside w ∧ Hit (choiceT a k ball z i shift) (fun j y => seedOf (y j) = p.1) (w, y) := by
    have := opened_low a z i shift
    by_contra x
    rw [(mean_ind_eq_zero _ _).2 fun w hw low => x ⟨w, plant p.1 0 0, by_contra fun i => hw (by rw [inside_apply, if_neg i]), 0,
      choice_first a k z i shift hp (seedOf_plant p.1 0 0) low, seedOf_plant p.1 0 0⟩] at this
    exact ENNReal.div_ne_zero.2 ⟨one_ne_zero, by simp⟩ this.symm
  refine first_ratio ball _ ?_ ?_
  · rw [round_eq, givenPick_eq a k z i shift hp]
    refine turn_band (a := Common.unif (Fin 64) 0) (fun j => by rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply])
      (fun j y => (plant_law hν p.1 j y).trans (ite_same _ _ _ _ _)) inside_apply hν hit band
      (mul_ne_zero (by simp) (ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top (by simp)))) (le_of_eq ?_) x
    rw [← mul_assoc, sq, mul_assoc (ENNReal.ofReal _), ENNReal.mul_inv_cancel e0 ENNReal.ofReal_ne_top, mul_one]
  · have l := turn_kept (pJ := Common.unif (Fin 64)) (N := fun j => (Common.unif (Fin 64 → Out)).map (plant p.1 j))
      (pk := choiceT a k ball z i shift) 0 (fun w => (opened a z.team i shift w 0).val % 16 = 0) (fun w y hy low => by
        obtain ⟨y', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        exact choice_first a k z i shift hp (seedOf_plant ..) low) inside_apply fun w => (band w).1
    rw [opened_low, ← round_eq, PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat] at l
    have l' := (ENNReal.mul_le_mul_iff_right (ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top (by simp)))
      (ENNReal.inv_ne_top.2 (pow_ne_zero _ (by simp)))).1 ((count_le le_rfl (by linarith) e2).trans l)
    have n : fixed ball (round a o k z i shift p) none ≤ .ofReal (Real.exp (-1 / 1025)) := by
      refine ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (((add_le_add_right l' _).trans (kept_add _).le).trans ?_)
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by norm_num), ENNReal.one_le_ofReal]
      linarith [Real.add_one_le_exp (-1 / 1025)]
    have x1 : Real.exp (-L / 1025) ≤ 1 := Real.exp_le_one_iff.2 (by have : (0 : ℝ) ≤ L := L.cast_nonneg; linarith)
    refine (add_le_add_right (pow_le_pow_left' n L) _).trans ?_
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, show (L : ℝ) * (-1 / 1025) = -L / 1025 by ring,
      ← ENNReal.ofReal_add (by linarith) (Real.exp_pos _).le]
    simp
end Round

variable (κ : T.Known) (k : Key) (ball : Seed → Out)
/-- The summed response of a crew, given its images. -/
def targetT (A : T.Team) (w : T.Member → Option (Common.Vec 6 Fq)) (c : Chal) : PMF Pair :=
  target κ k A (fun i => (w i).map (rot (a A i))) c
theorem getD_rot (g : ZMod 512) (w : Option (Common.Vec 6 Fq)) : (w.map (rot g)).getD 0 = rot g (w.getD 0) := by
  cases w
  exacts [(Common.scale_zero _).symm, rfl]
theorem fake_lastT (L : ℕ) (i tw msg shift) (z : T.Plan) (s : Pair) : fakeStep a κ k ball L (.inl (.last i tw msg shift)) (withSum z s) =
    ((fixed ball ((z.ahead.bind (·.pick)).elim (pure none) fun p => firstSome (round a (T.seen κ) k.pub z.toSeen i shift p) L)).bind
      fun o => o.elim (inside.map (·, z.ahead.elim 0 (·.values), 0)) PMF.pure).map fun b =>
        ((some b.1, T.writes k.pub msg (opened a z.team i shift b.1) b.2.1), withSum (closing z i b.1) b.2.2) := by
  rw [fakeStep, fake, PMF.map_bind]
  simp only [fixed_bind]
  refine congrArg _ (funext fun o => ?_)
  cases o
  · simp only [Option.elim, fixed_map, fixed_sample]; rfl
  · rfl
theorem target_closingT {z : T.Plan} {i} (hi : i ∈ T.crew z.team) (no : z.images i = none) (p : Seed × Chal) (w : Common.Vec 6 Fq) :
    targetT a κ k z.team (update z.images i (some w)) p.2 =
      given (wide T (T.seen κ) z.toSeen p) (solvedT a k.pub z.toSeen i p · = w) := by
  have e : ∑ l ∈ T.crew z.team, ((update z.images i (some w) l).map (rot (a z.team l))).getD 0 =
      rot (a z.team i) w + ∑ l ∈ T.crew z.team, rot (a z.team l) ((z.images l).getD 0) := by
    simp only [getD_rot]
    rw [← add_sum_erase _ _ hi, ← add_sum_erase _ (fun l => rot (a z.team l) ((z.images l).getD 0)) hi, update_self, no, Option.getD_some,
      Option.getD_none, show rot (a z.team i) (0 : Common.Vec 6 Fq) = 0 from Common.scale_zero _, zero_add]
    exact congrArg _ (sum_congr rfl fun l hl => by rw [update_of_ne (ne_of_mem_erase hl)])
  rw [targetT, target, e]
  simp only [solvedT_eq]; rfl
theorem indep_maps {ι α β : Type} [Fintype ι] (p : ι → PMF α) (f : ι → α ≃ β) :
    (indep p).map (fun y i => f i (y i)) = indep fun i => (p i).map (f i) := by
  ext y
  rw [show (fun (y : ι → α) i => f i (y i)) = Equiv.piCongrRight f from rfl, JointTest.Proof.map_equiv_apply, indep_apply, indep_apply]
  exact prod_congr rfl fun i _ => (JointTest.Proof.map_equiv_apply ..).symm

variable {κ k} {good : T.Known → Key → Prop} {n : Figures} (meets : T.Meets good n) (hk : good κ k)
include meets hk
/-- **A release.** The sum of the turned nonces on their cosets, with the key's part, against the summed response. -/
theorem release_ratioT (A : T.Team) (w : T.Member → Option (Common.Vec 6 Fq)) (c : Chal) :
    RatioLe (.ofReal (smoothFactor n.η) ^ n.h) ((onCosets T κ k A (fun i => back (a A i) c) fun i => (w i).getD 0).map fun y =>
      ∑ i : T.crew A, turned (a A i) (y i) + shifted c k.2) (targetT a κ k A w c) := by
  have r := release_ratio meets hk A (fun i => (w i).map (rot (a A i))) c
  obtain ⟨-, -, -, -, -, -, -, s1, s2⟩ := meets.ranges
  let E (g : ZMod 512) : Pair ≃ Pair := ⟨turned g, turned (-g), fun y => Prod.ext (rot_neg_rot ..) (rot_neg_rot ..),
    fun y => Prod.ext (rot_rot_neg ..) (rot_rot_neg ..)⟩
  have e : (onCosets T κ k A (fun i => back (a A i) c) fun i => (w i).getD 0).map (fun y (i : T.crew A) => E (a A i) (y i)) =
      T.onCosets κ k A c fun i => ((w i).map (rot (a A i))).getD 0 := by
    rw [Robust.onCosets, indep_maps, Test.onCosets]
    refine congrArg indep (funext fun i => (given_turned (by linarith) (by linarith) ..).trans ?_)
    rw [getD_rot]
    exact congrArg (fun u => given (JointTest.around T.dev u) _) (Prod.ext
      ((Common.scale_neg ..).trans (congrArg _ (scale_back ..))) ((Common.scale_neg ..).trans (congrArg _ (scale_back ..))))
  rwa [← e, PMF.map_comp] at r

variable (n κ k) in
/-- A plan of the middle host, and the same plan in the simulator with a hidden sum. -/
def Match (L : ℕ) : Option (T.Plan × Set T.Member) → ℝ≥0∞ → PMF (Option (T.Plan × Set T.Member)) → Prop
  | none, K, P => budget n L False False ≤ K ∧ P = .pure none
  | some (z, out), K, P => budget n L (z.closed ≠ none) z.released ≤ K ∧ Planned ball z ∧ ∃ S : PMF Pair,
      P = S.map (fun s => some (withSum z s, out)) ∧ ∀ c, z.closed = some (some c, True) → ¬ z.released →
        (∀ i ∈ T.crew z.team, z.images i ≠ none) ∧ S = targetT a κ k z.team z.images c
omit meets hk in
/-- An allowed call, from the steps to the units. -/
theorem allowed {L : ℕ} {x : Act T} {z : T.Plan} {out} (ok : Allows a z.toSeen out x) (S : PMF Pair) {B : Type} (p : PMF B) (r : B → Shows x)
    (t : B → T.Plan) (G : B → PMF Pair) {f K K' : ℝ≥0∞}
    (mid : (midStep a κ k ball x z).map (fun b => (b.1.1, b.2)) = p.map fun b => (r b, t b)) (b : K' * f ≤ K)
    (rel : ∀ b ∈ p.support, Match a κ k ball n L (some (t b, mark out x)) K' ((G b).map fun s => some (withSum (t b) s, mark out x)))
    (ratio : RatioLe f (p.bind fun b => (G b).map fun s => (r b, withSum (t b) s))
      (S.bind fun s => fakeStep a κ k ball L x (withSum z s))) :
    ∃ (B : Type) (p : PMF B) (g : B → Shows x × Option (T.Plan × Set T.Member)) (G : B → PMF (Option (T.Plan × Set T.Member))) (f K' : ℝ≥0∞),
      midShows a κ k ball x (some (z, out)) = p.map g ∧ K' * f ≤ K ∧ (∀ b ∈ p.support, Match a κ k ball n L (g b).2 K' (G b)) ∧
      RatioLe f (p.bind fun b => (G b).map ((g b).1, ·))
        ((S.map fun s => some (withSum z s, out)).bind (fakeUnit a κ k ball L x)) := by
  refine ⟨B, p, fun b => (r b, some (t b, mark out x)), _, f, K', ?_, b, rel, ?_⟩
  · have := congrArg (PMF.map fun b => (b.1, some (b.2, mark out x))) mid
    rw [PMF.map_comp, PMF.map_comp] at this
    rw [midShows, midUnit, unit, if_pos ok, PMF.map_comp]
    exact this
  · have := ratio.map fun b => (b.1, some (b.2, mark out x))
    rw [PMF.map_bind, PMF.map_bind] at this
    rw [PMF.bind_map]
    simp only [PMF.map_comp] at this ⊢
    have e : fakeUnit a κ k ball L x ∘ (fun s => some (withSum z s, out)) = fun s =>
        (fakeStep a κ k ball L x (withSum z s)).map fun b => (b.1, some (b.2, mark out x)) := funext fun s => if_pos ok
    rw [e]
    exact this
theorem match_step {L : ℕ} (hL : 0 < L) (s K P) (x : Act T) (m : Match a κ k ball n L s K P) :
    ∃ (B : Type) (p : PMF B) (g : B → Shows x × Option (T.Plan × Set T.Member)) (G : B → PMF (Option (T.Plan × Set T.Member))) (f K' : ℝ≥0∞),
      midShows a κ k ball x s = p.map g ∧ K' * f ≤ K ∧ (∀ b ∈ p.support, Match a κ k ball n L (g b).2 K' (G b)) ∧
      RatioLe f (p.bind fun b => (G b).map ((g b).1, ·)) (P.bind (fakeUnit a κ k ball L x)) := by
  obtain _ | ⟨z, out⟩ := s
  · obtain ⟨b, rfl⟩ := m
    refine ⟨Unit, .pure (), fun _ => (noShow x, (starts x).map fun A => ({ team := A }, ∅)),
      fun _ => .pure ((starts x).map fun A => ({ team := A }, ∅)), 1, K, ?_, (mul_one K).le, fun _ _ => ?_, .of_eq ?_ le_rfl⟩
    · rw [PMF.pure_map]; exact PMF.pure_map _ _
    · cases starts x
      · exact ⟨b, rfl⟩
      · exact ⟨by simpa using b, fun _ h => (nomatch h), .pure 0, by rw [PMF.pure_map]; rfl, fun _ h => nomatch h⟩
    · rw [PMF.pure_bind, PMF.pure_bind, PMF.pure_map]; rfl
  obtain ⟨b, pl, S, rfl, tie⟩ := m
  by_cases ok : Allows a z.toSeen out x
  swap
  · refine ⟨Unit, .pure (), fun _ => (noShow x, some (z, out)), fun _ => _, 1, K, ?_, (mul_one K).le, fun _ _ => ⟨b, pl, S, rfl, tie⟩,
      .of_eq ?_ le_rfl⟩
    · rw [PMF.pure_map, midShows, midUnit, unit, if_neg ok]; exact PMF.pure_map _ _
    · rw [PMF.pure_bind, PMF.bind_map, PMF.map_comp]
      exact congrArg _ (funext fun s => (if_neg ok).symm)
  rcases x with x | x
  swap
  · refine allowed a ball ok S (audited T k.1.2) (fun y => (some y, [])) (fun _ => z) (fun _ => S) ?_ (mul_one K).le
      (fun _ _ => ⟨b, pl, S, rfl, tie⟩) (.of_eq ?_ le_rfl)
    · rw [midStep, PMF.map_comp]; rfl
    · simp only [fakeStep, fake, fixed_map, fixed_sample]
      exact PMF.bind_comm ..
  by_cases quiet : Quiet x
  · have ok' : z.Allows x := (lets_of ok).base (by cases x <;> first | exact quiet.elim | simp [Act.isRelease])
    refine allowed a ball ok S (T.fakeStep κ k ball 0 x z) (·.1) (·.2) (fun _ => S) ?_ (mul_one K).le (fun r hr => ?_) (.of_eq ?_ le_rfl)
    · rw [show midStep a κ k ball (.inl x) z = T.midStep κ k ball x z by cases x <;> first | exact quiet.elim | rfl,
        mid_quiet κ k ball quiet, PMF.map_comp]; rfl
    · obtain ⟨e1, e2, e3, pl', e4⟩ := quiet_keeps κ k ball quiet ok' pl hr
      refine ⟨by rwa [e1, e2], pl', S, rfl, fun c hc hr => ?_⟩
      obtain ⟨full, e⟩ := tie c (e1 ▸ hc) (e2 ▸ hr)
      obtain e4 | ⟨i, hi, no⟩ := e4
      · rw [e3, e4]; exact ⟨full, e⟩
      · exact (full i hi no).elim
    · have e (z) : fakeStep a κ k ball L (.inl x) z = T.fakeStep κ k ball L x z := by cases x <;> first | exact quiet.elim | rfl
      simp only [e, fake_quiet κ k ball quiet]
      exact PMF.bind_comm ..
  cases x with
  | release π =>
    obtain ⟨no, e, ω, c, v, -, hc, -⟩ := id ok
    refine allowed a ball ok S (onCosets T κ k z.team (fun i => back (a z.team i) c) fun i => (z.images i).getD 0)
      (fun y => (some (∑ i : T.crew z.team, turned (a z.team i) (y i) + shifted c k.2), []))
      (fun _ => { z with released := True }) (fun y => .pure (∑ i : T.crew z.team, turned (a z.team i) (y i) + shifted c k.2))
      (f := atRelease n) (K' := 1) ?_ ?_ (fun y _ => ⟨?_, pl, _, rfl, fun _ _ h => (h trivial).elim⟩) ?_
    · rw [midStep, stepM_release, PMF.map_comp, hc]; rfl
    · simpa [budget, no, hc] using b
    · simp [budget, hc]
    · have := (release_ratioT a meets hk z.team z.images c).map
        fun s => (((some s, []), withSum { z with released := True } s) : (Act.release π).Shows × T.Plan)
      rw [PMF.map_comp, ← (tie c hc no).2] at this
      simp only [PMF.pure_map]
      exact this
  | last i tw msg shift =>
    obtain ⟨⟨hi, no, -, op⟩, -⟩ := id ok
    have b' : budget n L True z.released * atLast n L ≤ K := by simpa [budget, op] using b
    have full (w) (c) (h : (closing z i w).closed = some (some c, True)) : (z.ahead.bind (·.pick)).map (·.2) = some c ∧
        ∀ j ∈ T.crew z.team, (closing z i w).images j ≠ none := by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨h1, fun j hj => ?_⟩
      by_cases e : j = i
      · simp [closing, e]
      · simpa [closing, e] using of_eq_true h2 j hj e
    have mid : (midStep a κ k ball (.inl (.last i tw msg shift)) z).map (fun b => (b.1.1, b.2)) =
        ((z.ahead.bind (·.pick)).elim (inside.map (·, z.ahead.elim 0 (·.values))) (givenPick (T := T) ball k.pub (opened a z.team i shift))).map
          fun r => ((some r.1, T.writes k.pub msg (opened a z.team i shift r.1) r.2), closing z i r.1) := PMF.map_comp ..
    cases hp : z.ahead.bind (·.pick) with
    | none =>
      refine allowed a ball ok S inside (fun w => (some w, T.writes k.pub msg (opened a z.team i shift w) (z.ahead.elim 0 (·.values))))
        (closing z i) (fun _ => .pure 0) (K' := budget n L True z.released) ?_ b'
        (fun w _ => ⟨by simp [closing], pl, _, rfl, fun c h _ => by simpa [hp] using (full w c h).1⟩) (.of_eq ?_ (one_le_atLast meets L))
      · rw [mid, hp, Option.elim, PMF.map_comp]; rfl
      · simp only [fake_lastT, hp, Option.elim, fixed_pure, PMF.pure_bind, PMF.bind_const, PMF.map_comp, PMF.pure_map]; rfl
    | some p =>
      refine allowed a ball ok S (givenPick (T := T) ball k.pub (opened a z.team i shift) p)
        (fun r => (some r.1, T.writes k.pub msg (opened a z.team i shift r.1) r.2))
        (fun r => closing z i r.1) (fun r => targetT a κ k z.team (update z.images i (some r.1)) p.2) (K' := budget n L True z.released) ?_ b'
        (fun r _ => ⟨by simp [closing], pl, _, rfl, fun c h _ => ⟨(full _ c h).2, ?_⟩⟩) ?_
      · rw [mid, hp]; rfl
      · have := (full _ c h).1
        rw [hp] at this
        rw [← Option.some.inj this]; rfl
      · obtain ⟨-, -, -, -, -, h0, h1, s1, s2⟩ := meets.ranges
        simp only [fake_lastT, hp, Option.elim_some, PMF.bind_const, target_closingT a κ k hi no]
        have d0 : ENNReal.ofReal (1 - Real.exp (-L / 1025)) ≠ 0 := (ENNReal.ofReal_pos.2 (cap_pos hL)).ne'
        have r : RatioLe (atLast n L) ((givenPick (T := T) ball k.pub (opened a z.team i shift) p).bind fun r =>
            (given (wide T (T.seen κ) z.toSeen p) (solvedT a k.pub z.toSeen i p · = r.1)).map fun s => (r.1, r.2, s))
            ((fixed ball (firstSome (round a (T.seen κ) k.pub z.toSeen i shift p) L)).bind fun o =>
              o.elim (inside.map (·, z.ahead.elim 0 (·.values), 0)) PMF.pure) := fun c => by
          rw [atLast, ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl d0) (.inl (by simp))]
          refine (loop_ratio a _ k.pub z.toSeen i shift (pl p hp) h0 h1 s1 s2 (meets.even κ k hk) (meets.crews _).1 L c).trans
            (mul_le_mul_right ?_ _)
          rw [PMF.bind_apply]
          exact le_trans (by simp) (ENNReal.le_tsum (some c))
        have := r.map fun b => (((some b.1, T.writes k.pub msg (opened a z.team i shift b.1) b.2.1), withSum (closing z i b.1) b.2.2) :
          (Act.last i tw msg shift).Shows × T.Plan)
        rw [PMF.map_bind] at this
        simp only [PMF.map_comp] at this
        exact this
  | _ => exact (quiet trivial).elim
theorem mid_fake {L : ℕ} (hL : 0 < L) (u : Prog (Act T) Shows Unit) (_hu : NoDraw u) :
    Under (midShows a κ k ball) (fakeUnit a κ k ball L) (.ofReal (loopFactor n L)) u (point none) (point none) := by
  have := under_sim (Match a κ k ball n L) (fun s K P m => by rcases s with _ | ⟨_, _⟩ <;> exact (one_le_budget meets L _ _).trans m.1)
    (match_step a ball meets hk hL) u none _ _ ⟨(budget_start meets hL).le, rfl⟩
  convert this using 1
  funext t
  rw [PMF.pure_apply, point]

end Pingo.Robust.Proof
