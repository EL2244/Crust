import Ml87.Glaze.Joined.Proof.Core.PickLoop
-- A copy of `Glaze.Joined.Proof.Core.MidFake` at the constants of ML-DSA-87.
/-! # The middle host against the simulator, call by call -/
noncomputable section
namespace Glaze.Game.Joined.Test
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest Core Units Glaze.Game.Joined.Loop
open Finset hiding image
open scoped ENNReal
variable {T : Test} {good : T.Known → Key → Prop} {F : Figures} (meets : T.Meets good F) {κ : T.Known} {k : Key} (hk : good κ k) (ball : Dig → Out)
attribute [local irreducible] writes picked givenPick Rules.pick challenges
/-- What the rule for `Below` asks of one call. -/
def Follows (F : Figures) (κ : T.Known) (k : Key) (ball : Dig → Out) (L : ℕ) (s : Option (T.Blk T.Plan)) (K : ℝ≥0∞) (P : PMF (Option (T.Blk T.Plan))) (x : T.Call) : Prop :=
  ∃ (B : Type) (p : PMF B) (g : B → Shows x.Reply × Option (T.Blk T.Plan)) (G : B → PMF (Option (T.Blk T.Plan))) (f K' : ℝ≥0∞),
    T.shows (T.midUnit κ k ball) x s = p.map g ∧ (∀ a ∈ p.support, K' * f ≤ K * x.charge (.ofReal (loopFactor F L)) 1 (g a).1 ∧ Match F κ k ball L (g a).2 K' (G a)) ∧
    RatioLe f (p.bind fun a => (G a).map ((g a).1, ·)) (P.bind (T.fakeUnit κ k ball L x))
variable {ball} {L b n : ℕ} {K : ℝ≥0∞} {y : T.Blk T.Plan} {S : PMF (ℕ → Pair)}
theorem free_act (x : T.Act) (r) : Call.charge K 1 (.act b n x) r = 1 := ite_self _
/-- A call that changes nothing. -/
theorem follows_still {s P} {x : T.Call} (r : Shows x.Reply) (m : Match F κ k ball L s K P) (c : x.charge (.ofReal (loopFactor F L)) 1 r = 1)
    (mid : T.shows (T.midUnit κ k ball) x s = .pure (r, s)) (fake : ∀ t ∈ P.support, T.fakeUnit κ k ball L x t = .pure (r, t)) : Follows F κ k ball L s K P x :=
  ⟨Unit, .pure (), fun _ => (r, s), fun _ => P, 1, K, by rw [mid, PMF.pure_map], fun _ _ => ⟨by rw [c], m⟩,
    .of_eq (by rw [PMF.pure_bind]; exact (bind_congr_support _ fake).symm) le_rfl⟩
include meets in
theorem follows_start (hL : 0 < L) (one : 1 ≤ K) (A e) : Follows F κ k ball L none K (.pure none) (.start b A e) := by
  refine ⟨_, fixed ball (T.planning k.pub A e), fun r => ((some r.1, []), some (⟨A, e, r.1, False⟩, r.2)), fun r => .pure (some (⟨A, e, r.1, False⟩, r.2)), 1,
    .ofReal (loopFactor F L) ^ T.size A, ?_, fun r hr => ⟨?_, ?_⟩, .of_eq ?_ le_rfl⟩
  · rw [shows, midUnit, unit, PMF.map_comp]; rfl
  · rw [mul_one, Call.charge, if_neg (Option.some_ne_none _)]; exact le_mul_of_one_le_left' one
  · rw [fixed_planning] at hr
    obtain ⟨q, hq, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have opened (n) : (pad ({} : T.Plan) (fun n => ({ pick := (q n).1, values := (q n).2, v := v.2 n } : T.Plan)) n).closed = none := by unfold pad; split_ifs <;> rfl
    refine ⟨?_, fun n p hp => ?_, .pure (fun n => (pad ({} : T.Plan) (fun n => ({ pick := (q n).1, values := (q n).2, v := v.2 n } : T.Plan)) n).sum),
      by rw [PMF.pure_map]; rfl, fun _ n c h => nomatch (opened n).symm.trans h⟩
    · rw [budget, if_neg not_false, loop_eq meets hL, mul_pow]
      exact mul_le_mul' (le_self_pow₀ (one_le_atRelease meets) (meets.sizes A).ne')
        (pow_le_pow_right' (one_le_atLast meets L) ((card_filter_le ..).trans (card_range _).le))
    · dsimp only [pad] at hp
      split_ifs at hp with l
      · have : q ⟨n, l⟩ ∈ (fixed ball (T.picking A k.pub)).support := fun z => hq (by rw [each_apply]; exact prod_eq_zero (mem_univ _) z)
        rw [fixed_picking] at this
        obtain ⟨x, -, h⟩ := (PMF.mem_support_bind_iff ..).1 this
        obtain ⟨w, -, h⟩ := (PMF.mem_support_map_iff ..).1 h
        exact picked_some _ _ _ ((congrArg Prod.fst h).trans hp)
  · rw [PMF.pure_bind, fakeUnit, unit]
    simp only [PMF.pure_map]; rfl
/-- The ties of the other attempts stay. -/
theorem match_keep {x : T.Act} {t : T.Plan} {K' : ℝ≥0∞} {S' : PMF (ℕ → Pair)} (pay : budget F L (y.1.after x, update y.2 n t) ≤ K') (pl : ∀ m, Planned ball (y.2 m)) (pt : t.pick = (y.2 n).pick)
    (tie : ¬ y.1.released → ∀ n c, (y.2 n).closed = some (some c, True) → (∀ i ∈ T.crew y.1.team, (y.2 n).images i ≠ none) ∧ S.map (· n) = target κ k y.1.team (y.2 n).images c)
    (same : ¬ (y.1.after x).released → ∀ m, m ≠ n → S'.map (· m) = S.map (· m))
    (own : ¬ (y.1.after x).released → ∀ c, t.closed = some (some c, True) → (∀ i ∈ T.crew y.1.team, t.images i ≠ none) ∧ S'.map (· n) = target κ k y.1.team t.images c) :
    Match F κ k ball L (some (y.1.after x, update y.2 n t)) K' (S'.map (summed' (y.1.after x, update y.2 n t))) := by
  refine ⟨pay, fun m => ?_, S', rfl, fun no m c => ?_⟩ <;> dsimp only <;> by_cases e : m = n
  · rw [e, update_self]; exact fun p hp => pl n p (pt ▸ hp)
  · rw [update_of_ne e]; exact pl m
  · rw [e, update_self]; exact own no c
  · rw [update_of_ne e, same no m e]; exact tie (fun d => no (.inl d)) m c
theorem budget_quiet {x : T.Act} (r : ¬ x.isRelease) {t : T.Plan} (e : t.closed = (y.2 n).closed) : budget F L (y.1.after x, update y.2 n t) = budget F L y := by
  rw [budget, budget, unclosed_update y x n e]
  simp only [Head.after, r, Bool.false_eq_true, or_false]
theorem map_update_ne {m : ℕ} (e : m ≠ n) (σ : PMF Pair) : (S.bind fun s => σ.map (update s n)).map (· m) = S.map (· m) := by
  simp only [PMF.map_bind, PMF.map_comp, comp_def, update_of_ne e]
  exact congrArg _ (funext fun s => PMF.map_const ..)
theorem map_update_self (σ : PMF Pair) : (S.bind fun s => σ.map (update s n)).map (· n) = σ := by
  simp only [PMF.map_bind, PMF.map_comp, comp_def, update_self, PMF.bind_const]
  exact PMF.map_id σ
theorem sum_update (s : ℕ → Pair) (σ : Pair) (t : T.Plan) : update (fun m => withSum (y.2 m) (update s n σ m)) n t = update (fun m => withSum (y.2 m) (s m)) n t := by
  funext m
  by_cases e : m = n
  · rw [e, update_self, update_self]
  · rw [update_of_ne e, update_of_ne e, update_of_ne e]
variable (pay : budget F L y ≤ K) (pl : ∀ m, Planned ball (y.2 m))
  (tie : ¬ y.1.released → ∀ n c, (y.2 n).closed = some (some c, True) → (∀ i ∈ T.crew y.1.team, (y.2 n).images i ≠ none) ∧ S.map (· n) = target κ k y.1.team (y.2 n).images c)
include pay pl tie
theorem follows_draw {i tw} (ok : n < T.size y.1.team ∧ y.1.Allows n (y.2 n).toShot (.draw i tw)) : Follows F κ k ball L (some y) K (S.map (summed' y)) (.act b n (.draw i tw)) := by
  refine allowed ball ok S inside (fun w => (some w, [])) (fun w => { y.2 n with images := update (y.2 n).images i (some w) }) (fun _ => S) (f := 1) (K' := K)
    (by rw [midStep, PMF.map_comp]; rfl) (mul_one K).le (free_act _)
    (fun w _ => match_keep ((budget_quiet (y := y) (x := .draw i tw) Bool.false_ne_true (by rfl)).trans_le pay) pl rfl tie (fun _ _ _ => rfl) fun no c h => ?_) (.of_eq ?_ le_rfl)
  · exact ((tie (fun d => no (.inl d)) n c h).1 i ok.2.1 ok.2.2).elim
  · refine (PMF.bind_comm ..).trans (congrArg _ (funext fun s => ?_))
    rw [show T.fakeStep κ k ball L y.1.team (.draw i tw) (withSum (y.2 n) (s n)) = inside.map fun w =>
      ((some w, []), withSum { y.2 n with images := update (y.2 n).images i (some w) } (s n)) from rfl, PMF.map_comp]
    rfl
theorem follows_score {i c} (ok : n < T.size y.1.team ∧ y.1.Allows n (y.2 n).toShot (.score i c)) : Follows F κ k ball L (some y) K (S.map (summed' y)) (.act b n (.score i c)) := by
  let a : Shows (Option ℤ) × T.Plan := if T.Others y.1.team i ((y.2 n).scored · ≠ none) then
    ((some (y.2 n).v, []), { y.2 n with scored := update (y.2 n).scored i (some c), shown := some (y.2 n).v }) else ((none, []), { y.2 n with scored := update (y.2 n).scored i (some c) })
  have e : a.2.closed = (y.2 n).closed ∧ a.2.pick = (y.2 n).pick ∧ a.2.images = (y.2 n).images := by simp only [a]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  refine allowed ball ok S (.pure ()) (fun _ => a.1) (fun _ => a.2) (fun _ => S) (f := 1) (K' := K) ?_ (mul_one K).le (free_act _)
    (fun w _ => match_keep ((budget_quiet (y := y) (x := .score i c) Bool.false_ne_true e.1).trans_le pay) pl e.2.1 tie (fun _ _ _ => rfl) fun no c h => ?_) (.of_eq ?_ le_rfl)
  · rw [midStep, PMF.pure_map]
    refine (PMF.pure_map ..).trans (congrArg _ ?_)
    simp only [a]; split_ifs <;> rfl
  · rw [e.2.2]; exact tie (fun d => no (.inl d)) n c (e.1 ▸ h)
  · rw [PMF.pure_bind]
    refine congrArg S.bind (funext fun s => .symm ((PMF.pure_map ..).trans (congrArg _ ?_)))
    by_cases o : T.Others y.1.team i ((y.2 n).scored · ≠ none)
    · rw [if_pos (show T.Others y.1.team i ((withSum (y.2 n) (s n)).scored · ≠ none) from o)]; simp only [a, if_pos o]; rfl
    · rw [if_neg (show ¬ T.Others y.1.team i ((withSum (y.2 n) (s n)).scored · ≠ none) from o)]; simp only [a, if_neg o]; rfl
include meets hk
theorem follows_release {π} (ok : n < T.size y.1.team ∧ y.1.Allows n (y.2 n).toShot (.release π)) : Follows F κ k ball L (some y) K (S.map (summed' y)) (.act b n (.release π)) := by
  obtain ⟨no, c, v, hc, -⟩ := id ok.2
  refine allowed ball ok S (T.onCosets κ k y.1.team c fun i => ((y.2 n).images i).getD 0) (fun u => (some (∑ i, u i + shifted c k.2), []))
    (fun _ => y.2 n) (fun u => given S (· n = ∑ i, u i + shifted c k.2)) (f := atRelease F) (K' := atLast F L ^ #(unclosed y)) ?_ ?_ (free_act _)
    (fun u _ => match_keep ?_ pl rfl tie (fun d => (d (.inr rfl)).elim) fun d => (d (.inr rfl)).elim) ?_
  · rw [midStep, PMF.map_comp, hc]; rfl
  · rwa [budget, if_neg no, mul_comm] at pay
  · rw [budget, if_pos (by exact Or.inr rfl), one_mul, unclosed_update y _ n rfl]
  · have := (release_ratio meets hk y.1.team (y.2 n).images c).bind_left fun σ => (given S (· n = σ)).map fun s =>
      (((some σ, []), update (fun m => withSum (y.2 m) (s m)) n (withSum (y.2 n) (s n))) : Shows (Option Pair) × (ℕ → T.Plan))
    rw [PMF.bind_map, ← (tie no n c hc).2, split_given] at this
    exact fun a => (this a).trans_eq (congrArg (fun l : PMF _ => atRelease F * l a) (congrArg S.bind (funext fun s =>
      (PMF.pure_map (fun a : Shows (Option Pair) × T.Plan => (a.1, update (fun m => withSum (y.2 m) (s m)) n a.2)) ((some (s n), []), withSum (y.2 n) (s n))).symm)))
theorem follows_last (hL : 0 < L) {i tw msg shift} (ok : n < T.size y.1.team ∧ y.1.Allows n (y.2 n).toShot (.last i tw msg shift)) : Follows F κ k ball L (some y) K (S.map (summed' y)) (.act b n (.last i tw msg shift)) := by
  obtain ⟨hi, no, op⟩ := id ok.2
  have cut (w) : budget F L (y.1.after (.last i tw msg shift), update y.2 n (closing y.1.team (y.2 n) i w)) * atLast F L = budget F L y := by
    rw [budget, budget, ← unclosed_close y (.last i tw msg shift) ok.1 op (t := closing y.1.team (y.2 n) i w) (Option.some_ne_none _), pow_succ, mul_assoc]
    simp only [Head.after, Act.isRelease, Bool.false_eq_true, or_false]
  have same (w w') : budget F L (y.1.after (.last i tw msg shift), update y.2 n (closing y.1.team (y.2 n) i w)) =
      budget F L (y.1.after (.last i tw msg shift), update y.2 n (closing y.1.team (y.2 n) i w')) := by
    have := unclosed_update (y.1, update y.2 n (closing y.1.team (y.2 n) i w')) (.last i tw msg shift) n (t := closing y.1.team (y.2 n) i w) (by dsimp only; rw [update_self]; rfl)
    rw [update_idem] at this
    rw [budget, budget, this]; rfl
  have full (w) (c) (h : (closing y.1.team (y.2 n) i w).closed = some (some c, True)) : (y.2 n).pick.map (·.2) = some c ∧
      ∀ j ∈ T.crew y.1.team, (closing y.1.team (y.2 n) i w).images j ≠ none := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨h1, fun j hj => ?_⟩
    by_cases e : j = i
    · simp [closing, e]
    · simpa [closing, e] using of_eq_true h2 j hj e
  have join {B : Type} (p : PMF B) (w : B → Common.Vec 8 Fq) (u : B → Fin 1024 → Out) (σ : B → PMF Pair)
      (mid : (y.2 n).pick.elim (inside.map (·, (y.2 n).values)) (T.givenPick ball y.1.team k.pub shift) = p.map fun a => (w a, u a))
      (own : ∀ a c, (y.2 n).pick.map (·.2) = some c → σ a = target κ k y.1.team (update (y.2 n).images i (some (w a))) c)
      (r : RatioLe (atLast F L) (p.bind fun a => (σ a).map fun s => (w a, u a, s))
        ((fixed ball ((y.2 n).pick.elim (pure none) fun p => firstSome (T.round (T.seen κ) k.pub y.1.team (y.2 n).toShot shift p) L)).bind
          fun o => o.elim (inside.map (·, (y.2 n).values, 0)) PMF.pure)) : Follows F κ k ball L (some y) K (S.map (summed' y)) (.act b n (.last i tw msg shift)) := by
    refine allowed ball ok S p (fun a => (some (w a), T.writes y.1.team k.pub msg (cells (w a) + shift) (u a))) (fun a => closing y.1.team (y.2 n) i (w a))
      (fun a => S.bind fun s => (σ a).map (update s n)) ?_ ((cut 0).trans_le pay) (free_act _)
      (fun a _ => match_keep (same ..).le pl rfl tie (fun _ m e => map_update_ne e _) fun _ c h => ⟨(full _ c h).2, (map_update_self _).trans (own a c (full _ c h).1)⟩) ?_
    · rw [midStep, mid, PMF.map_comp, PMF.map_comp]; rfl
    · simp only [fake_last, PMF.map_bind, PMF.map_comp, comp_def, update_self, sum_update]
      rw [PMF.bind_comm]
      refine RatioLe.bind_right S fun s _ => ?_
      have := r.map fun a => (((some a.1, T.writes y.1.team k.pub msg (cells a.1 + shift) a.2.1),
        update (fun m => withSum (y.2 m) (s m)) n (withSum (closing y.1.team (y.2 n) i a.1) a.2.2)) : Shows (Option (Common.Vec 8 Fq)) × (ℕ → T.Plan))
      simpa only [PMF.map_bind, PMF.map_comp, comp_def] using this
  cases hp : (y.2 n).pick with
  | none =>
    refine join inside id (fun _ => (y.2 n).values) (fun _ => .pure 0) (by rw [hp]; rfl) (fun _ c h => by rw [hp] at h; cases h) (.of_eq ?_ (one_le_atLast meets L))
    simp only [hp, Option.elim, fixed_pure, PMF.pure_bind, PMF.pure_map]; rfl
  | some p =>
    refine join (T.givenPick ball y.1.team k.pub shift p) (·.1) (·.2) (fun r => given (wide T (T.seen κ) y.1.team p) (solved T k.pub y.1.team (y.2 n).toShot p · = r.1))
      (by rw [hp]; exact (PMF.map_id _).symm) (fun r c h => ?_) fun a => ?_
    · rw [hp] at h
      rw [← Option.some.inj h, target_closing κ k hi no]
    · obtain ⟨-, -, -, -, -, -, h0, h1, s1, s2, s0⟩ := meets.ranges
      have d0 : ENNReal.ofReal (1 - Real.exp (-L / 262400)) ≠ 0 := (ENNReal.ofReal_pos.2 (cap_pos hL)).ne'
      rw [hp, Option.elim_some, atLast, ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl d0) (.inl (by simp))]
      refine (loop_ratio T _ k.pub y.1.team (y.2 n).toShot shift (pl n p hp) h0 h1 (s1 _) (s2 _) (s0 _) (meets.even κ k hk _) (meets.crews _).1 L a).trans
        (mul_le_mul_right ?_ _)
      rw [PMF.bind_apply]
      exact le_trans (by simp) (ENNReal.le_tsum (some a))
omit pay pl tie
variable (ball)
theorem mid_fake (hL : 0 < L) (u : Prog T.Call (fun x => Shows x.Reply) Unit) :
    Below (T.shows (T.midUnit κ k ball)) (T.fakeUnit κ k ball L) (fun x r => x.charge (.ofReal (loopFactor F L)) 1 r) 1 u (point none) (point none) := by
  have := below_sim (c := fun (x : T.Call) r => x.charge (.ofReal (loopFactor F L)) 1 r) (Match F κ k ball L)
    (fun s K P m => by cases s; exacts [m.1, (one_le_budget meets L _).trans m.1]) (fun s K P x m => show Follows F κ k ball L s K P x from ?_) u none _ _ ⟨le_rfl, rfl⟩
  · convert this using 1
    funext t
    rw [PMF.pure_apply, point]
  obtain _ | ⟨b, A, e⟩ | ⟨b, n, x⟩ := x
  · exact follows_still (k.pub, []) m (if_neg not_false) (PMF.pure_map ..) fun _ _ => rfl
  · obtain _ | y := s
    · exact m.2 ▸ follows_start meets hL m.1 A e
    · refine follows_still (none, []) m (by rw [Call.charge, if_pos rfl]) (PMF.pure_map ..) fun t ht => ?_
      obtain ⟨-, -, S, rfl, -⟩ := m
      obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ht
      rfl
  obtain _ | y := s
  · exact follows_still (none, []) m (free_act ..) (PMF.pure_map ..) fun t ht => by rw [m.2] at ht; rw [(PMF.mem_support_pure_iff ..).1 ht]; rfl
  by_cases ok : n < T.size y.1.team ∧ y.1.Allows n (y.2 n).toShot x
  · obtain ⟨pay, pl, S, rfl, tie⟩ := m
    cases x
    exacts [follows_draw pay pl tie ok, follows_last meets hk pay pl tie hL ok, follows_score pay pl tie ok, follows_release meets hk pay pl tie ok]
  · refine follows_still (none, []) m (free_act ..) (by rw [shows, midUnit, unit, if_neg ok]; exact PMF.pure_map ..) fun t ht => ?_
    obtain ⟨-, -, S, rfl, -⟩ := m
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ht
    exact if_neg ok
end Glaze.Game.Joined.Test
