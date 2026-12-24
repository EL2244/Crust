import Ml87.Glaze.Joined.Proof.Core.Marks
import Ml87.Glaze.Centred.JointTest.Proof.RealMid
-- A copy of `Glaze.Joined.Proof.Core.BlockMid` at the constants of ML-DSA-87.
/-! # A block of the game against the middle host -/
noncomputable section
namespace Glaze.Game.Joined.Test
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest Core Units
open JointTest.Test.View (div_le_of_le map_fst_apply)
open Finset hiding image
open scoped ENNReal
variable {T : Test} {good : T.Known → Key → Prop} {F : Figures} (meets : T.Meets good F) {κ : T.Known} {k : Key} (hk : good κ k) (ball : Dig → Out)
variable {ball}
attribute [local irreducible] writes picked givenPick picks replan
/-- The weight that a release leaves on an attempt. -/
def View.extra (A : T.Team) (v : T.View) : ℝ≥0∞ := v.last.elim 1 fun e => xi meets hk A v.chal v.twists (fun i => e.1 i) (v.shown.getD 0)
/-- The mass that the tilted draw must cover at the value `s` of attempt `n`. -/
def Page.due (V : T.Page) (n : ℕ) (s : ℤ) : ℝ≥0∞ := if (V.2 n).last = none then (T.total V.1.team).map (·.1) s else
  T.top V.1.team s * ind (T.safe V.1.team V.1.entries V.1.tossed n (V.2 n).chal s)
def View.fits (v : T.View) (s : ℤ) : ℝ≥0∞ := ind (∀ s', v.shown = some s' → s' = s)
theorem View.Ok.ready {A done} {v : T.View} (h : v.Ok k ball A done) {c b} (hc : v.closed = some (some c, b)) (hs : v.shown ≠ none) : Ready A v.chal v.twists :=
  ⟨by simpa [View.chal, hc] using h.fit c b hc, fun i => Option.ne_none_iff_exists'.1 fun a => h.opened hs i.2 ((h.twist i).1 a)⟩
theorem sum_fits {v : T.View} {s} (h : v.shown = some s) (g : ℤ → ℝ≥0∞) : ∑' t, g t * v.fits t = g s := by
  rw [tsum_eq_single s fun t e => by rw [View.fits, ind_neg fun c => e (c s h).symm, mul_zero], View.fits, ind_pos fun _ q => Option.some.inj (q.symm.trans h), mul_one]
/-- One attempt of the game, short of the toss. -/
theorem real_at {V : T.Page} (ok : V.Ok k ball) (n : ℕ) (hm : ∀ e, (V.2 n).last = some e → ¬ e.2) :
    (V.realAt κ k (marks meets hk) n fun _ => 1) ≤ .ofReal F.k ^ F.h * (V.2 n).extra meets hk V.1.team *
      ((V.2 n).flat V.1.team * (V.2 n).values * (V.2 n).nonces κ k V.1.team) * ∑' s, V.due n s * (V.2 n).fits s := by
  have h := ok.1 n
  cases l : (V.2 n).last with
  | none =>
    simp only [View.extra, View.nonces, Page.due, l, Option.elim, if_true, mul_one]
    cases s : (V.2 n).shown with
    | none =>
      simp only [View.fits, s, reduceCtorEq, false_imp_iff, implies_true, ind_pos, mul_one, PMF.tsum_coe]
      exact (View.real_hidden meets hk h s).trans_eq (mul_assoc ..)
    | some s' =>
      rw [sum_fits s, map_fst_apply]
      simpa only [mul_assoc, mul_one] using View.real_plain meets hk h s l fun _ => 1
  | some e =>
    obtain ⟨-, c, s, h2, h3, h4⟩ := h.last (l ▸ Option.some_ne_none _)
    have r := h.ready h2 (h4 ▸ Option.some_ne_none _)
    have ch : (V.2 n).chal = c := by rw [View.chal, h2]; rfl
    refine (View.real_released meets hk h h4 l (hm e l) (fun i => (r.2 i).choose_spec) (S := T.safe V.1.team V.1.entries V.1.tossed n (V.2 n).chal s)
      (fun y b t m => ?_) (release_spec meets hk r).2.1).trans_eq ?_
    · have no := not_or.1 fun q => m ⟨c, True, s, h2, h4, q⟩
      have tw : (fun j => (((V.2 n).slot V.1.team y b).drawn j).map (·.1)) = (V.2 n).twists := funext fun j => by
        by_cases hj : j ∈ T.crew V.1.team
        · obtain ⟨d, hd⟩ := t ⟨j, hj⟩
          simp only [View.slot, dif_pos hj, hd, Option.map_some]
          exact (r.2 ⟨j, hj⟩).choose_spec.symm
        · simp only [View.slot, dif_neg hj, Option.map_none]
          exact ((h.twist j).2 (by_contra fun a => hj (h.crew j a))).symm
      have := no.2
      rw [Slot.Rare, tw] at this
      simp only [slot_drawn] at this
      exact ⟨(not_not.1 no.1).1, ch ▸ (not_not.1 no.1).2, this⟩
    · rw [sum_fits h4, Page.due, if_neg (l ▸ Option.some_ne_none _), View.extra, l, h4]
      simp only [Option.elim, Option.getD]
      ring
theorem mid_one (V : T.Page) : (midB κ k (some V) fun _ => 1) = (∏ n : Fin (T.size V.1.team), (V.2 n).flat V.1.team * (V.2 n).values * (V.2 n).nonces κ k V.1.team) *
    mean (each _ fun n : Fin (T.size V.1.team) => (V.2 n).plan) fun q => ∑' v : Fin (T.size V.1.team) → ℤ, (∏ n : Fin (T.size V.1.team), (V.2 n).fits (v n)) *
      T.tilted V.1.team V.1.entries (fun n => (q n).1.map (·.2)) (V.1.tossed, v) := by
  refine (prodF_eq (Λ := fun n : Fin (T.size V.1.team) => (V.2 n).mid κ k V.1.team) _ (fun n => (V.2 n).planned) (fun _ _ => rfl) _).trans ?_
  rw [← (Equiv.arrowProdEquivProdArrow _ (fun _ => Picks) fun _ => ℤ).symm.tsum_eq, ENNReal.tsum_prod', mean, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun q => ?_
  rw [each_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  simp only [View.ahead, prod_mul_distrib, mul_one, mul_assoc]
  rfl
include meets in
/-- The planned toss and values cover the masses that are due. -/
theorem cover {V : T.Page} (ok : V.Ok k ball) : T.toss V.1.team V.1.tossed * ∏ n : Fin (T.size V.1.team), ∑' s, V.due n s * (V.2 n).fits s ≤
    .ofReal F.Z ^ T.size V.1.team * mean (each _ fun n : Fin (T.size V.1.team) => (V.2 n).plan) fun q => ∑' v : Fin (T.size V.1.team) → ℤ, (∏ n : Fin (T.size V.1.team), (V.2 n).fits (v n)) *
      T.tilted V.1.team V.1.entries (fun n => (q n).1.map (·.2)) (V.1.tossed, v) := by
  rw [← mean_mul]
  refine le_mean _ fun q hq => ?_
  have hq (n : Fin (T.size V.1.team)) : q n ∈ (V.2 n).plan.support := fun z => hq (by rw [each_apply]; exact prod_eq_zero (mem_univ n) z)
  rw [← tsum_prod_pi (σ := fun _ => ℤ) (fun _ => 0) fun (n : Fin (T.size V.1.team)) s => V.due n s * (V.2 n).fits s, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun v => ?_
  rw [prod_mul_distrib, ← mul_assoc, mul_left_comm, mul_comm]
  refine mul_le_mul_right ?_ _
  have tilt := meets.tilt V.1.team V.1.entries (fun n => (q n).1.map (·.2)) (fun n x hx => by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact ((ok.1 n).plan _ (hq n)).1 c hc) V.1.tossed v
  by_cases z : ∀ n : Fin (T.size V.1.team), (V.2 n).last = none
  · simpa only [Page.due, z, if_true] using tilt.1
  obtain ⟨a, ha⟩ := not_forall.1 z
  obtain ⟨-, c, s, h2, -⟩ := (ok.1 a).last ha
  have ch : (V.2 a).chal = c := by rw [View.chal, h2]; rfl
  rw [← mul_prod_erase _ _ (mem_univ a), Page.due, if_neg ha, prod_congr rfl fun (j : Fin (T.size V.1.team)) hj => show V.due j (v j) = _ from if_pos (by_contra fun b => ne_of_mem_erase hj (Fin.ext (ok.2 j a b ha)))]
  by_cases safe : T.safe V.1.team V.1.entries V.1.tossed a (V.2 a).chal (v a)
  · rw [ind_pos safe, mul_one, ← mul_assoc]
    exact tilt.2 a c (((ok.1 a).plan _ (hq a)).2 _ h2) (ch ▸ safe)
  · rw [ind_neg safe, mul_zero, zero_mul, mul_zero]; exact zero_le
/-- The weights that releases leave on a block. -/
def Page.extra (V : T.Page) : ℝ≥0∞ := ∏ n : Fin (T.size V.1.team), (V.2 n).extra meets hk V.1.team
theorem real_le_mid {V : T.Page} (ok : V.Ok k ball) (hm : ∀ n : Fin (T.size V.1.team), ∀ e, (V.2 n).last = some e → ¬ e.2) :
    (realB κ k (marks meets hk) (some V) fun _ => 1) ≤ .ofReal (F.Z * F.k ^ F.h) ^ T.size V.1.team * V.extra meets hk * midB κ k (some V) fun _ => 1 := by
  have k0 : 0 ≤ F.k := zero_le_one.trans meets.ranges.1
  have := prodF_prod (fun n : Fin (T.size V.1.team) => (V.2 n).real_sums κ k V.1.team (marks meets hk V.1.team V.1.entries V.1.tossed n)) fun _ _ => 1
  simp only [prod_const_one] at this
  rw [realB_eq, this, mid_one, ENNReal.ofReal_mul (zero_le_one.trans meets.ranges.2.1), ENNReal.ofReal_pow k0, mul_pow]
  refine (mul_le_mul_right (prod_le_prod' fun (n : Fin (T.size V.1.team)) _ => real_at meets hk ok n (hm n)) _).trans ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_left_comm]
  refine (mul_le_mul_right (cover meets ok) _).trans_eq ?_
  rw [Page.extra]; ring
/-- The potential. -/
def potential (K : ℝ≥0∞) : Option T.Page → ℝ≥0∞
  | none => 1
  | some V => if ∃ n : Fin (T.size V.1.team), ∃ e, (V.2 n).last = some e ∧ e.2 then ⊤ else (K ^ T.size V.1.team * V.extra meets hk) ^ F.α * midB κ k (some V) fun _ => 1
theorem potential_update (K : ℝ≥0∞) {V : T.Page} (n : Fin (T.size V.1.team)) (x : T.Act) {w : T.View} (l : (V.2 n).last = none) (l' : w.last = none) :
    potential meets hk K (some (V.1.after x, update V.2 n w)) = if ∃ n : Fin (T.size V.1.team), ∃ e, (V.2 n).last = some e ∧ e.2 then ⊤ else
      (K ^ T.size V.1.team * V.extra meets hk) ^ F.α * midB κ k (some (V.1.after x, update V.2 n w)) fun _ => 1 := by
  have e (f : T.View → ℝ≥0∞) (h : f w = f (V.2 n)) (j : ℕ) : f (update V.2 n w j) = f (V.2 j) := by
    by_cases c : j = n
    · rw [c, update_self, h]
    · rw [update_of_ne c]
  have e' (j : ℕ) : (update V.2 n w j).last = (V.2 j).last := by
    by_cases c : j = n
    · rw [c, update_self, l, l']
    · rw [update_of_ne c]
  have ex : Page.extra meets hk (V.1.after x, update V.2 n w) = V.extra meets hk :=
    prod_congr rfl fun j _ => e (fun v => v.extra meets hk V.1.team) (by simp only [View.extra, l, l', Option.elim]) j
  simp only [potential, e', ex]
  rfl
include meets hk
variable (ball)
/-- The moment on replies with no mark, less the charges. -/
theorem real_mid (u : Prog T.Call (fun x => T.Full x.Reply) Unit) :
    worth (T.realUnit κ k ball (marks meets hk)) (T.midUnit κ k ball) (fun _ r => ¬ r.2.2)
      (fun x r => x.charge (.ofReal (F.Z * F.k ^ F.h) ^ F.α) (.ofReal F.M) r.1) F.α u (point none) (point none) ≤ 1 := by
  obtain ⟨hk1, hZ, ha, hM, -⟩ := meets.ranges
  have a0 : 0 ≤ F.α := by linarith
  set K := ENNReal.ofReal (F.Z * F.k ^ F.h)
  have pt {σ : Type} : point (none : Option σ) = fun t => ind (none = t) := funext fun t => by cases t <;> simp [point, ind]
  rw [pt, pt]
  refine Tree.worth_le (V := T.tree k ball) (potential meets hk K) real_steps mid_covers _ _ ha (fun z h => ?_) (fun z x h => ?_) u (z := none) nofun
  · obtain _ | V := z
    · simp [realB, midB, potential]
    · rw [potential]
      split_ifs with m
      · exact le_top
      · exact div_le_of_le ha (real_le_mid meets hk (h V rfl) fun n e a b => m ⟨n, e, a, b⟩)
  have covers (x) (G) := (mid_covers (κ := κ)).2 z x G h
  obtain _ | ⟨b, A, e⟩ | ⟨b, n, x⟩ := x
  · rw [after_key]; simp [bareFull, Call.charge, Call.Released]
  · obtain _ | V := z
    swap; · rw [after_again]; simp [bareFull, Call.charge]
    refine (Tree.after_mono (G := fun _ w => midB κ k w fun _ => 1) fun ω => ?_).trans ((covers _ fun _ => 1).trans (by simp [midB, potential]))
    refine (if_pos not_false).trans_le ?_
    show (if some ω = none then 1 else (K ^ F.α) ^ T.size A)⁻¹ * potential meets hk K (some (Page.first k ball A e ω)) ≤ midB κ k (some (Page.first k ball A e ω)) _
    rw [if_neg (Option.some_ne_none _), potential, if_neg (by simp [Page.first, fresh]), ← mul_assoc]
    refine mul_le_of_le_one_left' (le_trans (le_of_eq (congrArg _ ?_)) (ENNReal.inv_mul_le_one ((K ^ F.α) ^ T.size A)))
    simp only [Page.extra, Page.first, View.extra, fresh, Option.elim, prod_const_one, mul_one]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm]
  obtain _ | V := z
  · rw [after_early]; cases x <;> simp [bareFull, Call.charge, Call.Released]
  by_cases o : V.Open n x
  swap; · rw [after_shut o]; cases x <;> simp [bareFull, Call.charge, Call.Released]
  obtain ⟨n, rfl⟩ : ∃ m : Fin (T.size V.1.team), m.val = n := ⟨⟨n, o.1⟩, rfl⟩
  have ok := h V rfl
  have l := (ok.1 n).last_none o.2
  rw [potential]
  split_ifs with m
  · exact le_top
  have plain (hr : ∀ s, ((V.2 n).move k ball V.1.team x s).last = none ∧ Call.charge (K ^ F.α) (.ofReal F.M) (.act b n x) ((V.2 n).reply k V.1.team x s).1 = 1) :
      (T.tree k ball).after (some V) (.act b n x) (fun r w => @ite _ (¬ r.2.2) (propDecidable _) ((Call.charge (K ^ F.α) (.ofReal F.M) (.act b n x) r.1)⁻¹ * potential meets hk K w) 0) ≤
        (K ^ T.size V.1.team * V.extra meets hk) ^ F.α * midB κ k (some V) fun _ => 1 := by
    refine le_trans ?_ (mul_le_mul_right ((covers (.act b n x) fun _ => 1).trans_eq (by simp only [mean_const])) _)
    rw [← Tree.after_mul, after_open o, after_open o]
    refine View.after_mono fun s _ => ?_
    split_ifs
    · exact zero_le
    · rw [(hr s).2, inv_one, one_mul, potential_update meets hk K n x l (hr s).1, if_neg m]
  cases x with
  | release π =>
    obtain ⟨no, c, s, h2, h3, h4, -⟩ := id o.2
    have r := (ok.1 n).ready h2 (h4 ▸ Option.some_ne_none _)
    have all (j) : (V.2 j).last = none := by_contra fun a => no ((ok.1 j).last a).1
    have one : V.extra meets hk = 1 := prod_eq_one fun j _ => by rw [View.extra, all]; rfl
    have step := (covers (.act b n (.release π)) fun y => xi meets hk V.1.team (V.2 n).chal (V.2 n).twists (fun i => y.1.2.1 i) s ^ F.α).trans
      ((mid_holds V).mono (g' := fun _ => .ofReal F.M * 1) (by
        rintro _ ⟨z, hz, rfl⟩
        refine (unit_open o (hz n) _).trans_le ?_
        rw [midStep, mean_map, mul_one, congrArg Shot.closed (hz n), congrArg Shot.images (hz n)]
        refine le_of_eq_of_le (mean_congr _ fun y _ => ?_) ((release_spec meets hk r).1 (fun i => ((V.2 n).images i).getD 0) s)
        exact congrArg (fun y => xi meets hk V.1.team (V.2 n).chal (V.2 n).twists y s ^ F.α) (funext fun i => dif_pos i.2)))
    rw [(mid_holds V).mul] at step
    refine le_trans ?_ ((mul_le_mul_right step ((ENNReal.ofReal F.M)⁻¹ * (K ^ T.size V.1.team) ^ F.α)).trans ?_)
    · rw [← Tree.after_mul, after_open o, after_open o]
      refine View.after_mono fun e _ => ?_
      split_ifs with a
      · exact zero_le
      have ex : Page.extra meets hk (V.1.after (.release π), update V.2 n ((V.2 n).move k ball V.1.team (.release π) e)) =
          xi meets hk V.1.team (V.2 n).chal (V.2 n).twists (fun i => e.1 i) s := by
        refine (prod_eq_single n (fun j _ hj => ?_) fun q => (q (mem_univ _)).elim).trans ?_
        · show View.extra meets hk _ (update V.2 n _ j) = 1
          rw [update_of_ne fun c => hj (Fin.ext c), View.extra, all]; rfl
        · show View.extra meets hk _ (update V.2 n _ n) = _
          rw [update_self]
          simp only [View.extra, View.move, h4, Option.elim, Option.getD]; rfl
      rw [potential, if_neg, ex, ENNReal.mul_rpow_of_nonneg _ _ a0, mul_assoc, mul_assoc, ← (mid_holds _).mul]
      · simp only [mul_one]; exact le_of_eq (congrArg₂ _ (congrArg _ (if_pos (Option.some_ne_none _))) rfl)
      · rintro ⟨j, e', q, q'⟩
        dsimp only at q
        by_cases c : j.val = n
        · rw [c, update_self] at q
          cases q; exact a q'
        · exact nomatch (all j).symm.trans ((congrArg View.last (update_of_ne c ..)).symm.trans q)
    · rw [one, mul_one, mul_comm _ (_ ^ F.α), mul_assoc, ← mul_assoc (_⁻¹)]
      exact mul_le_mul_right (mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)) _
  | _ => exact plain fun s => ⟨l, if_neg not_false⟩
end Glaze.Game.Joined.Test
