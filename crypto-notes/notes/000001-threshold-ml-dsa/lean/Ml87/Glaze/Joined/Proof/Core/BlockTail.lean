import Ml87.Glaze.Joined.Proof.Core.Marks
-- A copy of `Glaze.Joined.Proof.Core.BlockTail` at the constants of ML-DSA-87.
/-! # A release with a mark is rare -/
noncomputable section
namespace Glaze.Game.Joined.Test
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest Core Units
open Finset hiding image
open scoped ENNReal
variable {T : Test} {good : T.Known → Key → Prop} {F : Figures} (meets : T.Meets good F) {κ : T.Known} {k : Key} (hk : good κ k) (ball : Dig → Out)
variable {ball} {p : T.Head} {n : ℕ} {v : T.View}
attribute [local irreducible] writes picked givenPick picks replan
section Tail
variable (A : T.Team) (e : T.Entries) (ω : T.Toss) (n : ℕ)
/-- The test can pass outside the safe case. -/
def Risky (c : Chal) (x : ℤ × Bool) : Prop := (∃ π, T.passes A e ω n c x.1 π) ∧ ¬ (x.2 ∧ T.safe A e ω n c x.1)
/-- Its chance, on the value `o` if one is shown. -/
def risk (o : Option ℤ) (c : Chal) : ℝ≥0∞ := mean (T.total A) fun x => ind (∀ s, o = some s → s = x.1) * ind (Risky A e ω n c x)
variable (k ball) in
/-- The chance over what the view does not show yet. -/
def unseen (v : T.View) : ℝ≥0∞ :=
  v.closed.elim (if v.shown = none then mean (T.picks k ball A) fun q => (q.1.map (·.2)).elim 0 (risk A e ω n none) else 0) fun d => d.1.elim 0 (risk A e ω n v.shown)
theorem risk_sum (c) : ∑' s, risk A e ω n (some s) c = risk A e ω n none c := by
  simp only [risk, mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single x.1 fun s hs => by rw [ind_neg fun a => hs (a s rfl), zero_mul, mul_zero],
    ind_pos (p := ∀ _, some _ = _ → _) (by simp), ind_pos (p := ∀ _, none = _ → _) (by simp)]
theorem risk_some (c s) : ∑' b, T.total A (s, b) * ind (Risky A e ω n c (s, b)) ≤ risk A e ω n (some s) c := by
  rw [risk, mean, ENNReal.tsum_prod']
  refine le_trans (le_of_eq (tsum_congr fun b => ?_)) (le_of_eq_of_le (by rfl) (ENNReal.le_tsum s))
  rw [ind_pos (p := ∀ _, _ → _) (by simp), one_mul]
end Tail
theorem sum_opening : ∑' (w : Common.Vec 8 Fq) (_ : Fin 1024 → Out), inside w * (Fintype.card (Fin 1024 → Out) : ℝ≥0∞)⁻¹ * 1 = 1 :=
  (View.mean_opening fun _ => 1).symm.trans (mean_const ..)
variable (k ball) in
/-- The potential for the test. -/
def tailPot (K : ℝ≥0∞) (p : T.Head) (n : ℕ) (v : T.View) : ℝ≥0∞ := K * v.flat p.team * v.values * unseen k ball p.team p.entries p.tossed n v
theorem tail_fall (K : ℝ≥0∞) (h : v.Ok k ball p.team p.released) {x : T.Act} (hx : p.Allows n v.toShot x) (r : ¬ x.isRelease) :
    v.after k ball p.team x (fun _ => tailPot k ball K p n) ≤ tailPot k ball K p n v := by
  have hs := h.unshown hx r
  cases x with
  | draw i tw =>
    have next (w) : tailPot k ball K p n (v.move k ball p.team (.draw i tw) w) = tailPot k ball K p n v * inside w := by
      rw [tailPot, View.flat_update (v' := v.move k ball p.team (.draw i tw) w) hx.1 hx.2 w rfl]
      exact (by intros; ring : ∀ a b c d e : ℝ≥0∞, a * (b * c) * d * e = a * b * d * e * c) _ _ _ _ _
    rw [View.after_draw, tsum_congr next, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  | last i tw msg shift =>
    have next (w y) : tailPot k ball K p n (v.move k ball p.team (.last i tw msg shift) (w, y)) = K * v.flat p.team *
        (inside w * (Fintype.card (Fin 1024 → Out) : ℝ≥0∞)⁻¹ *
          ((T.picked ball p.team k.pub (cells w + shift) y).map (·.2)).elim 0 (risk p.team p.entries p.tossed n none)) := by
      rw [tailPot, View.flat_update (v' := v.move k ball p.team (.last i tw msg shift) (w, y)) hx.1 hx.2.1 w rfl, View.values, if_neg (by simp [View.move])]
      simp only [unseen, View.move, hs, Option.elim_some]
      ring
    rw [View.after_last, tsum_congr fun w => tsum_congr fun y => next w y]
    simp only [ENNReal.tsum_mul_left (a := K * v.flat p.team)]
    rw [← mean_picks k ball shift fun q => (q.1.map (·.2)).elim 0 (risk p.team p.entries p.tossed n none), tailPot, View.values, if_pos hx.2.2, unseen, hx.2.2,
      Option.elim_none, if_pos hs, mul_one]
  | score i c =>
    have next (o) : tailPot k ball K p n (v.move k ball p.team (.score i c) o) =
        K * v.flat p.team * v.values * unseen k ball p.team p.entries p.tossed n (v.move k ball p.team (.score i c) o) := rfl
    by_cases o : T.Others p.team i (v.scored · ≠ none)
    · rw [View.after_score_last c _ o, tsum_congr fun s => next (some s), ENNReal.tsum_mul_left]
      refine mul_le_mul_right ?_ _
      simp only [unseen, View.move, Option.some_or, hs]
      rcases v.closed with _ | ⟨_ | c, b⟩ <;> simp [risk_sum]
    · rw [View.after_score_other c _ o]
      exact le_rfl
  | release π => exact (r rfl).elim
/-- The whole crew scored at the pick. -/
def View.AtPick (A : T.Team) (v : T.View) : Prop := ∃ c, v.closed = some (some c, True) ∧ ∀ i ∈ T.crew A, v.scored i = some c
/-- The potential for the rare nonces. -/
def rarePot (mk : T.Slot → Prop) (A : T.Team) (v : T.View) : ℝ≥0∞ := if v.shown = none then .ofReal F.k ^ F.h * v.flat A * v.values * .ofReal F.rare else
  if v.AtPick A then v.real κ k A mk fun s => ind (s.Rare meets hk A) else 0
theorem rare_shown {A mk done} (h : v.Ok k ball A done) (all : ∀ i ∈ T.crew A, v.scored i ≠ none) :
    ∑' s, rarePot meets hk mk A { v with shown := some s } ≤ .ofReal F.k ^ F.h * v.flat A * v.values * .ofReal F.rare := by
  by_cases a : v.AtPick A
  swap
  · exact (ENNReal.tsum_eq_zero.2 fun s => (if_neg (Option.some_ne_none s)).trans (if_neg a)).trans_le zero_le
  obtain ⟨c, h2, h3⟩ := id a
  have r : Ready A c v.twists := ⟨h.fit c _ h2, fun i => Option.ne_none_iff_exists'.1 fun b => (h.score i c (h3 i i.2)).1 ((h.twist i).1 b)⟩
  choose w hw using fun i : T.crew A => Option.ne_none_iff_exists'.1 (h.score i c (h3 i i.2)).1
  have one (s : ℤ) : rarePot meets hk mk A { v with shown := some s } ≤ v.values * mean (T.joint κ k A (fun i => (r.2 i).choose) fun _ => c) fun x =>
      ind ((fun i => image k.1.2 (x.1 i)) = w ∧ x.2.1 = s) * ind (rare meets hk A c v.twists x.1) := by
    refine ((if_neg (Option.some_ne_none s)).trans (if_pos a)).trans_le (View.real_joint (v := { v with shown := some s }) rfl (fun i => (r.2 i).choose_spec) (fun i => h3 i i.2) hw
      (fun y _ => ind (rare meets hk A c v.twists y)) fun l b t => (mul_le_of_le_one_left' (ind_le_one _)).trans (ind_mono fun q => ?_))
    have tw : (fun j => ((View.slot A { v with shown := some s } l b).drawn j).map (·.1)) = v.twists := funext fun j => by
      by_cases hj : j ∈ T.crew A
      · obtain ⟨d, hd⟩ := t ⟨j, hj⟩
        simp only [View.slot, dif_pos hj, hd, Option.map_some]
        exact (r.2 ⟨j, hj⟩).choose_spec.symm
      · simp only [View.slot, dif_neg hj, Option.map_none]
        exact ((h.twist j).2 (by_contra fun a => hj (h.crew j a))).symm
    rw [Slot.Rare, tw] at q
    simp only [slot_drawn] at q
    simpa only [View.slot, h2, Option.bind_some, Option.getD_some] using q
  refine (ENNReal.tsum_le_tsum one).trans ?_
  rw [ENNReal.tsum_mul_left, ← View.mean_sum]
  refine (mul_le_mul_right ((mean_mono _ fun x _ => ?_).trans (((release_spec meets hk r).2.2 w).trans
    (mul_le_mul_left (mul_le_mul_left (View.pow_crew meets A) _) _))) _).trans_eq (by rw [View.flat_eq hw]; ring)
  rw [tsum_eq_single x.2.1 fun s hs => by rw [ind_neg fun q => hs q.2.symm, zero_mul], ← ind_and]
  exact ind_mono fun q => ⟨q.2, congrFun q.1.1⟩
theorem rare_fall (mk) (h : v.Ok k ball p.team p.released) {x : T.Act} (hx : p.Allows n v.toShot x) (r : ¬ x.isRelease) :
    v.after k ball p.team x (fun _ => rarePot meets hk mk p.team) ≤ rarePot meets hk mk p.team v := by
  have hs := h.unshown hx r
  rw [rarePot, if_pos hs]
  cases x with
  | draw i tw =>
    have next (w) : rarePot meets hk mk p.team (v.move k ball p.team (.draw i tw) w) = .ofReal F.k ^ F.h * v.flat p.team * v.values * .ofReal F.rare * inside w := by
      rw [rarePot, if_pos (by exact hs), View.flat_update (v' := v.move k ball p.team (.draw i tw) w) hx.1 hx.2 w rfl]
      exact (by intros; ring : ∀ a b c d e : ℝ≥0∞, a * (b * c) * d * e = a * b * d * e * c) _ _ _ _ _
    rw [View.after_draw, tsum_congr next, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  | last i tw msg shift =>
    have next (w y) : rarePot meets hk mk p.team (v.move k ball p.team (.last i tw msg shift) (w, y)) = .ofReal F.k ^ F.h * v.flat p.team * .ofReal F.rare *
        (inside w * (Fintype.card (Fin 1024 → Out) : ℝ≥0∞)⁻¹ * 1) := by
      rw [rarePot, if_pos (by exact hs), View.flat_update (v' := v.move k ball p.team (.last i tw msg shift) (w, y)) hx.1 hx.2.1 w rfl, View.values, if_neg (by simp [View.move])]
      ring
    rw [View.after_last, tsum_congr fun w => tsum_congr fun y => next w y]
    simp only [ENNReal.tsum_mul_left (a := .ofReal F.k ^ F.h * v.flat p.team * .ofReal F.rare)]
    rw [sum_opening, View.values, if_pos hx.2.2, mul_one, mul_one]
  | score i c =>
    by_cases o : T.Others p.team i (v.scored · ≠ none)
    · rw [View.after_score_last c _ o]
      refine rare_shown meets hk (h.move_none (done := False) hx) fun j hj => ?_
      by_cases q : j = i
      · subst q; simp [View.move]
      · simpa [View.move, q] using o j hj q
    · rw [View.after_score_other c _ o]
      exact (if_pos hs).le
  | release π => exact (r rfl).elim
variable (ball) in
/-- The potential of one attempt. -/
def markPot (p : T.Head) (n : ℕ) (v : T.View) : ℝ≥0∞ :=
  tailPot k ball (.ofReal F.k ^ F.h) p n v + rarePot meets hk (marks meets hk p.team p.entries p.tossed n) p.team v
theorem mark_release (h : v.Ok k ball p.team p.released) {π} (hx : p.Allows n v.toShot (.release π)) :
    v.after k ball p.team (.release π) (fun r w => if r.2.2 then w.real κ k p.team (marks meets hk p.team p.entries p.tossed n) fun _ => 1 else 0) ≤ markPot meets hk ball p n v := by
  obtain ⟨-, c, s, hc, all, hs, pass⟩ := id hx
  have hl := h.last_none hx
  have S (w : T.View) := w.real_sums κ k p.team (marks meets hk p.team p.entries p.tossed n)
  have step := View.real_step (κ := κ) (mk := marks meets hk p.team p.entries p.tossed n) h hx fun r => ind r.1.2.2
  refine le_trans (View.after_mono fun r _ => ?_) (step.ge.trans ?_)
  · split_ifs with m
    · exact (S _).mono fun _ _ => (ind_pos m).ge
    · exact zero_le
  refine ((S v).mono (g' := fun t => ∑ j : Bool, if j then ind (Risky p.team p.entries p.tossed n c (s, t.plain)) else ind (t.Rare meets hk p.team)) fun t same => ?_).trans ?_
  · rw [Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true]
    refine (mean_pure ..).trans_le ((ind_mono fun ⟨c', b, s', a₂, a₃, a₄⟩ => a₄.imp_left fun a₄ => ⟨⟨π, pass⟩, ?_⟩).trans (ind_or_le ..))
    have same : t.toShot = v.toShot := same
    rw [same, hc] at a₂; rw [same, hs] at a₃
    cases a₂; cases a₃
    exact a₄
  · rw [(S v).sum, Fintype.sum_bool]
    refine add_le_add ((View.real_plain meets hk h hs hl fun b => ind (Risky p.team p.entries p.tossed n c (s, b))).trans (mul_le_mul_right ?_ _)) ?_
    · rw [unseen, hc, hs]; exact risk_some ..
    · rw [rarePot, if_neg (hs ▸ Option.some_ne_none _), if_pos ⟨c, hc, all⟩]; exact le_rfl
theorem mark_first (A e) {a} (ha : a < T.size A) : mean (T.toss A) (fun ω => markPot meets hk ball ⟨A, e, ω, False⟩ a (T.fresh k ball A)) ≤ .ofReal (F.k ^ F.h * (F.tail + F.rare)) := by
  obtain ⟨k1, -, -, -, t0, r0, -⟩ := meets.ranges
  have f : (T.fresh k ball A).flat A = 1 := prod_eq_one fun _ _ => rfl
  have u : (T.fresh k ball A).values = 1 := if_pos rfl
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_add t0 r0, mul_add]
  simp only [markPot, tailPot, rarePot, f, u, mul_one, mean_add, mean_mul, show (T.fresh k ball A).shown = none from rfl, if_true, mean_const]
  refine add_le_add_left (mul_le_mul_right ?_ _) _
  simp only [unseen, fresh, Option.elim_none, if_true]
  refine (mean_comm ..).trans_le (mean_le _ fun q hq => ?_)
  cases b : q.1 with
  | none => simp
  | some c =>
    refine le_trans (le_of_eq ?_) (meets.tail A e a c.2 ha (picks_fit k ball hq b))
    simp [risk, Risky, ind_pos]
include meets hk
variable (ball)
theorem real_tail (u : Prog T.Call (fun x => T.Full x.Reply) Unit) :
    faulty (T.realUnit κ k ball (marks meets hk)) (fun _ r => ¬ r.2.2) u none ≤ .ofReal (F.k ^ F.h * (F.tail + F.rare)) *
      mean (lawWith (T.realUnit κ k ball (marks meets hk)) u none) fun r => started r.2 := by
  let Φ : Option T.Page → ℝ≥0∞ := fun z => z.elim 0 fun V => if V.1.released then 0 else V.spread κ k (marks meets hk) (markPot meets hk ball V.1)
  have rule (u : Prog T.Call (fun x => T.Full x.Reply) Unit) {z} := Tree.faulty_le (V := T.tree k ball) Φ (· ≠ none) (real_steps (κ := κ) (mk := marks meets hk)) (fun _ r => ¬ r.2.2)
    (by rintro (_ | V) (_ | _ | _) i h <;> first | exact h | exact (h rfl).elim | (cases i <;> exact Option.some_ne_none _)) (by
      rintro (_ | V) x ok h
      · exact (h rfl).elim
      obtain _ | ⟨b, A, e⟩ | ⟨b, n, x⟩ := x
      · rw [after_key]; exact (if_pos not_false).le
      · rw [after_again]; exact (if_pos not_false).le
      by_cases o : V.Open n x
      swap; · rw [after_shut o]; exact (if_pos not_false).le
      rw [after_open o]
      by_cases r : x.isRelease
      · obtain ⟨n, rfl⟩ : ∃ m : Fin (T.size V.1.team), m.val = n := ⟨⟨n, o.1⟩, rfl⟩
        cases x <;> simp only [Act.isRelease, Bool.false_eq_true] at r
        refine le_trans ?_ (if_neg o.2.1).ge
        rw [spread_at V n]
        refine le_trans ?_ (mul_le_mul_right (le_self_add.trans' (mul_le_mul_right (mark_release meets hk ((ok V rfl).1 n) o.2) _)) _)
        rw [← View.after_mul, ← View.after_mul]
        refine View.after_mono fun s _ => ?_
        split_ifs
        · exact (realB_update ..).le
        · exact (if_pos (Or.inr rfl)).trans_le zero_le
      · have clean (s) : ¬ ((V.2 n).reply k V.1.team x s).2.2 := by cases x <;> first | exact not_false | exact (r rfl).elim
        by_cases d : V.1.released
        · exact (View.after_mono (G := fun _ _ => 0) fun s _ => ((if_pos (clean s)).trans (if_pos (Or.inl d))).le).trans (by simp [View.after])
        refine (View.after_mono fun s _ => ((if_pos (clean s)).trans (if_neg fun q => q.elim d r)).le).trans
          ((spread_fall (ok V rfl) o (markPot meets hk ball V.1) ?_).trans (if_neg d).ge)
        exact (after_add ..).trans_le (add_le_add (tail_fall _ ((ok V rfl).1 n) o.2 r) (rare_fall meets hk _ ((ok V rfl).1 n) o.2 r))) u (z := z)
  refine from_start (faulty (T.realUnit κ k ball (marks meets hk)) fun _ r => ¬ r.2.2) (fun _ => rfl) (fun _ _ _ => rfl) (fun f => ?_) (fun _ _ _ f => ?_) (fun b A e f => ?_) u
  · rw [faulty, realUnit, unit, mean_pure']; exact if_pos not_false
  · rw [faulty, realUnit, unit, mean_pure']; exact if_pos not_false
  rw [faulty]
  refine le_of_eq_of_le ((real_steps (κ := κ) (k := k) (ball := ball) (mk := marks meets hk)).2 none (.start b A e) _ nofun) ?_
  rw [after_start]
  refine (ENNReal.tsum_le_tsum (g := fun ω => T.toss A ω * ∑ n : Fin (T.size A), markPot meets hk ball ⟨A, e, ω, False⟩ n (T.fresh k ball A)) fun ω => ?_).trans ?_
  · refine le_trans (le_of_eq (congrArg _ (funext fun _ => if_pos not_false))) ?_
    exact (rule (f (T.bareFull (some ω))) ((T.tree k ball).keep none (.start b A e) ω nofun) (Option.some_ne_none _)).trans_eq ((if_neg not_false).trans (spread_first ..))
  simp only [mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact (sum_le_card_nsmul _ _ _ fun a _ => mark_first meets hk A e a.2).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
end Glaze.Game.Joined.Test
