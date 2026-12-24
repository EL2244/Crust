import Ml87.Glaze.Joined.Proof.Core.Block
import Ml87.Glaze.Joined.Proof.Core.Watch
-- A copy of `Glaze.Joined.Proof.Core.BlockFail` at the constants of ML-DSA-87.
/-! # A signer rarely fails to prove its score at the pick -/
noncomputable section
namespace Glaze.Game.Joined.Test
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest Core Units
open Finset hiding image
open scoped ENNReal
variable {T : Test} {good : T.Known → Key → Prop} {F : Figures} (meets : T.Meets good F) {κ : T.Known} {k : Key} (hk : good κ k) (ball : Dig → Out)
attribute [local irreducible] writes picked givenPick picks replan
variable (k) (mk : T.Marks) (K : ℝ≥0∞) (φ : T.Team → T.Twist → Chal → ℝ≥0∞)
/-- The chance of a failure at a pick, and over the pick that is still to come. -/
def failAt (p : T.Head) (n : ℕ) (o : Option Chal) : ℝ≥0∞ := K * o.elim 0 (φ p.team (T.twist p.team p.tossed n))
def failAhead (p : T.Head) (n : ℕ) (c : Option (Option Chal × Prop)) : ℝ≥0∞ :=
  c.elim (K * mean (T.picks k ball p.team) fun q => failAt K φ p n (q.1.map (·.2))) fun c => failAt K φ p n c.1
variable (κ) in
/-- The potential of one attempt. -/
def failPot (p : T.Head) (n : ℕ) (v : T.View) : ℝ≥0∞ := if T.watched p.team ∈ T.crew p.team then
  View.watch κ k p.team (mk p.team p.entries p.tossed n) (T.watched p.team) (T.FailedAtPick p n) (failAhead k ball K φ p n) v else 0
variable {k ball mk K φ} (hφ : ∀ A c, Fit c → ∀ tw w, T.failing κ k A (T.watched A) tw c w ≤ K * inside w * φ A tw c)
include hφ
theorem fail_cover {p : T.Head} {n} {v : T.View} {done} (h : v.Ok k ball p.team done) (hs : v.shown = none) (hi : T.watched p.team ∈ T.crew p.team) :
    v.real κ k p.team (mk p.team p.entries p.tossed n) (fun s => ind (T.FailedAtPick p n s)) ≤ View.pre κ k p.team (T.watched p.team) (failAhead k ball K φ p n) v := by
  refine View.cover_of h hs hi (fun tw => ∃ c b, v.closed = some (some c, b) ∧ v.scored (T.watched p.team) = some c ∧ tw = T.twist p.team p.tossed n) ?_ ?_
  · rintro s hs ⟨c, b, d, m, a2, a3, a4, a5⟩
    rw [← hs]
    refine ⟨m, a5, fun t ht => ⟨c, b, a2, a4, ?_⟩⟩
    rw [a3] at ht; cases ht; rfl
  · rintro tw c w hc ⟨c', b, a2, a3, rfl⟩
    rw [hc] at a3; cases a3
    refine (hφ _ c (h.fit c b a2) _ w).trans_eq ?_
    rw [a2, mul_comm K, mul_assoc]; rfl
theorem fail_last {V : T.Page} (ok : V.Ok k ball) : realB κ k mk (some V) (fun s => ind (∃ p z n, s = some (p, z) ∧ T.FailedAtPick p n (z n))) ≤
    V.spread κ k mk (failPot κ k ball mk K φ V.1) := by
  refine (realB_some V T.FailedAtPick fun n ⟨_, _, _, _, a, _⟩ => nomatch a).trans (mul_le_mul_right (sum_le_sum fun n _ => mul_le_mul_right ?_ _) _)
  rw [failPot]
  split_ifs with hi
  · rw [View.watch]
    split_ifs with hs
    exacts [fail_cover hφ (ok.1 n) hs hi, le_rfl]
  · refine (View.real_mono (g' := fun _ => 0) fun l b => (ind_neg ?_).le).trans (View.real_sums ..).zero.le
    rintro ⟨c, b, d, m, -, a, -⟩
    exact Option.some_ne_none _ (a.symm.trans (dif_neg hi))
include meets hk in
theorem fail_fall (hK : K = .ofReal F.k) {p : T.Head} {n} {v : T.View} (h : v.Ok k ball p.team p.released) {x} (hx : p.Allows n v.toShot x) :
    v.after k ball p.team x (fun _ => failPot κ k ball mk K φ p n) ≤ failPot κ k ball mk K φ p n v := by
  unfold failPot
  split_ifs with hi
  · refine View.watch_fall meets hk h hx (fun w hw hs => fail_cover hφ hw hs hi) (fun _ _ _ => Iff.rfl) fun shift b ρ hρ => ?_
    simp only [failAhead, Option.elim]
    rw [mean_picks k ball shift]
    simp only [← ENNReal.tsum_mul_left, ← mul_assoc]
    exact ENNReal.tsum_le_tsum fun w => ENNReal.tsum_le_tsum fun y => mul_le_mul_left (mul_le_mul_left (hK ▸ hρ w) _) _
  · simp [View.after]
omit hφ in
theorem fail_first (A e) (a : ℕ) {ε : ℝ≥0∞} (h : ∀ c, Fit c → mean (T.toss A) (fun ω => φ A (T.twist A ω a) c) ≤ ε) :
    mean (T.toss A) (fun ω => failPot κ k ball mk K φ ⟨A, e, ω, False⟩ a (T.fresh k ball A)) ≤ K * (K * ε) := by
  have first (ω) : failPot κ k ball mk K φ ⟨A, e, ω, False⟩ a (T.fresh k ball A) ≤
      K * mean (T.picks k ball A) fun q => K * (q.1.map (·.2)).elim 0 (φ A (T.twist A ω a)) := by
    rw [failPot]
    split_ifs
    · rw [View.watch, if_pos (show (T.fresh k ball A).shown = none from rfl), View.pre, show View.rest κ k A _ (T.fresh k ball A) = 1 from prod_eq_one fun _ _ => by split_ifs <;> rfl,
        show (T.fresh k ball A).values = 1 from if_pos rfl, one_mul, one_mul]
      exact le_rfl
    · exact zero_le
  refine (mean_mono (T.toss A) fun ω _ => first ω).trans ?_
  rw [mean_mul, mean_comm]
  refine mul_le_mul_right (mean_le _ fun q hq => ?_) _
  rw [mean_mul]
  refine mul_le_mul_right ?_ _
  cases c : q.1 with
  | none => exact mean_le _ fun _ _ => zero_le
  | some c' => exact h c'.2 (picks_fit k ball hq c)
include meets hk in
theorem fail_rule (hK : K = .ofReal F.k) (u : Prog T.Call (fun x => T.Full x.Reply) Unit) {V : T.Page} (ok : V.Ok k ball) :
    realB κ k mk (some V) (fun s => mean (lawWith (T.realUnit κ k ball mk) u s) fun r => ind (∃ p z n, r.2 = some (p, z) ∧ T.FailedAtPick p n (z n))) ≤
      V.spread κ k mk (failPot κ k ball mk K φ V.1) := by
  refine Tree.ends_le (V := T.tree k ball) (fun z => z.elim 0 fun V => V.spread κ k mk (failPot κ k ball mk K φ V.1)) (· ≠ none) real_steps
    (fun s => ind (∃ p z n, s = some (p, z) ∧ T.FailedAtPick p n (z n))) ?_ ?_ ?_ u (z := some V) (fun _ e => Option.some.inj e ▸ ok) (Option.some_ne_none _)
  · rintro (_ | V) (_ | _ | _) i h <;> first | exact h | exact (h rfl).elim | (cases i <;> exact Option.some_ne_none _)
  · rintro (_ | V) ok h
    exacts [(h rfl).elim, fail_last hφ (ok V rfl)]
  rintro (_ | V) x ok h
  · exact (h rfl).elim
  obtain _ | ⟨b, A, e⟩ | ⟨b, n, x⟩ := x
  · rw [after_key]
  · rw [after_again]
  by_cases o : V.Open n x
  swap; · rw [after_shut o]
  rw [after_open o]
  exact spread_fall (ok V rfl) o (failPot κ k ball mk K φ V.1) (fail_fall meets hk hφ hK ((ok V rfl).1 n) o.2)
omit hφ
include meets hk
variable (ball)
theorem real_pick (mk : T.Marks) {ε : ℝ} (fails : ∀ A, ∃ φ : T.Twist → Chal → ℝ≥0∞, ∀ c, Fit c →
      (∀ tw w, T.failing κ k A (T.watched A) tw c w ≤ .ofReal F.k * inside w * φ tw c) ∧
      ∀ a < T.size A, mean (T.toss A) (fun ω => φ (T.twist A ω a) c) ≤ .ofReal ε) (u : Prog T.Call (fun x => T.Full x.Reply) Unit) :
    mean (lawWith (T.realUnit κ k ball mk) u none) (fun r => ind (∃ p z n, r.2 = some (p, z) ∧ T.FailedAtPick p n (z n))) ≤ .ofReal (F.k ^ 2 * ε) *
      mean (lawWith (T.realUnit κ k ball mk) u none) fun r => started r.2 := by
  choose φ hφ using fails
  have k0 : 0 ≤ F.k := zero_le_one.trans meets.ranges.1
  refine from_start (fun u s => mean (lawWith (T.realUnit κ k ball mk) u s) fun r => ind (∃ p z n, r.2 = some (p, z) ∧ T.FailedAtPick p n (z n)))
    (fun _ => (mean_pure ..).trans (ind_neg (by simp))) (fun _ _ _ => mean_bind ..) (fun f => ?_) (fun _ _ _ f => ?_) (fun b A e f => ?_) u
  · simp only [lawWith, mean_bind]; rw [realUnit, unit, mean_pure']
  · simp only [lawWith, mean_bind]; rw [realUnit, unit, mean_pure']
  simp only [lawWith, mean_bind]
  refine le_of_eq_of_le ((real_steps (κ := κ) (k := k) (ball := ball) (mk := mk)).2 none (.start b A e) _ nofun) ?_
  rw [after_start]
  refine (ENNReal.tsum_le_tsum (g := fun ω => T.toss A ω * ∑ n : Fin (T.size A), failPot κ k ball mk (.ofReal F.k) φ ⟨A, e, ω, False⟩ n (T.fresh k ball A)) fun ω =>
    (fail_rule meets hk (fun A c h => (hφ A c h).1) rfl (f (T.bareFull (some ω))) ((T.tree k ball).keep none (.start b A e) ω nofun _ rfl)).trans_eq (spread_first ..)).trans ?_
  simp only [mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, pow_two, mul_assoc F.k, ENNReal.ofReal_mul k0, ENNReal.ofReal_mul k0]
  exact (sum_le_card_nsmul _ _ _ fun (a : Fin (T.size A)) _ => fail_first A e a fun c h => (hφ A c h).2 a a.2).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
end Glaze.Game.Joined.Test
