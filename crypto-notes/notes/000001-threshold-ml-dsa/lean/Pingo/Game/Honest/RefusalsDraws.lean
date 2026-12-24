import Pingo.Statement.Refusals
import Pingo.Game.Drawn.Exact
import Pingo.Game.Honest.Exact

/-! # Pingo, an honest run: lemma B on the draws of an attempt -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function MeasureTheory
open Common JointTest JointTest.Proof Game
open Pingo.Coin (Row rows)
open scoped ENNReal
variable {r : Row} {tw : Twists} {A : Mat} {x : Part}

theorem reads_any (O) : Reads (nonceOf r A x O) := fun y => (measurable_nonce _ _ y).comp (Scores.Proof.measurable_latentOf O)
/-- The draws of an attempt, from the direction and the radius in reals. -/
theorem mean_draws (w) (c : Nonce → Challenge) (F : (Fin 257 → ℤ) → ℤ → Nonce → ℤ → ℤ → ℝ≥0∞) :
    mean (exact r tw).fix (fun a => mean ((exact r tw).commit A x w a.1 a.2) fun y => mean ((exact r tw).score x (c y.1) y.2) fun n =>
      mean ((exact r tw).radius n.2) fun ϱ => F (fun t => a.1 (.dir t)) (a.1 .u) y.1 n.1 ϱ) =
    mean Scores.shift fun u => ∫⁻ z, mean (dirOf z) (fun a => mean (nonceOf r A x (tw.turn w) z) fun y =>
      mean (scoreOf r x (c y) (tw.turn w) z) fun n => F a u y n ⌊2 ^ 112 * z.2⌋) ∂joined Game.fresh u (tw.shift w) := by
  have N := reads_any (r := r) (A := A) (x := x) (tw.turn w)
  have S y := reads_score (r := r) (x := x) (c y) (tw.turn w)
  refine (congrArg (mean · _) (fix_eq r tw)).trans ((mean_bind ..).trans (mean_congr _ fun u _ => (mean_map ..).trans ?_))
  have m₀ (a y n) : Measurable fun z : Glaze.Vec 257 × ℝ => F a u y n ⌊2 ^ 112 * z.2⌋ :=
    (Measurable.of_discrete (f := F a u y n)).comp (Int.measurable_floor.comp (by fun_prop))
  have m₁ (a y) := measurable_mean (S y) (φ := fun z n => F a u y n ⌊2 ^ 112 * z.2⌋) fun n => m₀ a y n
  have m₂ (a) := measurable_mean N (φ := fun z y => mean (scoreOf r x (c y) (tw.turn w) z) fun n => F a u y n ⌊2 ^ 112 * z.2⌋)
    fun y => m₁ a y
  rw [← mean_look_lintegral _ reads_dir m₂, look_joined, mean_map]
  refine mean_congr _ fun s hs => ?_
  haveI := look_prob _ reads_dir s hs
  rw [← mean_look_lintegral _ N fun y => m₁ s.1 y]
  refine (mean_map (look (joined s.2 u (tw.shift w)) (nonceOf r A x (tw.turn w))) _ _).trans (mean_congr _ fun y hy => ?_)
  haveI := look_prob _ N y hy
  rw [← mean_look_lintegral _ (S y.1) fun n => m₀ s.1 y.1 n]
  refine (mean_map (look y.2 (scoreOf r x (c y.1) (tw.turn w))) _ _).trans (mean_congr _ fun n hn => ?_)
  haveI := look_prob _ (S y.1) n hn
  exact (mean_mix _ reads_radius _).trans (by simp only [radiusOf, mean_pure']; rfl)

theorem entriesFail : EntriesFail := by
  rintro ⟨r, places, tw, draws, X, deal, rules⟩ A x w c salt o W ⟨hr, e, fit⟩ ⟨hx, void, hc⟩
  obtain rfl : draws = exact r tw := e
  rw [← mean_ind_true, ← mean_ind_true]
  simp only [failing, meeting, attempt, mean_bind', mean_pure']
  refine (mean_draws w c fun a u y n ϱ => ind (W y n u ϱ ∧ ¬ (⟨x.kappa, a, u, ϱ, n, 0⟩ : Squares.Secrets).Passes r
    ⟨c y, tw.matrix w, tw.shift w, o⟩)).trans_le (le_trans ?_ (congrArg (2⁻¹ ^ 159 * ·)
      (mean_draws (r := r) (tw := tw) (A := A) (x := x) w c fun _ u y n ϱ => ind (W y n u ϱ))).ge)
  rw [← mean_mul]
  refine mean_mono _ fun u hu => ?_
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono_ae ((joined_ae fresh_unit u (tw.shift w)).mono fun z hz => ?_)
  rw [mean_const, mean_comm, ← mean_mul]
  refine mean_mono _ fun y _ => ?_
  rw [mean_comm, ← mean_mul]
  refine mean_mono _ fun n hn => ?_
  simp only [ind_and]
  rw [mean_mul, mul_comm]
  refine mul_le_mul_left ?_ _
  let e : Squares.Exact := ⟨x.kappa, z.1, u, z.2, n, 0⟩
  let P : Relation.Public := ⟨c y, tw.matrix w, tw.shift w, Coin.shown n (∑ l : Fin 13, 2 ^ l.val * (e.sums l % 2) : ℤ)⟩
  have hu' : 0 ≤ u ∧ u < 2 ^ 32 := by
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    have := v.2
    simp only [Scores.ranks] at this
    omega
  have d : e.Drawn r P (tw.turn w) (Scores.reach 257) (x.party r P.c) := by
    refine ⟨⟨rfl, rfl, rfl⟩, room_of hx (hc y), hz.1, ⟨le_trans ?_ hz.2.1.le, hz.2.2⟩,
      ((Scores.Proof.rounding _).2.1 _ hn).le, hu', (fit w).1, rfl⟩
    refine max_le_max le_rfl (le_of_eq ?_)
    show (if Scores.shell (Scores.rank u P.shift) = 0 then 0 else Scores.reach 257 (Scores.shell (Scores.rank u P.shift) - 1)) = _
    split_ifs with z
    · rw [z, Scores.Proof.edge_zero (by norm_num)]
    · rw [Scores.reach, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 z)]
  have := (Squares.completeExact r P e _ _ _ _ 0 (Scores.Proof.tuned_of hr) Relation.quantiles.1 ((fit w).2 void) d
    fun _ => .inl rfl).2
  rw [← mean_ind] at this
  refine le_trans (mean_ind_mono _ fun a _ h ⟨s, k, _⟩ => h ?_) this
  by_contra q
  exact absurd ((if_neg q).symm.trans k) nofun

/-- Each coefficient of a rounded direction is at most `2¹³` in size. -/
theorem leaf_le {a} (h : a ∈ (exact r tw).fix.support) (t) : |a.1 (.dir t)| ≤ 2 ^ 13 := by
  obtain ⟨u, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨a', h', h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 h'
  obtain ⟨v, unit, hv⟩ := mem_mix reads_dir' hb (Glaze.sphereLaw_ae_norm 257)
  obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
  have a1 : |v t| ≤ 1 := unit ▸ PiLp.norm_apply_le v t
  rw [abs_le] at a1
  have a2 : -2 ^ 80 ≤ ⌊2 ^ 80 * v t⌋ := Int.le_floor.2 (by push_cast; linarith [a1.1])
  have a3 : ⌊2 ^ 80 * v t⌋ ≤ 2 ^ 80 := Int.floor_le_iff.2 (by push_cast; linarith [a1.2])
  have := (w t).2
  show |(⌊2 ^ 80 * v t⌋ / 2 ^ 35 + (w t).val) / 2 ^ 32| ≤ _
  rw [abs_le]; omega
end Pingo.Honest
