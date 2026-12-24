import RimeCapped.Levers.Proof.Rejection.Claims
import RimeCapped.Proof.Basics
/-! # Arming: a planted value gives uniform values, a uniform rank and a coin of bias 1/M -/
noncomputable section
namespace RimeCapped.Levers.Reject
open Classical Finset Function Common Levers.Row RimeCapped.Reject
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {g : Seed → Out} {cs : Fin ρ.G → Challenge} {s : Fin ρ.G → ℕ} {n : Fin ρ.G}

theorem ranked_some {u : Fin ρ.k} : Sim.ranked cs s n = some u ↔ pick cs s u = some n := by
  refine ⟨fun h => by simpa using List.find?_some h, fun h => ?_⟩
  rcases e : Sim.ranked cs s n with _ | u'
  · exact absurd (by simpa using h) (List.find?_eq_none.1 e u (List.mem_finRange u))
  · have h' : pick cs s u' = some n := by simpa using List.find?_some e
    exact congrArg some (Fin.ext ((among_some h').2.2.symm.trans (among_some h).2.2))
theorem ranked_none (h : ¬ rankOf cs s n < ρ.k) : Sim.ranked cs s n = none :=
  Option.eq_none_iff_forall_ne_some.2 fun u e => h ((among_some (ranked_some.1 e)).2.2.trans_lt u.2)
/-- Among the first g fit candidates, k have a rank below k, one for each rank. -/
theorem sum_ranked (hk : (ρ.k : ℕ) ≤ ρ.g) (hg : #(firsts cs) = ρ.g) (a : Fin ρ.k → ℝ≥0∞) (b : ℝ≥0∞) :
    ∑ n ∈ firsts cs, (Sim.ranked cs s n).elim b a = ∑ u, a u + (ρ.g - ρ.k : ℕ) * b := by
  have best (f : Fin ρ.k → ℝ≥0∞) : ∑ n ∈ firsts cs with rankOf cs s n < ρ.k, (Sim.ranked cs s n).elim b f = ∑ u, f u := by
    rw [← numbers_rank.sum_among hg]
    refine sum_congr rfl fun u _ => ?_
    obtain ⟨n, e⟩ := (numbers_rank (s := s)).exists_among hg (u.2.trans_le hk)
    rw [e, Option.elim_some, ranked_some.2 e, Option.elim_some]
  have count : #{n ∈ firsts cs | rankOf cs s n < ρ.k} = ρ.k := by
    have := (numbers_rank (s := s)).sum_among hg ρ.k fun _ => 1
    have e (u : Fin ρ.k) : (among cs (rankOf cs s) u).elim (0 : ℝ≥0∞) (fun _ => 1) = 1 := by
      obtain ⟨n, e⟩ := (numbers_rank (s := s)).exists_among hg (u.2.trans_le hk); rw [e]; rfl
    simpa [e] using this.symm
  rw [← sum_filter_add_sum_filter_not _ (rankOf cs s · < ρ.k), best,
    sum_congr (g := fun _ => b) (rfl : {n ∈ firsts cs | ¬ rankOf cs s n < ρ.k} = _) fun n hn => by rw [ranked_none (mem_filter.1 hn).2, Option.elim_none],
    sum_const, nsmul_eq_mul, ← hg, ← card_filter_add_card_filter_not (s := firsts cs) (rankOf cs s · < ρ.k), count, Nat.add_sub_cancel_left]
theorem nth_cases (ch : Out → Challenge) (os : Fin ρ.G → Out) (i : Fin ρ.g) :
    (#(firsts (ch ∘ os)) = ρ.g ∧ ∃ n, nth ch os i = some n) ∨ (#(firsts (ch ∘ os)) ≠ ρ.g ∧ nth ch os i = none) :=
  (_root_.em _).imp (fun c => ⟨c, numbers_earlier.exists_among c i.2⟩) fun c => ⟨c, among_none c⟩

/-- **The planted list, the rank and the coin are uniform values, a uniform rank and a coin of bias 1/M.** -/
theorem planting_exact (F : Fit ρ κ) (h : ∃ o, ρ.Fits (chal g o)) (s : Option ((Fin ρ.G → Challenge) → Fin ρ.G → ℕ)) (φ : Deal ρ × Bool → ℝ≥0∞) :
    mean (arming ρ ((fitLaw ρ (chal g)).map some)) (fun arm => mean (planting g s arm) φ) =
      mean (unif (Deal ρ)) fun d => mean (coin (1 / ρ.M)) fun b => φ (d, b) := by
  rcases s with _ | s
  · simp only [planting, mean_bind, mean_map, Option.elim_none, mean_const]
  obtain ⟨hk, -, hM, -⟩ := F.pick
  have M := F.orders.1
  have k0 : (0 : ℝ) < ρ.k := Nat.cast_pos.2 ρ.k.pos
  have g0 : (0 : ℝ) < ρ.g := Nat.cast_pos.2 ρ.g.pos
  have hk' : (ρ.k : ℝ) ≤ ρ.g := Nat.cast_le.2 hk
  have p0 : 0 ≤ ρ.g / ρ.k / ρ.M := by positivity
  have p1 : ρ.g / ρ.k / ρ.M ≤ 1 := (div_le_one (by linarith)).2 hM
  have M0 : 0 ≤ 1 / ρ.M := by positivity
  have M1 : 1 / ρ.M ≤ 1 := (div_le_one (by linarith)).2 M.le
  let m (os : Fin ρ.G → Out) (b : Bool) := mean (unif (Fin ρ.k)) fun u => φ ((os, u), b)
  let R (os : Fin ρ.G → Out) := mean (coin (1 / ρ.M)) (m os)
  let Φ (os : Fin ρ.G → Out) (n : Fin ρ.G) := (Sim.ranked (chal g ∘ os) (s (chal g ∘ os)) n).elim (m os false) fun u => φ ((os, u), true)
  let full (os : Fin ρ.G → Out) := #(firsts (chal g ∘ os)) = ρ.g
  have one (arm : Option Out) : mean (planting g (some s) arm) φ = mean (unif (Fin ρ.g)) fun i => mean (unif (Fin ρ.G → Out)) fun os =>
      ((nth (chal g) os i).elim 0 fun n => arm.elim (m os false) fun o => Φ (update os n o) n) + if full os then 0 else R os := by
    simp only [planting, mean_bind, mean_map, Option.elim_some]
    rw [mean_comm, mean_congr _ fun i _ => mean_unif_prod _]
    refine congrArg _ (funext fun i => congrArg _ (funext fun os => ?_))
    obtain ⟨c, n, e⟩ | ⟨c, e⟩ := nth_cases (chal g) os i <;> simp only [planted, e, Option.elim_some, Option.elim_none]
    · rw [if_pos c, add_zero]
      rcases arm with _ | o
      · simp only [Option.elim_none, mean_const]; rfl
      · simp only [Option.elim_some, mean_const, Φ]
        rcases Sim.ranked _ _ n with _ | u
        · rfl
        · exact mean_const _ (φ ((update os n o, u), true))
    · rw [if_neg c, zero_add]; exact mean_comm ..
  have armed : mean (fitLaw ρ (chal g)) (fun o => mean (planting g (some s) (some o)) φ) = mean (unif (Fin ρ.G → Out)) fun os =>
      if full os then .ofReal (ρ.k / ρ.g) * m os true + .ofReal ((ρ.g - ρ.k) / ρ.g) * m os false else R os := by
    simp only [one, Option.elim_some, mean_add, mean_const]
    have swap (i : Fin ρ.g) : (mean (fitLaw ρ (chal g)) fun o => mean (unif (Fin ρ.G → Out)) fun os => (nth (chal g) os i).elim 0 fun n => Φ (update os n o) n) =
        mean (unif (Fin ρ.G → Out)) fun os => (nth (chal g) os i).elim 0 (Φ os) := by
      refine (mean_comm ..).trans ((mean_congr _ fun os _ => ?_).trans (redraw (chal g) h i Φ))
      rcases nth (chal g) os i with _ | n
      exacts [mean_const .., rfl]
    rw [mean_comm, mean_congr _ fun i _ => swap i, mean_comm, ← mean_add]
    · refine congrArg _ (funext fun os => ?_)
      split_ifs with c
      · rw [add_zero, mean_unif, Fintype.card_fin]
        refine (congrArg (· / _) ((numbers_earlier.sum_among c ρ.g _).trans ((sum_congr (filter_true_of_mem fun n hn => c ▸ numbers_earlier.2 n hn)
          fun _ _ => rfl).trans (sum_ranked hk c ..)))).trans ?_
        have e : ∑ u, φ ((os, u), true) = (ρ.k : ℕ) * m os true := by
          rw [show m os true = _ from mean_unif _, Fintype.card_fin, ENNReal.mul_div_cancel (Nat.cast_ne_zero.2 ρ.k.ne_zero) (ENNReal.natCast_ne_top _)]
        rw [← Nat.cast_sub (R := ℝ) (show (ρ.k : ℕ) ≤ ρ.g from hk), ENNReal.ofReal_div_of_pos g0, ENNReal.ofReal_div_of_pos g0, ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.add_div, e]
        simp only [div_eq_mul_inv, mul_right_comm]
      · simp only [nth, among_none c, Option.elim_none, mean_const, zero_add]
  have unarmed : mean (planting g (some s) none) φ = mean (unif (Fin ρ.G → Out)) fun os => if full os then m os false else R os := by
    rw [one, mean_comm]
    refine congrArg _ (funext fun os => (mean_congr _ fun i _ => ?_).trans (mean_const ..))
    obtain ⟨c, n, e⟩ | ⟨c, e⟩ := nth_cases (chal g) os i <;> simp [e, full, c]
  rw [arming, mean_bind, mean_coin p0 p1, mean_unif_prod]
  simp only [if_true, Bool.false_eq_true, if_false, mean_map, mean_pure, armed, unarmed, ← mean_mul, ← mean_add]
  refine congrArg _ (funext fun os => Eq.trans ?_ (mean_comm ..))
  split_ifs
  · show _ = R os
    simp only [R]
    rw [mean_coin M0 M1, mul_add, ← mul_assoc, ← mul_assoc, add_assoc, ← add_mul, ← ENNReal.ofReal_mul p0, ← ENNReal.ofReal_mul p0,
      ← ENNReal.ofReal_add (mul_nonneg p0 (div_nonneg (by linarith) g0.le)) (by linarith)]
    congr 3 <;> field_simp
    ring
  · rw [← add_mul, ← ENNReal.ofReal_add p0 (by linarith), add_sub_cancel, ENNReal.ofReal_one, one_mul]
end RimeCapped.Levers.Reject
