import MoulinHelped.Live.Tail
import MoulinHelped.Live.Attempt
import Moulin.Proof.Live.ChallengeTail
import Moulin.Proof.Games.Eng.Num
import Moulin.Proof.Games.Eng.Draw
import MoulinHelped.Proof.AlgSeats
/-! # The dithers that the ideal outputs leave

At the commit point of a batch, the game whose outputs come from their ideal distribution draws afresh the sum of the dithers of
f + 1 rounding parties. The other f rounding parties keep the dithers that they drew from the table sampler. A draw of the
table is symmetric and at most 1.001 times as likely at each point as a discrete Gaussian, so it has a variance proxy of 1.001
times the Gaussian's. The sum of up to f such dithers is then typical but with chance 2^-88: no coefficient of its first part
passes 140,000 P, none of its second part passes 12 deviations of the box's chain, and the squared length of the second part
is at most 1.5 times its mean under the box's chain. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Classical Common Finset Real Moulin Moulin.Live Moulin.Proof MoulinMajority.IdealSigner Common.Subgaussian
open scoped ENNReal

/-- **The dithers that stay.** For 1 to 63 corrupt parties and the narrow chains of class c32, the sum of the dithers of up to f
parties, each drawn from the table sampler, is typical but with chance 2^-88. -/
def RestTail : Prop := ∀ (r : Proof.Row) (f : ℕ), 1 ≤ f → f ≤ 63 → r.d1 = narrowChain f Proof.Class.c32.row.d1 →
  r.d2 = narrowChain f Proof.Class.c32.row.d2 → ∀ (n : ℕ) (O : Finset (Fin n)), #O ≤ f →
  mean (each n fun _ => Proof.dither r) (fun u => ind (¬ Typical (∑ i ∈ O, u i))) ≤ .ofReal (1 / 2 ^ 88)

/-- The same for the rounding row of a task that passes its tests, over the parties of the set-up. -/
def RestTailTask : Prop := ∀ (G : Setup) (t : Task G), G.Ok → t.Ok → ∀ O : Finset (Party G), #O ≤ t.f →
  mean (each G.n fun _ => Proof.dither t.roundingRow) (fun u => ind (¬ Typical (∑ i ∈ O, u i))) ≤ .ofReal (1 / 2 ^ 88)

/-! ## One draw of the table -/
theorem draw_neg {s : ℝ} {K n : ℕ} (hn : n ≠ 0) (z : ℤ) : Sampler.draw s K n (-z) = Sampler.draw s K n z := by
  have ev : 256 ^ n % 2 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [pow_succ, Nat.mul_mod]; simp
  have flip (x : ℕ) : Shared.Games.Engine.signed s K n (x + 1 - 2 * (x % 2)) = -Shared.Games.Engine.signed s K n x := by
    unfold Shared.Games.Engine.signed
    have h : (x + 1 - 2 * (x % 2)) / 2 = x / 2 := by omega
    rw [h]
    split_ifs <;> first | rfl | omega | simp
  rw [Shared.Games.Engine.draw_apply, Shared.Games.Engine.draw_apply]
  congr 3
  refine card_nbij' (fun x => x + 1 - 2 * (x % 2)) (fun x => x + 1 - 2 * (x % 2)) (fun x hx => ?_) (fun x hx => ?_)
    (fun x _ => by dsimp only; omega) (fun x _ => by dsimp only; omega)
  all_goals
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hx ⊢
    refine ⟨by omega, ?_⟩
    rw [flip, hx.2]
  simp
theorem mean_neg {p : PMF ℤ} (sym : ∀ z, p (-z) = p z) (g : ℤ → ℝ≥0∞) : mean p (fun z => g (-z)) = mean p g := by
  unfold mean
  rw [← (Equiv.neg ℤ).tsum_eq]
  simp [sym]
/-- A symmetric law that is at most D times a law with the proxy v has the proxy D v. -/
theorem proxy_of_near {p g : PMF ℤ} {D v : ℝ} (sym : ∀ z, p (-z) = p z) (dom : ∀ z, p z ≤ .ofReal D * g z) (hD : 1 ≤ D) (hv : 0 ≤ v)
    (hg : Proxy1 g (fun z => (z : ℝ)) v) : Proxy1 p (fun z => (z : ℝ)) (D * v) := fun l => by
  set y := exp (v * l ^ 2 / 2) with hy
  have y1 : 1 ≤ y := one_le_exp (by positivity)
  have two (z : ℤ) : (0 : ℝ) ≤ exp (l * z) + exp (-l * z) - 2 := by
    have a := add_one_le_exp (l * z); have b := add_one_le_exp (-l * z); linarith
  have split (q : PMF ℤ) : mean q (fun z => .ofReal (exp (l * z))) + mean q (fun z => .ofReal (exp (-l * z))) =
      mean q (fun z => .ofReal (exp (l * z) + exp (-l * z) - 2)) + 2 := by
    rw [← mean_add, ← mean_add_const]
    refine mean_congr _ fun z _ => ?_
    rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_add (two z) (by norm_num)]
    congr 1; ring
  have hg2 : mean g (fun z => .ofReal (exp (l * z) + exp (-l * z) - 2)) ≤ .ofReal (2 * y - 2) := by
    have h := add_le_add (hg l) (hg (-l))
    rw [split g, neg_sq, ← hy, ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
    rw [ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_ofNat, two_mul]
    exact ENNReal.le_sub_of_add_le_right (by norm_num) h
  have hp : mean p (fun z => .ofReal (exp (-l * z))) = mean p (fun z => .ofReal (exp (l * z))) := by
    rw [← mean_neg sym fun z => .ofReal (exp (l * z))]
    exact mean_congr _ fun z _ => by push_cast; ring_nf
  have bern : 1 + D * (y - 1) ≤ exp (D * v * l ^ 2 / 2) := by
    have := one_add_mul_self_le_rpow_one_add (s := y - 1) (by linarith) hD
    rw [show 1 + (y - 1) = y by ring, hy, ← exp_mul] at this
    refine this.trans_eq ?_
    congr 1; ring
  have key : 2 * mean p (fun z => .ofReal (exp (l * z))) ≤ 2 * .ofReal (exp (D * v * l ^ 2 / 2)) := by
    calc 2 * mean p (fun z => .ofReal (exp (l * z))) = mean p (fun z => .ofReal (exp (l * z) + exp (-l * z) - 2)) + 2 := by
          rw [← split p, hp, two_mul]
      _ ≤ .ofReal D * .ofReal (2 * y - 2) + 2 := by
          gcongr
          exact (mean_law_le dom _).trans (by gcongr)
      _ = .ofReal (2 * (1 + D * (y - 1))) := by
          rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_add (by nlinarith) (by norm_num)]
          congr 1; ring
      _ ≤ 2 * .ofReal (exp (D * v * l ^ 2 / 2)) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          gcongr
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 key
theorem proxy_draw : Proxy1 (Sampler.draw 13.2 155 16) (fun z => (z : ℝ)) (1.001 * 13.2 ^ 2) := by
  refine proxy_of_near (draw_neg (by norm_num)) (fun z => (Shared.Games.Engine.draw_near 13.2 155 16 (by norm_num) z).trans ?_) (by norm_num)
    (by norm_num) (proxy_gauss (by norm_num))
  gcongr
  refine Shared.Games.Engine.wide_le.trans ?_
  have : (2 : ℝ) ^ (-104.04 : ℝ) ≤ 2 ^ (-10 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [show (2 : ℝ) ^ (-10 : ℝ) = 1 / 1024 by rw [rpow_neg (by norm_num)]; norm_num] at this
  linarith

/-! ## Chains, vectors and sums -/
theorem proxy_mono {β : Type} {p : PMF β} {f : β → ℝ} {v w : ℝ} (h : Proxy1 p f v) (hvw : v ≤ w) : Proxy1 p f w := fun l =>
  (h l).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by have := sq_nonneg l; nlinarith)))
theorem proxy_fold {p : PMF ℤ} {v : ℝ} (hp : Proxy1 p (fun z => (z : ℝ)) v) : ∀ (ws : List ℕ) (acc : PMF ℤ) (V : ℝ),
    Proxy1 acc (fun z => (z : ℝ)) V →
    Proxy1 (ws.foldl (fun acc (k : ℕ) => do let u ← acc; let x ← p; pure (u + k * x)) acc) (fun z => (z : ℝ))
      (V + v * ((ws.map (· ^ 2)).sum : ℕ))
  | [], acc, V, h => by simpa using h
  | k :: ws, acc, V, h => by
    have one : Proxy1 (do let u ← acc; let x ← p; pure (u + k * x) : PMF ℤ) (fun z => (z : ℝ)) (V + v * k ^ 2) := fun l => by
      have hk : Proxy1 p (fun z => (k : ℝ) * z) (v * k ^ 2) := fun l => by
        have := hp (l * k)
        simp only [mul_assoc] at this ⊢
        refine this.trans_eq ?_
        congr 2; ring
      have := proxy_add h hk l
      simp only [mean_bind, mean_map] at this
      simpa only [mean_bind', mean_pure', Int.cast_add, Int.cast_mul, Int.cast_natCast] using this
    have := proxy_fold hp ws _ _ one
    rw [List.foldl_cons]
    refine proxy_mono this (le_of_eq ?_)
    simp only [List.map_cons, List.sum_cons]; push_cast; ring
theorem proxy_wide (d : ℕ × ℕ) : Proxy1 (Sampler.wide d) (fun z => (z : ℝ)) (1.001 * dev d ^ 2) := by
  have zero : Proxy1 (pure 0 : PMF ℤ) (fun z => (z : ℝ)) 0 := fun l => by simp
  refine proxy_mono (proxy_fold proxy_draw (Sampler.weights d.1 d.2) _ _ zero) (le_of_eq ?_)
  rw [dev_sq, chainSq]; norm_num; ring
variable {X ι : Type} [Fintype ι]
theorem proxy_each {m : ℕ} {p : PMF ℤ} {v : ℝ} (h : Proxy1 p (fun z => (z : ℝ)) v) :
    Proxy (each m fun _ => p) (fun x i => (x i : ℝ)) v := by
  rw [← pi_eq_each]; exact h.pi
theorem proxy_sum {D : PMF X} {φ : X → ι → ℝ} {v V : ℝ} (h : Proxy D φ v) {n : ℕ} (O : Finset (Fin n)) (hV : #O * v ≤ V) :
    Proxy (each n fun _ => D) (fun u i => ∑ j ∈ O, φ (u j) i) V := fun a => by
  have e (u : Fin n → X) : ENNReal.ofReal (exp (∑ i, a i * ∑ j ∈ O, φ (u j) i)) =
      ∏ j, (if j ∈ O then ENNReal.ofReal (exp (∑ i, a i * φ (u j) i)) else 1) := by
    rw [prod_ite_mem, univ_inter, ← ofReal_exp_sum, sum_comm]
    simp only [mul_sum]
  simp only [e]
  rw [← pi_eq_each, mean_pi_prod (fun _ => D) fun j x => if j ∈ O then ENNReal.ofReal (exp (∑ i, a i * φ x i)) else 1]
  calc ∏ j, mean D (fun x => if j ∈ O then ENNReal.ofReal (exp (∑ i, a i * φ x i)) else 1)
      ≤ ∏ j, (if j ∈ O then ENNReal.ofReal (exp (v * (∑ i, a i ^ 2) / 2)) else 1) := prod_le_prod' fun j _ => by
        split_ifs
        · exact h a
        · simp
    _ = ENNReal.ofReal (exp (#O * v * (∑ i, a i ^ 2) / 2)) := by
        rw [prod_ite_mem, univ_inter, ← ofReal_exp_sum, sum_const, nsmul_eq_mul]; congr 2; ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by
        have : 0 ≤ ∑ i, a i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
        nlinarith))
theorem proxy_coord {D : PMF X} {φ : X → ι → ℝ} {v : ℝ} (h : Proxy D φ v) (k : ι) : Proxy1 D (φ · k) v := fun l => by
  simpa [Pi.single_apply] using h (Pi.single k l)
theorem proxy_first (r : Proof.Row) : Proxy (Proof.dither r) (fun x i => (x.1 i : ℝ)) (1.001 * dev r.d1 ^ 2) := fun a => by
  have := proxy_each (m := 5 * 256) (proxy_wide r.d1) a
  simpa only [Proof.dither, mean_bind', mean_pure', mean_const] using this
theorem proxy_second (r : Proof.Row) : Proxy (Proof.dither r) (fun x i => (x.2 i : ℝ)) (1.001 * dev r.d2 ^ 2) := fun a => by
  have := proxy_each (m := 6 * 256) (proxy_wide r.d2) a
  simpa only [Proof.dither, mean_bind', mean_pure', mean_const] using this

/-! ## The figure -/
theorem exp_neg_le_half {t : ℝ} {m : ℕ} (h : m * 0.6931471808 ≤ t) : exp (-t) ≤ 1 / 2 ^ m := by
  have := Real.log_two_lt_d9
  rw [one_div, ← exp_log (show (0 : ℝ) < 2 ^ m by positivity), ← exp_neg, log_pow, exp_le_exp]
  have : (0 : ℝ) ≤ m := by positivity
  nlinarith
theorem narrow_sum {f : ℕ} (h1 : 1 ≤ f) (h2 : f ≤ 63) {d : ℕ × ℕ} (hd : d ∈ [Proof.Class.c32.row.d1, Proof.Class.c32.row.d2]) {k : ℕ} (hk : k ≤ f) :
    k * (1.001 * dev (narrowChain f d) ^ 2) ≤ 1.0051 * dev d ^ 2 := by
  have h : (1000 : ℝ) * ((f + 1) * chainSq (narrowChain f d)) ≤ 1004 * chainSq d := by
    exact_mod_cast (narrowChains f (mem_Icc.2 ⟨h1, h2⟩) d hd).2
  have hk' : (k : ℝ) ≤ f + 1 := by exact_mod_cast hk.trans (Nat.le_succ f)
  have a : (0 : ℝ) ≤ chainSq (narrowChain f d) := by positivity
  have b : (0 : ℝ) ≤ chainSq d := by positivity
  rw [dev_sq, dev_sq]
  nlinarith [mul_le_mul_of_nonneg_right hk' a]
theorem first_room : 1.0051 * dev Proof.Class.c32.row.d1 ^ 2 ≤ (140000 * Moulin.P) ^ 2 / 148 := by
  have h : 17424 * 10051 * 148 * chainSq Proof.Class.c32.row.d1 ≤ 10 ^ 6 * (140000 * Moulin.P) ^ 2 := by
    unfold chainSq; decide +kernel
  have h' : (17424 * 10051 * 148 * chainSq Proof.Class.c32.row.d1 : ℝ) ≤ 10 ^ 6 * (140000 * Moulin.P) ^ 2 := by exact_mod_cast h
  rw [dev_sq, le_div_iff₀ (by norm_num)]
  generalize (chainSq Proof.Class.c32.row.d1 : ℝ) = c at h' ⊢
  generalize (140000 * Moulin.P : ℝ) ^ 2 = y at h' ⊢
  have : 1.0051 * ((132 / 10) ^ 2 * c) * 148 = 17424 * 10051 * 148 * c / 10 ^ 6 := by ring
  rw [this, div_le_iff₀ (by norm_num)]
  linarith
theorem second_pos : 0 < dev Proof.Class.c32.row.d2 := by
  have h : 0 < chainSq Proof.Class.c32.row.d2 := by unfold chainSq; decide +kernel
  have h' : (0 : ℝ) < dev Proof.Class.c32.row.d2 ^ 2 := by rw [dev_sq]; positivity
  have : 0 ≤ dev Proof.Class.c32.row.d2 := by unfold dev Sampler.spread; positivity
  exact this.lt_of_ne fun e => by rw [← e] at h'; simp at h'

theorem restTail : RestTail := fun r f h1 h2 e1 e2 n O hO => by
  set σ := dev Proof.Class.c32.row.d2
  have hσ : 0 < σ := second_pos
  have hP : (0 : ℝ) < Moulin.P := by norm_num
  have p1 := proxy_sum (V := (140000 * Moulin.P) ^ 2 / 148) (proxy_first r) O
    (by rw [e1]; exact (narrow_sum h1 h2 (by simp) hO).trans first_room)
  have p2 := proxy_sum (V := 1.0051 * σ ^ 2) (proxy_second r) O (by rw [e2]; exact narrow_sum h1 h2 (by simp) hO)
  have t1 (k) : mean (each n fun _ => Proof.dither r) (fun u => ind (140000 * Moulin.P ≤ |∑ j ∈ O, ((u j).1 k : ℝ)|)) ≤ .ofReal (2 / 2 ^ 106) := by
    refine (proxy_tail (proxy_coord p1 k) (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show -(140000 * Moulin.P : ℝ) ^ 2 / (2 * ((140000 * Moulin.P) ^ 2 / 148)) = -74 by field_simp; norm_num]
    have := exp_neg_le_half (t := 74) (m := 106) (by norm_num)
    linarith
  have t2 (k) : mean (each n fun _ => Proof.dither r) (fun u => ind (12 * σ ≤ |∑ j ∈ O, ((u j).2 k : ℝ)|)) ≤ .ofReal (2 / 2 ^ 102) := by
    refine (proxy_tail (proxy_coord p2 k) (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show -(12 * σ) ^ 2 / (2 * (1.0051 * σ ^ 2)) = -(144 / 2.0102) by field_simp; norm_num]
    have := exp_neg_le_half (t := 144 / 2.0102) (m := 102) (by norm_num)
    linarith
  have t3 : mean (each n fun _ => Proof.dither r) (fun u => ind (¬ ∑ k, (∑ j ∈ O, ((u j).2 k : ℝ)) ^ 2 ≤ 3 / 2 * 1536 * σ ^ 2)) ≤
      .ofReal (1 / 2 ^ 89) := by
    have := p2.len (y := 0.49) (T := 3 / 2 * 1536 * σ ^ 2) (by positivity) (by norm_num) (by
      rw [Fintype.card_fin]; push_cast; nlinarith [sq_nonneg σ])
    refine (le_of_eq (mean_congr _ fun u _ => by unfold ind; split_ifs <;> simp_all)).trans (this.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [Fintype.card_fin]
    exact exp_neg_le_half (by norm_num)
  calc mean (each n fun _ => Proof.dither r) (fun u => ind (¬ Typical (∑ i ∈ O, u i)))
      ≤ mean (each n fun _ => Proof.dither r) (fun u => ind (((∃ k ∈ univ, 140000 * Moulin.P ≤ |∑ j ∈ O, ((u j).1 k : ℝ)|) ∨
          ∃ k ∈ univ, 12 * σ ≤ |∑ j ∈ O, ((u j).2 k : ℝ)|) ∨ ¬ ∑ k, (∑ j ∈ O, ((u j).2 k : ℝ)) ^ 2 ≤ 3 / 2 * 1536 * σ ^ 2)) := by
        refine mean_ind_mono _ fun u _ h => ?_
        by_contra c
        simp only [not_or, not_exists, not_and, not_le, not_not, mem_univ, true_imp_iff] at c
        refine h ⟨fun k => ?_, fun k => ?_, ?_⟩
        · simpa [Prod.fst_sum, Finset.sum_apply] using (c.1.1 k).le
        · simpa [Prod.snd_sum, Finset.sum_apply] using (c.1.2 k).le
        · simpa [Prod.snd_sum, Finset.sum_apply] using c.2
    _ ≤ (∑ _k : Fin (5 * 256), ENNReal.ofReal (2 / 2 ^ 106) + ∑ _k : Fin (6 * 256), ENNReal.ofReal (2 / 2 ^ 102)) + .ofReal (1 / 2 ^ 89) := by
        refine (mean_ind_or_le ..).trans (add_le_add ((mean_ind_or_le ..).trans (add_le_add ?_ ?_)) t3)
        · exact (mean_ind_exists_le ..).trans (sum_le_sum fun k _ => t1 k)
        · exact (mean_ind_exists_le ..).trans (sum_le_sum fun k _ => t2 k)
    _ ≤ _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (6 * 256), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem restTailTask : RestTailTask := fun G t hG ht O hO => by
  obtain ⟨j, hj⟩ := ht.2.1
  have cls : G.params t.committee = .c32 := ((hG.2 t.committee).2.2.resolve_left (Finset.ne_empty_of_mem (ht.1 hj))).2.2
  have b := roster_bounds hG ⟨j, ht.1 hj⟩
  have few : #(G.members t.committee) ≤ 128 := by
    have := card_le_card_of_injOn (t := Icc 1 128) G.point (fun i _ => mem_coe.2 (mem_Icc.2 (hG.1 i))) (point_injOn hG t.committee)
    simpa using this
  refine restTail _ t.f b.1 (by unfold Task.f; omega) ?_ ?_ G.n O hO <;>
    simp only [Task.roundingRow, Setup.roundingRow, cls, Task.f]
end MoulinHelped.Live
