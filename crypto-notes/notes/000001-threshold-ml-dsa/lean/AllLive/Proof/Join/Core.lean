import AllLive.Proof.Plan.Stored
import Common.Hops.Main
/-! # The steps on the box, joined for a classical caller -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Real
open Finset hiding image
set_option exponentiation.threshold 600

theorem near_le {p p' e : ℝ} (h : Near p p' 0 e) (h0 : 0 ≤ p' + e) : p ≤ p' + e := by
  unfold Near at h; rw [add_zero] at h; exact (Real.sqrt_le_sqrt_iff h0).1 h
theorem one_le_es : 1 ≤ es := by
  unfold es MomentMatching.e1r εs; rw [le_div_iff₀ (by norm_num)]; norm_num
theorem es_le : es ≤ 1 + 1 / 2 ^ 100 := by
  unfold es MomentMatching.e1r εs; rw [div_le_iff₀ (by norm_num)]; norm_num
theorem runsOut_nonneg : 0 ≤ runsOut := by
  have := one_le_es
  refine pow_nonneg (sub_nonneg.2 ?_) _
  rw [div_le_one (by linarith)]; linarith
theorem runsOut_le : runsOut ≤ 0.9 / 2 ^ 350 := by
  have h1 := one_le_es; have h2 := es_le
  have h : 1 - 0.688 / (8 * es) ≤ 914001 / 1000000 := by
    have : (85999 / 1000000 : ℝ) ≤ 0.688 / (8 * es) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [show (1 : ℝ) / 2 ^ 100 ≤ 1 / 10 ^ 6 by norm_num]
    linarith
  have h0 : 0 ≤ 1 - 0.688 / (8 * es) := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  refine (pow_le_pow_left₀ h0 h _).trans ?_
  have : (914001 : ℕ) ^ 2700 * 2 ^ 350 * 10 ≤ 9 * 1000000 ^ 2700 := by decide +kernel
  have e : ((914001 : ℝ) ^ 2700 * 2 ^ 350 * 10) ≤ 9 * 1000000 ^ 2700 := by exact_mod_cast this
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  generalize (914001 : ℝ) ^ 2700 * 2 ^ 350 = a at e ⊢; generalize (1000000 : ℝ) ^ 2700 = b at e ⊢; linarith
/-- A chance below `c x / (1 - δ)^n` lies below `c (x + n δ)`. -/
theorem le_of_runs {y c x d δ : ℝ} {n : ℕ} (y1 : y ≤ 1) (c1 : 1 ≤ c) (d0 : 0 ≤ d) (δ0 : 0 ≤ δ) (δ1 : δ < 1)
    (h : y ≤ d + c / (1 - δ) ^ n * x) : y ≤ c * (d + n * δ + x) := by
  have p : 0 < (1 - δ) ^ n := pow_pos (by linarith) _
  have b : 1 - n * δ ≤ (1 - δ) ^ n := by simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -δ) (by linarith) n
  have h' : (y - d) * (1 - δ) ^ n ≤ c * x := by
    have : y - d ≤ c * x / (1 - δ) ^ n := by rw [div_mul_eq_mul_div] at h; linarith
    exact (le_div_iff₀ p).1 this
  have n0 : 0 ≤ n * δ := by positivity
  by_cases hy : y - d ≤ 0
  · have p1 : (1 - δ) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith
  · have : (y - d) * (1 - n * δ) ≤ c * x := le_trans (mul_le_mul_of_nonneg_left b (by linarith)) h'
    nlinarith

theorem sound_once {r : Row} (S : Finset r.Party) : Sound (startOnce S true) := by
  intro k hk lost
  simp only [startOnce, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at hk
  obtain ⟨a, -, x, -, rfl⟩ := hk
  simp only [decide_eq_true_eq, not_or, not_exists, not_forall, true_and, not_not] at lost
  refine ⟨lost.2, fun i => ?_⟩
  obtain ⟨y, hy, h⟩ := lost.1 i
  rw [Option.mem_def] at hy; simpa [hy] using h

/-- The steps from the box to the two lattice problems. -/
structure BoxSteps : Prop where
  (wholes : Wholes) (freshens : Freshens) (stages : Stages) (rejects : Rejects) (evens : Evens) (loops : Loops) (keys : Keys)
  (solves : Solves) (rate : FilterRate)

/-- The steps on the box for any caller, given a bound `e` on the last game before the two problems. -/
theorem box_gen (h : BoxSteps) {G : Setting} {S : Finset G.Party} {α : ℝ} (F : Figures G.r #G.Cᶜ α) (B : Inner.Caller G.r) {q n Qh : ℕ}
    (ok : G.r.Ok) (few : #G.C < G.r.T) (dis : Disjoint S G.C) (card : #S = G.r.h) (hα : 2 ≤ α) (qs : 1 ≤ G.qs)
    (v : ((Gains.counted q).under (max · 2) n).Bounds Inner.Call.isOra B) (hQ : q + n + 8 ≤ Qh) {e : ℝ}
    (he : (looped G.C G.qs S (startOnce S true)).chance B ≤ e) : (held G.C G.qs (startOnce S true) false false).chance B ≤
      ε₂ G Qh + exp (Λ G F / α) * (es ^ ((G.r.N + 2) * G.qa) * (ε₃ G + e)) ^ (1 - 1 / α) := by
  set σ := startOnce S true
  have snd : Sound σ := sound_once S
  have e1 := one_le_es
  set m := G.qs * G.r.K with hm
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.mul_le_mul qs ok.attempts
  have qa : G.qa = m := by simp [Setting.qa, hm]
  -- the end of the chain
  have a3 := h.loops h.rate _ _ S G.qs B ok few dis card σ snd
  have δ1 : runsOut < 1 := runsOut_le.trans_lt (by norm_num)
  have l0 := chance_nonneg (looped G.C G.qs S σ) B
  have a4 : (staged G.C G.qs S σ .even).chance B ≤ (es ^ 2) ^ m * (ε₃ G + e) := by
    rw [div_pow] at a3
    refine (le_of_runs (chance_le_one _ _) (one_le_pow₀ (one_le_pow₀ e1)) (by positivity) runsOut_nonneg δ1 a3).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 1 / 2 ^ 540 + (m : ℝ) * runsOut ≤ ε₃ G := by
      have := mul_le_mul_of_nonneg_left runsOut_le (show (0 : ℝ) ≤ m by positivity)
      have t : (1 : ℝ) / 2 ^ 540 ≤ 0.1 / 2 ^ 350 := by norm_num
      have : (0.1 : ℝ) / 2 ^ 350 ≤ m * (0.1 / 2 ^ 350) := le_mul_of_one_le_left (by positivity) m1
      unfold ε₃; rw [qa]; have : (m : ℝ) / 2 ^ 350 = m * (0.9 / 2 ^ 350) + m * (0.1 / 2 ^ 350) := by ring
      linarith
    linarith
  have a5 := h.evens _ _ S G.qs B ok few dis card σ snd
  have a6 : (staged G.C G.qs S σ .coins).chance B ≤ es ^ ((G.r.N + 2) * G.qa) * (ε₃ G + e) := by
    refine a5.trans ((mul_le_mul_of_nonneg_left a4 (by positivity)).trans_eq ?_)
    rw [qa, ← mul_assoc, ← pow_mul, ← pow_add, ← Real.rpow_natCast]; congr 2; rw [← hm]; push_cast; ring
  have a7 := h.rejects _ _ S G.qs B ok few dis card σ α F snd hα
  have a8 := h.stages _ _ S G.qs B ok few dis card σ
  have a9 := h.freshens _ _ S G.qs B ok few dis card σ snd _ v
  have a10 := h.wholes _ _ S G.qs B ok few dis card σ
  have μ0 : 0 ≤ inputMass := by unfold inputMass; positivity
  have a11 := near_le a9 (add_nonneg (chance_nonneg _ _) (by simp only [Gains.under, Gains.counted]; positivity))
  have a12 : ((Gains.counted q).under (max · 2) n).freshE 1 (8 * m + 8) m inputMass ≤ ε₂ G Qh := by
    have hQ' : (q : ℝ) + n + 8 ≤ Qh := by exact_mod_cast hQ
    simp only [Gains.under, Gains.counted, inputMass, ε₂, qa]
    have : (2 : ℝ) ^ 6096 = 2 * 2 ^ 6095 := by rw [← pow_succ']
    rw [this, show max 1 2 = 2 from rfl]; push_cast
    have t : (2 * q + (8 * m + 8 + 1 * n) : ℝ) ≤ 2 * (Qh + 8 * m) := by
      have : (0 : ℝ) ≤ n := by positivity
      linarith
    calc _ ≤ 2 * (Qh + 8 * m) * m * (es / (2 * 2 ^ 6095)) := by gcongr
      _ = _ := by field_simp
  have exp0 : 0 ≤ 1 - 1 / α := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have a13 := Real.rpow_le_rpow (chance_nonneg _ _) a6 exp0
  have lam : (2 * G.qs * F.release + #G.Cᶜ * (G.qs * G.r.K) * F.bit : ℝ) = Λ G F := by simp [Λ, Setting.qa]
  rw [lam] at a7
  have := mul_le_mul_of_nonneg_left a13 (exp_pos (Λ G F / α)).le
  linarith
theorem box_le (h : BoxSteps) {G : Setting} {S : Finset G.Party} {α : ℝ} (F : Figures G.r #G.Cᶜ α) (A : Adversary G) {q n Qh : ℕ}
    (ok : G.r.Ok) (few : #G.C < G.r.T) (dis : Disjoint S G.C) (card : #S = G.r.h) (hα : 2 ≤ α) (qs : 1 ≤ G.qs)
    (v : ((Gains.counted q).under (max · 2) n).Bounds Inner.Call.isOra ((outer G).run A)) (hQ : q + n + 8 ≤ Qh) :
    (held G.C G.qs (startOnce S true) false false).chance ((outer G).run A) ≤ εcore G S A Qh F := by
  have a1 := h.keys _ _ S G.qs ((outer G).run A) ok few dis card true
  have a2 := h.solves _ _ S G.qs ((outer G).run A) ok few dis card
  rw [εcore, add_assoc (ε₃ G)]
  exact box_gen h F _ ok few dis card hα qs v hQ (a1.trans ((add_le_add_left a2 _).trans_eq (add_comm ..)))
end AllLive.Proof
