import Graupel.Adaptive.Proof.Prices
/-! # The four steps joined -/
noncomputable section
namespace Graupel.Adaptive
open Classical Real Finset Function Common Common.Gauss
open scoped ENNReal
variable {N : ℕ} {α β Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {ok : Value N → Prop} {price : Value N → ℝ}

section
variable {w w' : Q → ℝ}
theorem Adds.add : ∀ {p : Prog Q R α} {W W' : ℝ}, Adds w p W → Adds w' p W' → Adds (fun z => w z + w' z) p (W + W')
  | .ret _, _, _, h, h' => add_nonneg h h'
  | .draw _ _, _, _, h, h' => fun b => (h b).add (h' b)
  | .ask _ _, _, _, h, h' => fun r => by convert (h r).add (h' r) using 1; ring
theorem Adds.smul {c : ℝ} (hc : 0 ≤ c) : ∀ {p : Prog Q R α} {W : ℝ}, Adds w p W → Adds (fun z => c * w z) p (c * W)
  | .ret _, _, h => mul_nonneg hc h
  | .draw _ _, _, h => fun b => (h b).smul hc
  | .ask _ _, _, h => fun r => by convert (h r).smul hc using 1; ring
theorem Adds.mono (hw : ∀ z, w' z ≤ w z) : ∀ {p : Prog Q R α} {W W' : ℝ}, Adds w p W → W ≤ W' → Adds w' p W'
  | .ret _, _, _, h, l => h.trans l
  | .draw _ _, _, _, h, l => fun b => (h b).mono hw l
  | .ask z _, _, _, h, l => fun r => (h r).mono hw (sub_le_sub l (hw z))
theorem Adds.bind {f : α → Prog Q R β} {B : ℝ} (hf : ∀ a, Adds w (f a) B) : ∀ {p : Prog Q R α} {A : ℝ}, Adds w p A →
    Adds w (p.bind f) (A + B)
  | .ret a, _, h => (hf a).mono (fun _ => le_rfl) (le_add_of_nonneg_left h)
  | .draw _ _, _, h => fun b => (h b).bind hf
  | .ask _ _, _, h => fun r => by convert (h r).bind hf using 1; ring
theorem Adds.serve {v : Q' → ℝ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ z s, Adds v (h z s) (w z)) :
    ∀ {p : Prog Q R α} {W : ℝ} (s : σ), Adds w p W → Adds v (p.serve h s) W
  | .ret _, _, _, a => a
  | .draw _ _, _, s, a => fun b => (a b).serve hh s
  | .ask z _, W, s, a => by
    have := (hh z s).bind fun r => (a r.1).serve hh r.2
    rwa [add_sub_cancel] at this
end
theorem Adds.spends {w : Ask N → ℝ} (hp : ∀ x, ok x → price x ≤ exp (w (.close x))) (h0 : ∀ z, 0 ≤ w z) :
    ∀ {p : Prog (Ask N) Ask.Reply α} {W : ℝ}, Adds w p W → Spends ok price p (.ofReal (exp W))
  | .ret _, _, h => ENNReal.one_le_ofReal.2 (one_le_exp h)
  | .draw _ _, _, h => fun b => (h b).spends hp h0
  | .ask (.corrupt i) _, _, h => fun r => ((h r).mono (fun _ => le_rfl) (sub_le_self _ (h0 _))).spends hp h0
  | .ask (.close x) _, W, h => ⟨_, by
      split_ifs with f
      · refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hp x f)) _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, add_sub_cancel]
      · rw [one_mul]
        exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (sub_le_self _ (h0 _))), fun r => (h r).spends hp h0⟩

/-- What the caps allow, for a price of at most exp (A d + B d · excess²) at the kind d. -/
def allowed (A B : NoiseDraw → ℝ) (d : NoiseDraw) : ℝ := A d * (2 ^ 60 * sums d) + B d * (2 ^ 60 * squares d)
theorem Caps.spends {r : Bool} {p : Prog (Ask N) Ask.Reply α} (h : Caps r ok p) {A B : NoiseDraw → ℝ} (A0 : ∀ d, 0 ≤ A d)
    (B0 : ∀ d, 0 ≤ B d) (hp : ∀ x, ok x → ∃ d, d ≠ .blind ∧ x.σ = d.deviation ∧ price x ≤ exp (A d + B d * x.excess r d ^ 2)) :
    Spends ok price p (.ofReal (exp (allowed A B .wide + allowed A B .narrow + allowed A B .place + allowed A B .two))) := by
  have one (d) := ((h d).1.smul (A0 d)).add ((h d).2.smul (B0 d))
  have pos (d : NoiseDraw) (z : Ask N) :
      0 ≤ A d * weigh ok d (fun _ => 1) z + B d * weigh ok d (fun x => x.excess r d ^ 2) z := by
    have := A0 d; have := B0 d
    cases z <;> simp only [weigh] <;> [split_ifs; skip] <;> positivity
  refine ((((one .wide).add (one .narrow)).add (one .place)).add (one .two)).spends (fun x hx => ?_) fun z =>
    add_nonneg (add_nonneg (add_nonneg (pos ..) (pos ..)) (pos ..)) (pos ..)
  obtain ⟨d, nb, e, le⟩ := hp x hx
  have p1 := pos .wide (.close x); have p2 := pos .narrow (.close x)
  have p3 := pos .place (.close x); have p4 := pos .two (.close x)
  have own : A d * weigh ok d (fun _ => 1) (.close x) + B d * weigh ok d (fun x => x.excess r d ^ 2) (.close x) =
      A d + B d * x.excess r d ^ 2 := by simp only [weigh, if_pos (And.intro hx e), mul_one]
  refine le.trans (exp_le_exp.2 ?_)
  cases d <;> first | contradiction | linarith

theorem two_rpow_le {k : ℕ} {x : ℝ} (h : k ≤ x) : ((2 : ℝ) ^ (-x)) ^ 2 ≤ (1 / 2 ^ k) ^ 2 := by
  refine pow_le_pow_left₀ (by positivity) ((rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h)).trans (le_of_eq ?_)) 2
  rw [rpow_neg (by norm_num), rpow_natCast, one_div]
theorem lock_cap : ((2 : ℝ) ^ (-43.63 : ℝ)) ^ 2 ≤ (1.29236 / 2 ^ 44) ^ 2 := by
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rw [show (-43.63 : ℝ) = 0.37 - (44 : ℕ) by norm_num, rpow_sub two_pos, rpow_natCast]
  gcongr
  refine le_of_pow_le_pow_left₀ (n := 100) (by norm_num) (by norm_num) ?_
  rw [← rpow_natCast, ← rpow_mul (by norm_num), show (0.37 : ℝ) * (100 : ℕ) = (37 : ℕ) by norm_num, rpow_natCast]
  norm_num

theorem allowed_shift (r : Bool) : let f := allowed (fun d => 4681 * α₂ r d) fun d => 4681 * β₂ r d
    f .wide + f .narrow + f .place + f .two ≤ (4682 - 1) * if r then 0.0191 else 0.01325 := by
  have a := two_rpow_le (k := 93) (x := 93.3) (by norm_num)
  have b := two_rpow_le (k := 55) (x := 55.14) (by norm_num)
  have c := two_rpow_le (k := 114) (x := 114.8) (by norm_num)
  have d := lock_cap
  simp only [allowed, squares, SmudgeStep.cap, sums, lockPlaces]
  generalize ((2 : ℝ) ^ (-93.3 : ℝ)) ^ 2 = A at *
  generalize ((2 : ℝ) ^ (-55.14 : ℝ)) ^ 2 = B at *
  generalize ((2 : ℝ) ^ (-114.8 : ℝ)) ^ 2 = C at *
  generalize ((2 : ℝ) ^ (-43.63 : ℝ)) ^ 2 = D at *
  simp only [α₂, β₂, split, rounding, steep, least, NoiseDraw.bits, reduceCtorEq, if_false, if_true]
  cases r <;> norm_num at * <;> linarith

theorem mean_step {a c : ℝ} (ha : 1 < a) {p p' : PMF α} (h : renyi a p p' ≤ .ofReal (exp ((a - 1) * c))) {φ : α → ℝ≥0∞}
    (hφ : ∀ b, φ b ≤ 1) : mean p φ ≤ (.ofReal (exp c) * mean p' φ) ^ (1 - a⁻¹) := by
  have i1 : 0 ≤ 1 - a⁻¹ := by linarith [inv_lt_one_of_one_lt₀ ha]
  refine (mean_le_renyi ha (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h) hφ).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ i1]
  refine mul_le_mul_left ((ENNReal.rpow_le_rpow h (by positivity)).trans (le_of_eq ?_)) _
  rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul, ← exp_mul]
  congr 2
  field_simp
theorem absorb {c c' e θ : ℝ} (θ0 : 0 ≤ θ) (h : c ≤ c' * θ) (y : ℝ≥0∞) :
    .ofReal (exp c) * (.ofReal (exp e) * y) ^ θ ≤ (.ofReal (exp (c' + e)) * y) ^ θ := by
  rw [exp_add, ENNReal.ofReal_mul (exp_pos _).le, mul_assoc, ENNReal.mul_rpow_of_nonneg (.ofReal (exp c')) _ θ0,
    ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.2 h)) _

theorem whole_core {G : ℕ} [NeZero G] {p : Prog (Ask N) Ask.Reply α} {fin : α → ℝ≥0∞} {r : Bool} (hN : N ≤ 128) (hG : 8 ≤ G)
    (hok : ∀ x, ok x → ∃ d, x.Is G d) (hc : Caps r ok p) (hf : ∀ b, fin b ≤ 1) :
    ∃ θ : ℝ, 1 - 1 / 4096 ≤ θ ∧ mean (result (wired (realBox ok)) p) fin ≤
      (.ofReal (exp (if r then 0.0195 else 0.01365)) * mean (simulated ok p) fin) ^ θ := by
  have hq : Caps r ok (cut p) := fun d => ⟨(hc d).1.cut, (hc d).2.cut⟩
  have z (d : NoiseDraw) : (0 : ℝ) ≤ 0 := le_rfl
  have r1 := boxDraws_holds N α ok 65536 _ _ (fun x h => (hok x h).elim fun _ h => h.fits) (by norm_num)
    (hq.spends (A := fun d => 65535 * α₁ d) (fun d => by unfold α₁; split_ifs <;> positivity) z fun x h =>
      (hok x h).imp fun d h => ⟨h.1, h.2.1, by simpa using h.draws hN⟩)
  have r2 := boxShift_holds N α ok 4682 _ _ (fun x h => (hok x h).elim fun _ h => h.fits) (by norm_num)
    (hq.spends (A := fun d => 4681 * α₂ r d) (B := fun d => 4681 * β₂ r d)
      (fun d => by
        have := rounding_nonneg r d; have := split_pos r d; have := steep_pos d; have := least_pos d
        unfold α₂; positivity)
      (fun d => by have := split_pos r d; have := steep_pos d; have := least_pos d; unfold β₂; positivity)
      fun x h => (hok x h).imp fun d h => ⟨h.1, h.2.1, exp_le_exp.2 (h.shift hN r)⟩)
  have r3 := boxHidden_holds N α ok (1 + 1 / 2 ^ 59) 65536 _ _ (fun x h => (hok x h).elim fun _ h => ⟨h.fits, h.smooth hG⟩)
    (by norm_num) (hq.spends (A := fun _ => 65535 * (7.6 / 2 ^ 89)) (fun d => by positivity) z fun x h =>
      (hok x h).imp fun d h => ⟨h.1, h.2.1, by simpa using h.hides hG hN⟩)
  have n1 : (1 : ℝ) < (65536 : ℕ) := by norm_num
  have m1 := mean_step n1 (c := 0.0001) (r1.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by
    simp only [allowed, α₁, sums, lockPlaces, reduceCtorEq, if_false, if_true]; norm_num)))) hf
  have m2 := mean_step (by norm_num) (r2.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (allowed_shift r)))) hf
  have m3 := mean_step n1 (c := 0.00029) (r3.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by
    norm_num [allowed, sums, lockPlaces])))) hf
  rw [result_wired, ← boxBlind_holds N α ok p fun x h => (hok x h).elim fun _ h =>
    ⟨(h.smooth hG).1, (h.smooth hG).2.1, h.2.2.1⟩, result_wired]
  generalize mean (result (hiddenBox ok) _) fin = y at *
  obtain ⟨c, hc, F, hF, cF⟩ : ∃ c : ℝ, (if r then 0.0191 else 0.01325) = c ∧ ∃ F : ℝ, (if r then 0.0195 else 0.01365) = F ∧
      0 ≤ c ∧ 0.000101 + (c * 1.0001 + 0.00029) ≤ F := ⟨_, rfl, _, rfl, by cases r <;> norm_num⟩
  rw [hc] at m2
  rw [hF]
  have t2 := m2.trans (ENNReal.rpow_le_rpow ((mul_le_mul_right m3 _).trans
    (absorb (c' := c * 1.0001) (by norm_num) (by norm_num; linarith) y)) (by norm_num))
  rw [← ENNReal.rpow_mul] at t2
  have t1 := m1.trans (ENNReal.rpow_le_rpow ((mul_le_mul_right t2 _).trans
    (absorb (c' := 0.000101) (by norm_num) (by norm_num) y)) (by norm_num))
  rw [← ENNReal.rpow_mul] at t1
  exact ⟨_, by norm_num, t1.trans (ENNReal.rpow_le_rpow
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.2 cF.2)) y) (by norm_num))⟩

theorem any_order {x y : ℝ≥0∞} {c F θ a : ℝ} (x1 : x ≤ 1) (hθ : 1 - 1 / 4096 ≤ θ) (h : x ≤ (.ofReal (exp c) * y) ^ θ)
    (c0 : 0 ≤ c) (c1 : c < 1) (hF : 1 / (1 - c) ≤ F) (ha : 1 < a) (ha' : a ≤ 4096) : x ≤ (.ofReal F * y) ^ (1 - 1 / a) := by
  have i0 : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; exact ha.le
  have i1 : 1 / 4096 ≤ 1 / a := one_div_le_one_div_of_le (by linarith) ha'
  by_cases big : 1 ≤ ENNReal.ofReal F * y
  · exact x1.trans (by simpa using ENNReal.rpow_le_rpow big i0)
  exact h.trans ((ENNReal.rpow_le_rpow (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    ((exp_bound_div_one_sub_of_interval c0 c1).trans hF)) y) (by linarith)).trans
    (ENNReal.rpow_le_rpow_of_exponent_ge (not_le.1 big).le (by linarith)))

theorem whole_holds : Whole := fun _ _ _ _ _ _ _ _ r hN hG hok hc hf ha ha' =>
  (whole_core hN hG hok hc hf).elim fun _ h => any_order (mean_le_one _ hf) h.1 h.2 (by cases r <;> norm_num)
    (by cases r <;> norm_num) (by cases r <;> norm_num) ha ha'

end Graupel.Adaptive
