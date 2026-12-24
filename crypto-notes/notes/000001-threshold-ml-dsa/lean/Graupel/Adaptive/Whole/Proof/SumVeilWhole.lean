import Graupel.Adaptive.Proof.Coins
/-! # The four steps joined, with a hidden integer part in the noise of the nonce -/
noncomputable section
namespace Graupel.Falls.Veil
open Classical Real Finset Function Common Common.Gauss Graupel.Adaptive
open scoped ENNReal
variable {N G : ℕ} [NeZero G] {α : Type} {d : NoiseDraw} {x : Value N} {ok : Value N → Prop} {price : Value N → ℝ}

/-- The hidden part is an integer Gaussian of width υ around some centre, less that centre. -/
def Whole (υ : ℝ) (x : Value N) : Prop := x.υ = υ ∧ ∃ c : ℝ, x.ν = (gauss υ c).map fun y : ℤ => (y : ℝ) - c
variable (G) in
/-- The request has the width of the kind d, with an integer hidden part in the nonce and the usual one elsewhere. -/
def Has (d : NoiseDraw) (x : Value N) : Prop := x.Is G d ∨
  x.σ = d.deviation ∧ x.H.Nonempty ∧ (d = .wide ∧ Whole 7884 x ∨ d = .narrow ∧ Whole 1314 x)
theorem Has.plain (h : Has G d x) : ∃ υ ν, Value.Is G d { x with υ := υ, ν := ν } := by
  rcases h with h | ⟨a, b, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
  exacts [⟨_, _, h⟩, ⟨0, .pure 0, nofun, a, b, (if_neg nofun).mpr ⟨rfl, rfl⟩⟩, ⟨0, .pure 0, nofun, a, b, (if_neg nofun).mpr ⟨rfl, rfl⟩⟩]

section
variable {υ : ℝ} (w : Whole υ x) (υ3 : 1000 ≤ υ) (room : υ ^ 2 + 100 ≤ x.σ ^ 2) (s0 : 0 ≤ x.σ)
include room
theorem wide_lt (s0 : 0 ≤ x.σ) : υ < x.σ := lt_of_pow_lt_pow_left₀ 2 s0 (by linarith)
theorem wide_left {m : ℕ} (hm : 1 ≤ m) : 3 ≤ left x.σ υ m := by
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact le_sqrt_of_sq_le (by nlinarith)
include υ3 s0
theorem wide_link {m : ℕ} (hm : 1 ≤ m) : 3 ≤ x.σ * left x.σ υ m / left x.σ υ (m + 1) := by
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine link_ge (by linarith) (wide_lt room s0) (by norm_num) hm ?_
  have a : 100 * m ≤ m * x.σ ^ 2 - υ ^ 2 + 0 := by nlinarith [mul_le_mul_of_nonneg_left room (by linarith : 0 ≤ (m : ℝ) - 1)]
  nlinarith [mul_le_mul_of_nonneg_left a (sq_nonneg x.σ), sq_nonneg υ]
include w
theorem Whole.smooth : x.Smooth (1 + 1 / 2 ^ 59) := by
  obtain ⟨e, c, e'⟩ := w
  have h1 := wide_lt room s0
  rw [Value.Smooth, e, e']
  refine ⟨by linarith, h1, le_trans (by norm_num) (wide_link υ3 room s0 le_rfl), fun m u hm => ?_⟩
  have pa := left_pos (by linarith) h1 hm
  have pc := left_pos (σ := x.σ) le_rfl (by linarith) hm
  have qa := left_sq (by linarith) h1 hm
  have qc := left_sq (σ := x.σ) le_rfl (by linarith) hm
  have e : (((gauss υ c).map fun y : ℤ => (y : ℝ) - c).bind fun V => gauss (left x.σ υ m) (u + V)) =
      conv (gauss (left x.σ υ m) (u - c)) (gauss υ c) := ext_mean fun g => by
    simp only [conv, mean_bind, mean_map, mean_bind', mean_pure', show ∀ y : ℤ, u + ((y : ℝ) - c) = u - c + y from fun y => by ring,
      ← gauss_map_add pa.ne']
    exact mean_comm ..
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have := conv_gauss (α := 3) pa (by linarith : (0 : ℝ) < υ) pc (by rw [qa, qc]; ring) (by norm_num) (by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, qa, qc]
    have a : 100 * m ≤ m * x.σ ^ 2 - υ ^ 2 + 0 := by nlinarith [mul_le_mul_of_nonneg_left room (by linarith : 0 ≤ (m : ℝ) - 1)]
    have b : 1000 ^ 2 ≤ υ ^ 2 := pow_le_pow_left₀ (by norm_num) υ3 2
    nlinarith [mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ m * x.σ ^ 2 - υ ^ 2)]) (u - c) c
  have k := ENNReal.ofReal_le_ofReal ((factor_le (delta_wide le_rfl) (by norm_num)).trans (show _ ≤ 1 + 1 / 2 ^ 59 by norm_num))
  simp only [sub_add_cancel] at this
  exact e ▸ ⟨this.1.mono k, this.2.mono k⟩
theorem Whole.hides (hN : N ≤ 128) :
    second 65536 (1 + 1 / 2 ^ 59) * ∏ m ∈ Ico 1 N, second 65536 ((drift x.σ x.υ N m * (1 + 1 / 2 ^ 59)) ^ 2) ≤
      exp (65535 * (7.6 / 2 ^ 89)) := by
  have sm := w.smooth υ3 room s0
  obtain ⟨h0, h1, hw, -⟩ := id sm
  have g {s : ℝ} (hs : 3 ≤ s) : 1 ≤ gap s ∧ gap s ≤ 1 + 2.1 * (1 / 2 ^ 255) :=
    ⟨one_le_gap (by linarith), factor_le (delta_wide hs) (by norm_num)⟩
  have late {m : ℕ} (hm : 1 ≤ m) : drift x.σ x.υ N m ≤ 1 + 1 / 2 ^ 64 := by
    rw [w.1]
    refine (prod_le_pow (r := 1 + 1 / 2 ^ 74) (k := 128) (fun j hj => ?_) (fun j hj => ?_) (by norm_num)
      (by rw [Nat.card_Ico]; omega)).trans (by norm_num)
    all_goals
      have j1 := hm.trans (mem_Ico.1 hj).1
      have a := g (wide_left room j1); have b := g (wide_left room (m := j + 1) (by omega))
      have c := g (wide_link υ3 room s0 j1)
    · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    · exact (mul_le_mul (mul_le_mul a.2 b.2 (by linarith) (by norm_num)) c.2 (by linarith) (by norm_num)).trans (by norm_num)
  have s := second_le (κ := 1 + 1 / 2 ^ 59) (by norm_num) le_rfl (by norm_num)
  have pos {m : ℕ} (hm : 1 ≤ m) := zero_le_one.trans (one_le_second (n := 65536) (sm.square (N := N) hm) (by norm_num))
  have rest := prod_le_pow (s := Ico 1 N) (k := 127) (fun m hm => pos (mem_Ico.1 hm).1)
    (fun m hm => second_le (ε := 2.07 / 2 ^ 59) (sm.square (N := N) (mem_Ico.1 hm).1) ((pow_le_pow_left₀ (mul_nonneg
      (zero_le_one.trans (one_le_drift h0 h1 hw N (mem_Ico.1 hm).1)) (by norm_num))
      (mul_le_mul_of_nonneg_right (late (mem_Ico.1 hm).1) (by norm_num)) 2).trans (by norm_num)) (by norm_num))
    (one_le_exp (by norm_num)) (by rw [Nat.card_Ico]; omega)
  refine (mul_le_mul s rest (prod_nonneg fun m hm => pos (mem_Ico.1 hm).1) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul, ← exp_add]
  exact exp_le_exp.2 (by norm_num)
end
theorem Has.both (h : Has G d x) (hG : 8 ≤ G) (hN : N ≤ 128) : x.Smooth (1 + 1 / 2 ^ 59) ∧
    second 65536 (1 + 1 / 2 ^ 59) * ∏ m ∈ Ico 1 N, second 65536 ((drift x.σ x.υ N m * (1 + 1 / 2 ^ 59)) ^ 2) ≤
      exp (65535 * (7.6 / 2 ^ 89)) := by
  obtain ⟨_, _, p⟩ := h.plain
  have l : least d ≤ x.σ ^ 2 := p.least
  have s : 0 ≤ x.σ := p.nonneg
  rcases h with h | ⟨-, -, ⟨rfl, w⟩ | ⟨rfl, w⟩⟩
  · exact ⟨h.smooth hG, h.hides hG hN⟩
  all_goals
    rw [least] at l
    exact ⟨w.smooth (by norm_num) (by linarith) s, w.hides (by norm_num) (by linarith) s hN⟩

/-- The caps of 2^60 attempts, with a little room on the squared errors. -/
def Caps (ok : Value N → Prop) (p : Prog (Ask N) Ask.Reply α) : Prop := ∀ d : NoiseDraw,
  Adds (weigh ok d fun _ => 1) p (2 ^ 60 * sums d) ∧ Adds (weigh ok d fun x => x.excess true d ^ 2) p (2 ^ 60 * (1.00001 * squares d))
theorem Caps.spends {p : Prog (Ask N) Ask.Reply α} (h : Caps ok p) {A B : NoiseDraw → ℝ} (A0 : ∀ d, 0 ≤ A d)
    (B0 : ∀ d, 0 ≤ B d) (hp : ∀ x, ok x → ∃ d, d ≠ .blind ∧ x.σ = d.deviation ∧ price x ≤ exp (A d + B d * x.excess true d ^ 2)) :
    Spends ok price p (.ofReal (exp (1.00001 * (allowed A B .wide + allowed A B .narrow + allowed A B .place + allowed A B .two)))) := by
  have one (d) : Adds _ p (1.00001 * allowed A B d) := (((h d).1.smul (A0 d)).add ((h d).2.smul (B0 d))).mono (fun _ => le_rfl) (by
    have : 0 ≤ A d * (2 ^ 60 * sums d) := by have := A0 d; positivity
    unfold allowed; linarith)
  have pos (d : NoiseDraw) (z : Ask N) :
      0 ≤ A d * weigh ok d (fun _ => 1) z + B d * weigh ok d (fun x => x.excess true d ^ 2) z := by
    have := A0 d; have := B0 d
    cases z <;> simp only [weigh] <;> [split_ifs; skip] <;> positivity
  rw [mul_add, mul_add, mul_add]
  refine ((((one .wide).add (one .narrow)).add (one .place)).add (one .two)).spends (fun x hx => ?_) fun z =>
    add_nonneg (add_nonneg (add_nonneg (pos ..) (pos ..)) (pos ..)) (pos ..)
  obtain ⟨d, nb, e, le⟩ := hp x hx
  have p1 := pos .wide (.close x); have p2 := pos .narrow (.close x)
  have p3 := pos .place (.close x); have p4 := pos .two (.close x)
  have own : A d * weigh ok d (fun _ => 1) (.close x) + B d * weigh ok d (fun x => x.excess true d ^ 2) (.close x) =
      A d + B d * x.excess true d ^ 2 := by simp only [weigh, if_pos (And.intro hx e), mul_one]
  refine le.trans (exp_le_exp.2 ?_)
  cases d <;> first | contradiction | linarith

theorem whole_core {p : Prog (Ask N) Ask.Reply α} {fin : α → ℝ≥0∞} (hN : N ≤ 128) (hG : 8 ≤ G)
    (hok : ∀ x, ok x → ∃ d, Has G d x) (hc : Caps ok p) (hf : ∀ b, fin b ≤ 1) :
    ∃ θ : ℝ, 1 - 1 / 4096 ≤ θ ∧ mean (result (wired (realBox ok)) p) fin ≤ (.ofReal (exp 0.02) * mean (simulated ok p) fin) ^ θ := by
  have hq : Caps ok (cut p) := fun d => ⟨(hc d).1.cut, (hc d).2.cut⟩
  have z (d : NoiseDraw) : (0 : ℝ) ≤ 0 := le_rfl
  have fits (x) (h : ok x) : x.Fits := (hok x h).elim fun _ h => h.plain.elim fun _ h => h.elim fun _ h => h.fits
  have r1 := boxDraws_holds N α ok 65536 _ _ fits (by norm_num)
    (hq.spends (A := fun d => 65535 * α₁ d) (fun d => by unfold α₁; split_ifs <;> positivity) z fun x h =>
      (hok x h).imp fun d h => h.plain.elim fun _ h => h.elim fun _ h => ⟨h.1, h.2.1, by simpa using h.draws hN⟩)
  have r2 := boxShift_holds N α ok 4682 _ _ fits (by norm_num)
    (hq.spends (A := fun d => 4681 * α₂ true d) (B := fun d => 4681 * β₂ true d)
      (fun d => by
        have := rounding_nonneg true d; have := split_pos true d; have := steep_pos d; have := least_pos d
        unfold α₂; positivity)
      (fun d => by have := split_pos true d; have := steep_pos d; have := least_pos d; unfold β₂; positivity)
      fun x h => (hok x h).imp fun d h => h.plain.elim fun _ h => h.elim fun _ h => ⟨h.1, h.2.1, exp_le_exp.2 (h.shift hN true)⟩)
  have r3 := boxHidden_holds N α ok (1 + 1 / 2 ^ 59) 65536 _ _ (fun x h => (hok x h).elim fun _ k => ⟨fits x h, (k.both hG hN).1⟩)
    (by norm_num) (hq.spends (A := fun _ => 65535 * (7.6 / 2 ^ 89)) (fun d => by positivity) z fun x h =>
      (hok x h).imp fun d k => k.plain.elim fun _ h => h.elim fun _ h => ⟨h.1, h.2.1, by simpa using (k.both hG hN).2⟩)
  have n1 : (1 : ℝ) < (65536 : ℕ) := by norm_num
  have m1 := mean_step n1 (c := 0.0001) (r1.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by
    simp only [allowed, α₁, sums, lockPlaces, reduceCtorEq, if_false, if_true]; norm_num)))) hf
  have m2 := mean_step (a := 4682) (c := 0.0192) (by norm_num) (r2.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by
    have := allowed_shift true
    simp only [if_true] at this
    linarith)))) hf
  have m3 := mean_step n1 (c := 0.0003) (r3.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by
    norm_num [allowed, sums, lockPlaces])))) hf
  rw [result_wired, ← boxBlind_holds N α ok p fun x h => (hok x h).elim fun _ k =>
    ⟨(k.both hG hN).1.1, (k.both hG hN).1.2.1, (fits x h).2⟩, result_wired]
  generalize mean (result (hiddenBox ok) _) fin = y at *
  have t2 := m2.trans (ENNReal.rpow_le_rpow ((mul_le_mul_right m3 _).trans
    (absorb (c' := 0.0192 * 1.0001) (by norm_num) (by norm_num) y)) (by norm_num))
  rw [← ENNReal.rpow_mul] at t2
  have t1 := m1.trans (ENNReal.rpow_le_rpow ((mul_le_mul_right t2 _).trans
    (absorb (c' := 0.000101) (by norm_num) (by norm_num) y)) (by norm_num))
  rw [← ENNReal.rpow_mul] at t1
  exact ⟨_, by norm_num, t1.trans (ENNReal.rpow_le_rpow
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by norm_num))) y) (by norm_num))⟩
end Graupel.Falls.Veil
