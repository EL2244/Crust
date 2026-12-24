import Graupel.Adaptive.Main
/-! # The premises at the protocol's widths and caps, and controls -/
noncomputable section
namespace Graupel.Adaptive
open Classical Real Finset Common Common.Gauss
open scoped ENNReal
variable {N : ℕ}

/-! ## A run at the caps of the lock -/
/-- A place of the lock with 128 honest parties and the largest error, on the grid of the lock's problem. -/
def place (rounded : Bool) (c : Fin 128 → ℝ) : Value 128 :=
  ⟨NoiseDraw.place.deviation, c, univ, 2 ^ (-43.63 : ℝ) + if rounded then 2 * 128 / 2 ^ 54 else 0, 2 ^ 11 * 1.5 / 769,
    lockError (2 ^ 400), 2 ^ 11⟩
theorem place_is (r : Bool) (c : Fin 128 → ℝ) : (place r c).Is (2 ^ 400) .place :=
  ⟨nofun, rfl, univ_nonempty, (if_pos rfl).mpr ⟨rfl, rfl⟩⟩
/-- Ask n times for the sum x, corrupt party i after each sum, and return the last draws shown. -/
def again (x : Value N) (i : Fin N) : ℕ → List (Option ℤ) → Prog (Ask N) Ask.Reply (List (Option ℤ))
  | 0, l => .ret l
  | n + 1, _ => .ask (.close x) fun _ => .ask (.corrupt i) (again x i n)
theorem again_adds (x : Value N) (i : Fin N) (d : NoiseDraw) (w : Value N → ℝ) : ∀ (n : ℕ) (l) (W : ℝ),
    n * (if x.σ = d.deviation then w x else 0) ≤ W → Adds (weigh (· = x) d w) (again x i n l) W
  | 0, _, _, h => by simpa [again, Adds] using h
  | n + 1, _, W, h => fun _ l => again_adds x i d w n l _ (by simp only [weigh, true_and]; push_cast at h; linarith)
theorem place_apart {d : NoiseDraw} (h : d ≠ .place) : NoiseDraw.place.deviation ≠ d.deviation := fun e => by
  have a := deviation_sq .place
  rw [e, deviation_sq, show (NoiseDraw.place.weights.map (· ^ 2)).sum = 33656011499494161210055455082469 by decide +kernel] at a
  cases d
  · rw [show (NoiseDraw.wide.weights.map (· ^ 2)).sum = 27626392424397350572357726963685 by decide +kernel] at a
    norm_num [NoiseDraw.bits] at a
  · rw [show (NoiseDraw.narrow.weights.map (· ^ 2)).sum = 12286555141658130066279205636069 by decide +kernel] at a
    norm_num [NoiseDraw.bits] at a
  · exact h rfl
  · rw [show (NoiseDraw.two.weights.map (· ^ 2)).sum = 29850970674993178926351453194213 by decide +kernel] at a
    norm_num [NoiseDraw.bits] at a
  · have : (2 : ℝ) ^ 100 ≤ ((NoiseDraw.blind.weights.map (· ^ 2)).sum : ℕ) := by
      exact_mod_cast (by decide +kernel : 2 ^ 100 ≤ (NoiseDraw.blind.weights.map (· ^ 2)).sum)
    generalize (((NoiseDraw.blind.weights.map (· ^ 2)).sum : ℕ) : ℝ) = y at a this
    norm_num [NoiseDraw.bits] at a this
    linarith
/-- A program with 2^74 places of the lock, each with the largest error, meets all premises of `Whole`. -/
theorem caps_met (r : Bool) (c : Fin 128 → ℝ) (i : Fin 128) :
    (∀ x, x = place r c → ∃ d, x.Is (2 ^ 400) d) ∧ Caps r (· = place r c) (again (place r c) i (2 ^ 74) []) := by
  refine ⟨fun x h => ⟨_, h ▸ place_is r c⟩, fun d => ?_⟩
  by_cases h : d = .place
  · subst h
    have p : (0 : ℝ) < 2 ^ (-43.63 : ℝ) := by positivity
    have e : (place r c).excess r .place = 2 ^ (-43.63 : ℝ) := by
      rw [Value.excess, abs_of_nonneg (by simp only [place]; split_ifs <;> positivity)]
      simp only [place, NoiseDraw.bits, add_sub_cancel_right, max_eq_right p.le]
    refine ⟨again_adds _ _ _ _ _ _ _ ?_, again_adds _ _ _ _ _ _ _ ?_⟩ <;>
      rw [if_pos (show (place r c).σ = NoiseDraw.place.deviation from rfl)]
    · norm_num [sums, lockPlaces]
    · rw [e, squares, SmudgeStep.cap, ← mul_assoc]; norm_num [lockPlaces]
  · refine ⟨again_adds _ _ _ _ _ _ _ ?_, again_adds _ _ _ _ _ _ _ ?_⟩ <;>
      rw [if_neg (show (place r c).σ ≠ _ from place_apart h), mul_zero]
    · positivity
    · cases d <;> simp only [squares, SmudgeStep.cap] <;> positivity

/-! ## Controls -/
/-- One honest party at the width of the value v, with the error e and the modulus m. -/
def lone (e : ℝ) (m : ℕ) : Value 1 := ⟨NoiseDraw.two.deviation, 0, univ, e, 0, .pure 0, m⟩
theorem lone_is (e : ℝ) (m : ℕ) : (lone e m).Is 8 .two := ⟨nofun, rfl, univ_nonempty, (if_neg nofun).mpr ⟨rfl, rfl⟩⟩
theorem hidden_lone (e : ℝ) (m : ℕ) (g : ℤ → ℝ≥0∞) (f : ℤ → ℤ) :
    mean (hiddenBox (· = lone e m) (.close (lone e m)) []) (fun r => g (f r.1)) =
      mean (gauss NoiseDraw.two.deviation e) fun y => g (f y) := by
  have := left_zero (sigma_pos (lone_is e m).fits.1) 1
  simp only [lone, Nat.cast_one, sqrt_one, mul_one] at this
  simp [hiddenBox, lone, this]
theorem simulated_lone (e : ℝ) (m : ℕ) (g : ℤ → ℝ≥0∞) :
    mean (simulated (· = lone e m) (call (R := Ask.Reply) (.close (lone e m)))) g =
      mean (gauss NoiseDraw.two.deviation e) fun y => g (y % m) := by
  rw [← box_blind 1 _ (· = lone e m) _ fun x h => h ▸ ⟨le_rfl, sigma_pos (lone_is e m).fits.1, univ_nonempty⟩, result,
    lawWith_call, mean_map, wired, mean_map]
  exact hidden_lone e m g (· % m)

/-- Control: with sums that are not reduced, the hidden box and the simulator differ at m = 2^11. -/
theorem wire_needed : result (hiddenBox (· = lone 0 (2 ^ 11))) (call (R := Ask.Reply) (.close (lone 0 (2 ^ 11)))) ≠
    simulated (· = lone 0 (2 ^ 11)) (call (R := Ask.Reply) (.close (lone 0 (2 ^ 11)))) := fun h => by
  have a := simulated_lone 0 (2 ^ 11) fun y => ind (y = -1)
  rw [← h, result, lawWith_call, mean_map, hidden_lone 0 (2 ^ 11) (fun y => ind (y = -1)) (fun y => y), mean_ind_eq,
    (mean_ind_eq_zero _ _).2 fun y _ => by omega] at a
  exact (gauss_pos (sigma_pos (lone_is 0 0).fits.1).ne' _ _).ne' a

/-- Control: with an error of 1,000, above the caps, the bound of `Whole` fails at the order 2. -/
theorem caps_needed : let p := call (R := Ask.Reply) (.close (lone 1000 0)); let fin := fun y : ℤ => ind (y = 0)
    (.ofReal 1.02 * mean (simulated (· = lone 1000 0) p) fin) ^ (1 - 1 / 2 : ℝ) <
      mean (result (wired (realBox (· = lone 1000 0))) p) fin := by
  intro p fin
  set σ := NoiseDraw.two.deviation with hσ
  have s1 : √2 ≤ σ := (lone_is 0 0).fits.1
  have s0 := sigma_pos s1
  have s2 : σ ^ 2 ≤ 4.01 := by
    rw [hσ, deviation_sq, show (NoiseDraw.two.weights.map (· ^ 2)).sum = 29850970674993178926351453194213 by decide +kernel]
    norm_num [NoiseDraw.bits]
  have s4 : 4.0068 ≤ σ ^ 2 := (lone_is 0 0).four
  have a : mean (result (wired (realBox (· = lone 1000 0))) p) fin = gauss σ 0 0 := by
    rw [result, lawWith_call, mean_map, wired, mean_map, ← mean_ind_eq]
    simp [realBox, lone, each, fin, hσ]
  have b : mean (simulated (· = lone 1000 0) p) fin = gauss σ 1000 0 := by
    rw [simulated_lone, ← mean_ind_eq]; simp [fin, hσ]
  have q : √(2 * π) ≤ 2.51 := sqrt_le_iff.2 ⟨by norm_num, by nlinarith [pi_lt_d2]⟩
  have q' : 2.5 ≤ √(2 * π) := le_sqrt_of_sq_le (by nlinarith [pi_gt_d2])
  have d : delta σ ≤ 1 / 2 ^ 11 := delta_le_pow 11 0 1 s0 le_rfl (by norm_num) le_rfl (by push_cast; linarith)
  have l : 2 ≤ σ ∧ σ ≤ 2.01 := ⟨by nlinarith, by nlinarith⟩
  have t0 : theta σ 0 ≤ 10 := (theta_mem s0 le_rfl 0).2.trans (by
    have := delta_nonneg σ
    calc σ * √(2 * π) * (1 + delta σ) ≤ 2.01 * 2.51 * (1 + 1 / 2 ^ 11) := by gcongr; exact l.2
      _ ≤ 10 := by norm_num)
  have t1 : 1 ≤ theta σ 1000 := le_trans (by
    calc (1 : ℝ) ≤ 2 * 2.5 * (1 - 1 / 2 ^ 11) := by norm_num
      _ ≤ σ * √(2 * π) * (1 - delta σ) := by gcongr; exact l.1) (theta_mem s0 le_rfl 1000).1
  have r : rho σ (((0 : ℤ) : ℝ) - 1000) ≤ 1 / 1000 := by
    rw [rho, neg_div, exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    refine le_trans ?_ (add_one_le_exp _)
    have : 1000 ≤ (((0 : ℤ) : ℝ) - 1000) ^ 2 / (2 * σ ^ 2) := by rw [le_div_iff₀ (by positivity)]; push_cast; linarith
    norm_num at this ⊢; linarith
  have r0 := rho_pos σ (((0 : ℤ) : ℝ) - 1000)
  have t2 := theta_pos s0 0
  rw [a, b, gauss_apply s0.ne', gauss_apply s0.ne', ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_lt_ofReal_iff (div_pos (rho_pos ..) t2),
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← sqrt_eq_rpow]
  refine lt_of_lt_of_le ((sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 10)).2 ?_) ?_
  · have := (div_le_self r0.le t1).trans r
    linarith
  · rw [show rho σ (((0 : ℤ) : ℝ) - 0) = 1 by simp [rho]]
    exact one_div_le_one_div_of_le t2 t0

/-- Control: on the grid 1/769 a uniform centre does not hide the integer 1, so `Centre.Masks` needs the fine grid. -/
theorem grid_needed : (unif (Centre.Fine 1)).map (Centre.centre 1 · (0 + (1 : ℤ))) ≠ (unif _).map (Centre.centre 1 · 0) := fun h => by
  have a : (0 : ℝ) ∈ ((unif (Centre.Fine 1)).map (Centre.centre 1 · 0)).support :=
    (PMF.mem_support_map_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _, by simp [Centre.centre, wrap]⟩
  rw [← h] at a
  obtain ⟨Y, -, e⟩ := (PMF.mem_support_map_iff ..).1 a
  obtain ⟨k, e⟩ : ∃ k : ℤ, (2 ^ 11 * Y.val / ((1 : ℕ) * P) + (0 + (1 : ℤ)) : ℝ) = (2 ^ 11 : ℕ) * k := ⟨_, sub_eq_zero.1 e⟩
  have : (2 ^ 11 * Y.val + 769 : ℤ) = 2 ^ 11 * 769 * k := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [P] at e; push_cast at e ⊢; linarith
  omega

/-- Before any act a guess aims at an open digest, so by `Gate` it hits with chance one over the number of keys. -/
theorem gate_aims {Γ : Type} (γ : Γ) : Aims (N := 2) (fun _ : Unit => univ) [] ((), 0, γ) :=
  ⟨by simp, 1, by simp, by simp⟩
/-- Control: once the other signer has sent on the digest, the key is shown. -/
theorem gate_opens {Γ : Type} [AddCommGroup Γ] (t : Tape 2 Unit Γ) :
    gate [] (.send 1 ()) t () 0 1 = some (key univ t () 0) := by
  have : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  simp [gate, Act.Shows, key, this]

end Graupel.Adaptive
