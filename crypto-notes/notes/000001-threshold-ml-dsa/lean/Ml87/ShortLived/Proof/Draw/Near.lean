import Ml87.ShortLived.Proof.Draw.Table
import Ml87.Common.Tools.GaussMass
import Ml87.Common.Tools.Mean
import Common.Laws
-- A copy of `ShortLived.Proof.Draw.Near` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The sampler's distributions are at most `1 + 2^-77` times exact discrete Gaussians

The bounds run one way: a distribution of the sampler is at most a factor times the Gaussian at every point. One base
draw pays `D = 1 + 2^-93` against the discrete Gaussian of deviation 12.8. A sum with one more weighted draw pays
`J = 1 + 1.001/2^92` against the wider Gaussian when the join is smooth (a width of 1.81 or more), and a pair of up to six
and five weights pays `1 + 2^-77` in all. -/
noncomputable section
namespace ShortLived.Draw
open Classical Finset Real Common Common.Gauss
open scoped ENNReal

/-- The draw in the form of the formula's thresholds. -/
def sizeOf (u : ℕ) : ℕ := #{k ∈ Icc 1 143 | u < c k}
def signedF (x : ℕ) : ℤ := if x % 2 = 1 then -(sizeOf (x / 2) : ℤ) else sizeOf (x / 2)
def draw : PMF ℤ := (fun v => signedF (num v)) <$> unif (Fin 16 → Fin 256)
theorem base_eq : base = draw := by
  have : signed = signedF := funext fun x => by unfold signed signedF sizeOf; rw [size_eq]
  unfold base draw; rw [this]

/-- The distribution p is at most F times the centred discrete Gaussian of width s at every point. -/
def Near (p : PMF ℤ) (s F : ℝ) : Prop := ∀ z, p z ≤ .ofReal F * gauss s 0 z
/-- The cost of one join. -/
def J : ℝ := 1 + 1.001 / 2 ^ 92

theorem delta_join : delta 1.81 ≤ 1 / 2 ^ 92 := by
  have h1 := pi_sq_gt
  have h2 := Real.log_two_lt_d9
  have h : delta 1.81 ≤ (2 : ℝ) ^ (-(92 : ℝ)) := by apply delta_le_rpow (by norm_num) <;> nlinarith
  refine h.trans (le_of_eq ?_)
  rw [Real.rpow_neg (by norm_num), one_div]; norm_num

theorem delta_two : delta 2 ≤ 1 / 2 ^ 112 := by
  refine delta_two_le.trans ?_
  calc (2 : ℝ) ^ (-(112.9 : ℝ)) ≤ 2 ^ (-(112 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ ≤ _ := by rw [Real.rpow_neg (by norm_num), one_div]; norm_num

theorem thetas {s1 s2 s' s'' : ℝ} (h1 : 2 ≤ s1) (h2 : 2 ≤ s2) (h' : 2 ≤ s') (h'' : 1.81 ≤ s'')
    (hm : s'' * s' = s1 * s2) (u : ℝ) : theta s'' u * theta s' 0 ≤ J * (theta s1 0 * theta s2 0) := by
  have a := (theta_mem (a := 1.81) (by norm_num) h'' u).2
  have b := (theta_mem (a := 2) (by norm_num) h' 0).2
  have c := (theta_mem (a := 2) (by norm_num) h1 0).1
  have d := (theta_mem (a := 2) (by norm_num) h2 0).1
  have e1 := delta_join; have e2 := delta_two
  have p1 := delta_nonneg 1.81; have p2 := delta_nonneg 2
  have hp : 0 < √(2 * π) := by positivity
  have hJ : (1 + 1 / 2 ^ 92) * (1 + 1 / 2 ^ 112) ≤ J * ((1 - 1 / 2 ^ 112) * (1 - 1 / 2 ^ 112)) := by
    unfold J; norm_num
  have hJ0 : 0 ≤ J := by unfold J; positivity
  have t0 := (theta_pos (s := s') (by linarith) 0).le
  calc _ ≤ (s'' * √(2 * π) * (1 + 1 / 2 ^ 92)) * (s' * √(2 * π) * (1 + 1 / 2 ^ 112)) := by
        refine mul_le_mul (a.trans (by gcongr)) (b.trans (by gcongr)) t0 (by positivity)
    _ = (s'' * s') * √(2 * π) ^ 2 * ((1 + 1 / 2 ^ 92) * (1 + 1 / 2 ^ 112)) := by ring
    _ ≤ (s1 * s2) * √(2 * π) ^ 2 * (J * ((1 - 1 / 2 ^ 112) * (1 - 1 / 2 ^ 112))) := by
        rw [hm]; gcongr
    _ = J * ((s1 * √(2 * π) * (1 - 1 / 2 ^ 112)) * (s2 * √(2 * π) * (1 - 1 / 2 ^ 112))) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (le_trans (by gcongr) c) (le_trans (by gcongr) d)
          (by positivity) (theta_pos (by linarith) 0).le) hJ0

theorem square_join {s1 s2 s' k z a : ℝ} (h1 : 0 < s1) (h2 : 0 < s2)
    (hs : s' ^ 2 = s1 ^ 2 + k ^ 2 * s2 ^ 2) :
    rho s1 (z - k * a - 0) * rho s2 (a - 0) = rho s' (z - 0) * rho (s1 * s2 / s') (a - k * s2 ^ 2 * z / s' ^ 2) := by
  unfold rho
  rw [← exp_add, ← exp_add]; congr 1
  rw [div_pow, mul_pow, hs]
  have : s1 ^ 2 + k ^ 2 * s2 ^ 2 ≠ 0 := by positivity
  field_simp; ring

theorem add_apply (p p' : PMF ℤ) (k z : ℤ) :
    (do let v ← p; let a ← p'; pure (v + k * a) : PMF ℤ) z = ∑' a, p (z - k * a) * p' a := by
  show (p.bind fun v => p'.bind fun a => PMF.pure (v + k * a)) z = _
  simp only [PMF.bind_apply, PMF.pure_apply, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (z - k * a)]
  · simp
  · intro v hv
    rw [if_neg (fun h => hv (by omega))]; simp

theorem join {p p' : PMF ℤ} {s1 s2 s' F1 F2 : ℝ} (k : ℕ) (hp : Near p s1 F1) (hp' : Near p' s2 F2)
    (f1 : 0 ≤ F1) (f2 : 0 ≤ F2) (h1 : 2 ≤ s1) (h2 : 2 ≤ s2) (h' : 2 ≤ s') (hs : s' ^ 2 = s1 ^ 2 + k ^ 2 * s2 ^ 2)
    (h'' : 1.81 ≤ s1 * s2 / s') :
    Near (do let v ← p; let a ← p'; pure (v + k * a)) s' (F1 * F2 * J) := by
  intro z
  set u : ℝ := k * s2 ^ 2 * z / s' ^ 2
  have t1 := theta_pos (s := s1) (by linarith) 0
  have t2 := theta_pos (s := s2) (by linarith) 0
  have t' := theta_pos (s := s') (by linarith) 0
  have hr := rho_pos s' (z - 0)
  have hJ0 : 0 ≤ J := by unfold J; positivity
  set K := F1 * F2 * rho s' (z - 0) / (theta s1 0 * theta s2 0)
  have hK : 0 ≤ K := by positivity
  rw [add_apply]
  calc _ ≤ ∑' a : ℤ, ENNReal.ofReal K * .ofReal (rho (s1 * s2 / s') (a - u)) := by
        refine ENNReal.tsum_le_tsum fun a => (mul_le_mul' (hp _) (hp' a)).trans (le_of_eq ?_)
        have r1 := rho_pos s1 (((z - k * a : ℤ) : ℝ) - 0)
        have r2 := rho_pos s2 ((a : ℝ) - 0)
        rw [gauss_apply (by linarith), gauss_apply (by linarith), ← ENNReal.ofReal_mul f1, ← ENNReal.ofReal_mul f2,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK]
        congr 1
        have := square_join (z := z) (a := a) (by linarith : 0 < s1) (by linarith : 0 < s2) hs
        push_cast
        calc _ = F1 * F2 * (rho s1 (z - k * a - 0) * rho s2 (a - 0)) / (theta s1 0 * theta s2 0) := by
              field_simp
          _ = _ := by rw [this]; simp only [K, u]; ring
    _ = .ofReal K * .ofReal (theta (s1 * s2 / s') u) := by
        rw [ENNReal.tsum_mul_left]; congr 1
        exact tsum_weights (by positivity) u
    _ ≤ _ := by
        rw [gauss_apply (by linarith), ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h := thetas h1 h2 h' h'' (by field_simp) u
        calc K * theta (s1 * s2 / s') u
            = F1 * F2 * (rho s' (z - 0) / theta s' 0) * (theta (s1 * s2 / s') u * theta s' 0) /
              (theta s1 0 * theta s2 0) := by simp only [K]; field_simp
          _ ≤ F1 * F2 * (rho s' (z - 0) / theta s' 0) * (J * (theta s1 0 * theta s2 0)) /
              (theta s1 0 * theta s2 0) := by gcongr
          _ = _ := by field_simp

/-- The squared norm of a list of weights. -/
def norm2 (ws : List ℕ) : ℕ := (ws.map (· ^ 2)).sum
theorem spread_eq (ws : List ℕ) : spread ws = 64 / 5 * √(norm2 ws) := by
  unfold spread norm2; congr 2
  induction ws with
  | nil => simp
  | cons w ws ih => simp_all
theorem spread_sq (ws : List ℕ) : spread ws ^ 2 = 4096 / 25 * norm2 ws := by
  rw [spread_eq, mul_pow, sq_sqrt (by positivity)]; norm_num
theorem spread_ge {ws : List ℕ} (h : 1 ≤ norm2 ws) : 2 ≤ spread ws := by
  rw [spread_eq]
  have : (1 : ℝ) ≤ √(norm2 ws) := Real.le_sqrt_of_sq_le (by rw [one_pow]; exact_mod_cast h)
  linarith
theorem value_snoc (ws : List ℕ) (w : ℕ) :
    value (ws ++ [w]) = (do let v ← value ws; let a ← draw; pure (v + w * a)) := by
  simp [value, base_eq]
theorem value_one : value [1] = draw := by
  show (PMF.pure 0).bind (fun v => base.bind fun a => PMF.pure (v + ((1 : ℕ) : ℤ) * a)) = draw
  simp [base_eq]

/-- Each later weight joins at a smoothing width of 1.81 or more. -/
def Smooth : ℕ → List ℕ → Prop
  | _, [] => True
  | acc, w :: ws => 819025 * (acc + w ^ 2) ≤ 40960000 * acc ∧ Smooth (acc + w ^ 2) ws
instance : ∀ acc ws, Decidable (Smooth acc ws)
  | _, [] => isTrue trivial
  | acc, w :: ws => @instDecidableAnd _ _ _ (instDecidableSmooth (acc + w ^ 2) ws)

theorem value_near {D : ℝ} (hD : 0 ≤ D) (hd : Near draw (64 / 5) D) : ∀ (ws pre : List ℕ) (F : ℝ), 0 ≤ F →
    1 ≤ norm2 pre → Near (value pre) (spread pre) F → Smooth (norm2 pre) ws →
    Near (value (pre ++ ws)) (spread (pre ++ ws)) (F * (D * J) ^ ws.length)
  | [], pre, F, _, _, h, _ => by simpa using h
  | w :: ws, pre, F, hF, h1, h, hs => by
    have hn : norm2 (pre ++ [w]) = norm2 pre + w ^ 2 := by simp [norm2]
    have hJ0 : 0 ≤ J := by unfold J; positivity
    have g1 := spread_ge h1
    have g2 := spread_ge (ws := pre ++ [w]) (by omega)
    have hj := join w h hd hF hD g1 (by norm_num) g2 (by rw [spread_sq, spread_sq, hn]; push_cast; ring) (by
      rw [le_div_iff₀ (by linarith)]
      apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
      rw [mul_pow, mul_pow, spread_sq, spread_sq, hn]
      have : (819025 * (norm2 pre + w ^ 2) : ℝ) ≤ 40960000 * norm2 pre := by exact_mod_cast hs.1
      push_cast; linarith)
    rw [← value_snoc] at hj
    have := value_near hD hd ws (pre ++ [w]) _ (by positivity) (by omega) hj (hn ▸ hs.2)
    rw [List.append_assoc] at this
    rw [List.length_cons, pow_succ', ← mul_assoc, ← mul_assoc]
    exact this

theorem value_cons {D : ℝ} (hD : 0 ≤ D) (hd : Near draw (64 / 5) D) (ws : List ℕ) (hs : Smooth 1 ws) :
    Near (value (1 :: ws)) (spread (1 :: ws)) (D * (D * J) ^ ws.length) :=
  value_near hD hd ws [1] D hD (by decide) (by rw [value_one, spread_eq]; simpa [norm2] using hd) hs

theorem each_near {p : PMF ℤ} {s F : ℝ} (hF : 0 ≤ F) (h : Near p s F) (n : ℕ) (v : Fin n → ℤ) :
    each n (fun _ => p) v ≤ .ofReal (F ^ n) * each n (fun _ => gauss s) v := by
  rw [each_apply, each_apply, ENNReal.ofReal_pow hF]
  calc _ ≤ ∏ i : Fin n, ENNReal.ofReal F * gauss s 0 (v i) := prod_le_prod' fun i _ => h _
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

theorem two_apply {α β : Type} (p : PMF α) (p' : PMF β) (a : α) (b : β) :
    (do pure (← p, ← p') : PMF (α × β)) (a, b) = p a * p' b := by
  show (PMF.bind p fun a' => PMF.bind p' fun b' => PMF.pure (a', b')) (a, b) = _
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.bind_apply, tsum_eq_single b]
    · rw [PMF.pure_apply, if_pos rfl, mul_one]
    · intro b' hb'
      rw [PMF.pure_apply, if_neg (fun h => hb' (Prod.mk.inj h).2.symm), mul_zero]
  · intro a' ha'
    rw [PMF.bind_apply, ENNReal.tsum_eq_zero.mpr, mul_zero]
    intro b'
    rw [PMF.pure_apply, if_neg (fun h => ha' (Prod.mk.inj h).1.symm), mul_zero]

theorem pair_near {ws ws' : List ℕ} {F F' G : ℝ} (hF : 0 ≤ F) (hF' : 0 ≤ F') (h : Near (value ws) (spread ws) F)
    (h' : Near (value ws') (spread ws') F') (hG : F ^ (7 * 256) * F' ^ (8 * 256) ≤ G) (x : Pair) :
    pair ws ws' x ≤ .ofReal G * gauss₂ (spread ws) (spread ws') x := by
  obtain ⟨a, b⟩ := x
  unfold pair gauss₂
  rw [two_apply, two_apply]
  refine (mul_le_mul' (each_near hF h _ a) (each_near hF' h' _ b)).trans ?_
  rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (by positivity)]
  gcongr

theorem c_anti {j k : ℕ} (h : j ≤ k) : c k ≤ c j := sum_le_sum_of_subset (Icc_subset_Icc_left h)
theorem c_succ {k : ℕ} (h : k ≤ 143) : c k = m k + c (k + 1) := by
  unfold c; rw [← Finset.insert_Icc_add_one_left_eq_Icc h, sum_insert (by simp)]
theorem size_le (u : ℕ) : sizeOf u ≤ 143 := (card_filter_le _ _).trans (by simp)
theorem size_low (u : ℕ) : c (sizeOf u + 1) ≤ u := by
  by_contra h
  rw [not_le] at h
  have hk : sizeOf u + 1 ≤ 143 := by
    by_contra h'
    have : c (sizeOf u + 1) = 0 := by unfold c; rw [Icc_eq_empty (by omega), sum_empty]
    omega
  have : Icc 1 (sizeOf u + 1) ⊆ {k ∈ Icc 1 143 | u < c k} := fun j hj => by
    rw [mem_Icc] at hj
    exact mem_filter.2 ⟨mem_Icc.2 ⟨hj.1, by omega⟩, h.trans_le (c_anti hj.2)⟩
  have := card_le_card this
  rw [Nat.card_Icc] at this; unfold sizeOf at *; omega
theorem size_high (u : ℕ) (h0 : sizeOf u ≠ 0) : u < c (sizeOf u) := by
  by_contra h
  rw [not_lt] at h
  have : {k ∈ Icc 1 143 | u < c k} ⊆ Icc 1 (sizeOf u - 1) := fun j hj => by
    obtain ⟨hj, hu⟩ := mem_filter.1 hj
    rw [mem_Icc] at hj ⊢
    refine ⟨hj.1, ?_⟩
    by_contra h'
    have := c_anti (show sizeOf u ≤ j by omega); omega
  have := card_le_card this
  rw [Nat.card_Icc] at this; unfold sizeOf at *; omega

theorem num_eq (v : Fin 16 → Fin 256) : num v = finFunctionFinEquiv v := (finFunctionFinEquiv_apply v).symm
theorem num_lt (v : Fin 16 → Fin 256) : num v < 2 ^ 128 := by
  rw [num_eq]; exact (finFunctionFinEquiv v).2.trans_eq (by norm_num)
theorem num_inj : Function.Injective num := fun v v' h =>
  finFunctionFinEquiv.injective (Fin.ext (by rw [← num_eq, ← num_eq, h]))

theorem draw_le (z : ℤ) (S : Finset ℕ) (h : ∀ x < 2 ^ 128, signedF x = z → x ∈ S) :
    draw z ≤ .ofReal (#S / 2 ^ 128) := by
  have e : draw z = mean (unif (Fin 16 → Fin 256)) fun v => ind (v ∈ {v | signedF (num v) = z}) := by
    have : draw = (unif (Fin 16 → Fin 256)).map fun v => signedF (num v) := rfl
    rw [this, PMF.map_apply]
    refine tsum_congr fun v => ?_
    simp only [ind, Set.mem_ofPred_eq, eq_comm (a := z)]
    split_ifs <;> simp
  have hc : ({v | signedF (num v) = z} : Set _).encard ≤ (#S : ℕ) := by
    rw [← Set.encard_coe_eq_coe_finsetCard, ← num_inj.injOn.encard_image]
    refine Set.encard_le_encard ?_
    rintro _ ⟨v, hv, rfl⟩
    exact h _ (num_lt v) hv
  rw [e]
  refine (mean_unif_set _ _ hc).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, ENNReal.ofReal_pow (by norm_num)]
  norm_num

theorem draw_zero : draw 0 ≤ .ofReal ((2 ^ 128 - 2 * c 1 : ℕ) / 2 ^ 128) := by
  have := draw_le 0 (Ico (2 * c 1) (2 ^ 128)) fun x hx h => by
    have h0 : sizeOf (x / 2) = 0 := by unfold signedF at h; split_ifs at h <;> omega
    have := size_low (x / 2)
    rw [h0, zero_add] at this
    exact mem_Ico.2 ⟨by omega, hx⟩
  rwa [Nat.card_Ico] at this

theorem draw_ne {z : ℤ} (hz : z ≠ 0) :
    draw z ≤ .ofReal ((if z.natAbs ≤ 143 then m z.natAbs else 0 : ℕ) / 2 ^ 128) := by
  have key : ∀ x, signedF x = z → sizeOf (x / 2) = z.natAbs ∧ x = 2 * (x / 2) + if z < 0 then 1 else 0 := by
    intro x h; unfold signedF at h
    split_ifs at h ⊢ <;> omega
  split_ifs with hk
  · refine (draw_le z ((Ico (c (z.natAbs + 1)) (c z.natAbs)).image fun u => 2 * u + if z < 0 then 1 else 0)
      fun x _ h => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · obtain ⟨h1, h2⟩ := key x h
      have a := size_low (x / 2); have b := size_high (x / 2) (by omega)
      rw [h1] at a b
      exact mem_image.2 ⟨x / 2, mem_Ico.2 ⟨a, b⟩, h2.symm⟩
    · gcongr
      refine card_image_le.trans ?_
      rw [Nat.card_Ico, c_succ hk]; omega
  · exact draw_le z ∅ fun x _ h => by have := (key x h).1; have := size_le (x / 2); omega

theorem r_pos (k : ℕ) : 0 < r k := exp_pos _
theorem rho_eq (z : ℤ) : rho (64 / 5) (z - 0) = r z.natAbs := by
  unfold rho r; congr 1
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]; ring

theorem r_tail (n : ℕ) : r (n + 144) ≤ 1 / 2 ^ 91 * (1 / 2) ^ n := by
  have h2 := Real.log_two_lt_d9
  have e : (1 / 2 ^ 91 * (1 / 2) ^ n : ℝ) = exp (-((91 + n : ℕ) * log 2)) := by
    rw [exp_neg, exp_nat_mul, exp_log (by norm_num), pow_add]; simp [mul_comm]
  rw [e]; unfold r
  apply exp_le_exp.2
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast; nlinarith

theorem theta_le : theta (64 / 5) 0 ≤ Z + 1 / 2 ^ 89 := by
  have hs := summable_rho (s := 64 / 5) (by norm_num) 0
  simp only [theta, rho_eq] at hs ⊢
  have h1 : Summable fun n : ℕ => r n := by
    simpa [Function.comp_def] using hs.comp_injective (Nat.cast_injective (R := ℤ))
  have h2 : Summable fun n : ℕ => r (n + 1) := (summable_nat_add_iff 1).2 h1
  have e : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n => by omega
  rw [tsum_of_nat_of_neg_add_one (by simpa using h1) (by simpa only [e] using h2)]
  simp only [e, Int.natAbs_natCast]
  rw [h1.tsum_eq_zero_add, ← h2.sum_add_tsum_nat_add 143]
  have t : ∑' n : ℕ, r (n + 143 + 1) ≤ 1 / 2 ^ 91 * 2 := by
    have g : (1 / 2 ^ 91 * 2 : ℝ) = ∑' n : ℕ, 1 / 2 ^ 91 * (1 / 2) ^ n := by rw [tsum_mul_left, tsum_geometric_two]
    simp only [add_assoc, Nat.reduceAdd]
    rw [g]
    have h3 : Summable fun n : ℕ => r (n + 144) := (summable_nat_add_iff (f := r) 144).2 h1
    exact h3.tsum_le_tsum r_tail (summable_geometric_two.mul_left _)
  have z : ∑ i ∈ range 143, r (i + 1) = ∑ k ∈ Icc 1 143, r k := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]; simp [add_comm]
  have r0 : r 0 = 1 := by simp [r]
  rw [z, r0]; unfold Z; linarith

theorem theta_range : 32 ≤ theta (64 / 5) 0 ∧ theta (64 / 5) 0 ≤ 33 := by
  have h := theta_mem (a := 2) (s := 64 / 5) (by norm_num) (by norm_num) 0
  have d := delta_two; have d0 := delta_nonneg 2
  have a : 2.506 ≤ √(2 * π) := Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_d6])
  have b : √(2 * π) ≤ 2.51 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_d6]⟩
  constructor
  · refine le_trans ?_ h.1
    calc (32 : ℝ) ≤ 64 / 5 * 2.506 * (1 - 1 / 2 ^ 112) := by norm_num
      _ ≤ _ := by gcongr
  · refine h.2.trans ?_
    calc _ ≤ (64 / 5 * 2.51 * (1 + 1 / 2 ^ 112) : ℝ) := by gcongr
      _ ≤ _ := by norm_num

/-- The cost of one draw. -/
def D : ℝ := 1 + 1 / 2 ^ 93

theorem draw_near : Near draw (64 / 5) D := by
  intro z
  obtain ⟨t1, t2⟩ := theta_range
  have t3 := theta_le
  set θ := theta (64 / 5) 0
  have hZ : 31 ≤ Z := by linarith [show (1 : ℝ) / 2 ^ 89 ≤ 1 by norm_num]
  have hinv : 1 / Z + 286 / 2 ^ 128 ≤ D * (1 / θ) := by
    rw [mul_one_div, le_div_iff₀ (by linarith), add_mul, one_div_mul_eq_div]
    have : θ / Z ≤ 1 + 1 / 2 ^ 89 / 31 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have : 286 / 2 ^ 128 * θ ≤ 286 / 2 ^ 128 * 33 := by gcongr
    unfold D; linarith [show (1 / 2 ^ 89 / 31 + 286 / 2 ^ 128 * 33 : ℝ) ≤ 1 / 2 ^ 93 by norm_num]
  have hD : 0 ≤ D := by unfold D; positivity
  rw [gauss_apply (by norm_num), rho_eq, ← ENNReal.ofReal_mul hD]
  by_cases hz : z = 0
  · subst hz
    refine draw_zero.trans (ENNReal.ofReal_le_ofReal ?_)
    have r0 : r (Int.natAbs 0) = 1 := by simp [r]
    rw [r0]; refine le_trans ?_ hinv
    have hc : 2 ^ 128 * (∑ k ∈ Icc 1 143, r k) / Z - 143 ≤ c 1 := by
      unfold c; push_cast
      rw [mul_sum, sum_div, show (143 : ℝ) = ∑ _k ∈ Icc 1 143, (1 : ℝ) by simp, ← sum_sub_distrib]
      exact sum_le_sum fun k _ => (Nat.sub_one_lt_floor _).le
    have hs : (∑ k ∈ Icc 1 143, r k) = (Z - 1) / 2 := by unfold Z; ring
    have e : 2 ^ 128 * ((Z - 1) / 2) / Z = 2 ^ 127 - 2 ^ 127 * (1 / Z) := by field_simp
    rw [hs, e] at hc
    have z0 : 0 ≤ 1 / Z := by positivity
    rw [div_le_iff₀ (by positivity)]
    rcases le_total (2 * c 1) (2 ^ 128) with h | h
    · rw [Nat.cast_sub h]; push_cast; linarith
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]; positivity
  · refine (draw_ne hz).trans (ENNReal.ofReal_le_ofReal ?_)
    have hr := r_pos z.natAbs
    split_ifs
    · have : (m z.natAbs : ℝ) ≤ 2 ^ 128 * r z.natAbs / Z := Nat.floor_le (by positivity)
      calc _ ≤ r z.natAbs * (1 / Z) := by rw [div_le_iff₀ (by positivity)]; exact this.trans_eq (by ring)
        _ ≤ r z.natAbs * (D * (1 / θ)) := by
          gcongr; linarith [show (0 : ℝ) ≤ 286 / 2 ^ 128 by positivity]
        _ = _ := by ring
    · rw [Nat.cast_zero, zero_div]; positivity

/-- The product of the costs for at most 6 and 5 weights, over 1,792 and 2,048 values. -/
theorem cost {a b : ℕ} (ha : a ≤ 5) (hb : b ≤ 4) :
    (D * (D * J) ^ a) ^ (7 * 256) * (D * (D * J) ^ b) ^ (8 * 256) ≤ 1 + 1 / 2 ^ 77 := by
  have hD : D ≤ exp (1 / 2 ^ 93) := by unfold D; linarith [add_one_le_exp (1 / 2 ^ 93 : ℝ)]
  have hJ : J ≤ exp (1.001 / 2 ^ 92) := by unfold J; linarith [add_one_le_exp (1.001 / 2 ^ 92 : ℝ)]
  have D0 : 0 ≤ D := by unfold D; positivity
  have J0 : 0 ≤ J := by unfold J; positivity
  have ha' : (a : ℝ) ≤ 5 := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ 4 := by exact_mod_cast hb
  calc _ ≤ (exp (1 / 2 ^ 93) * (exp (1 / 2 ^ 93) * exp (1.001 / 2 ^ 92)) ^ a) ^ (7 * 256) *
        (exp (1 / 2 ^ 93) * (exp (1 / 2 ^ 93) * exp (1.001 / 2 ^ 92)) ^ b) ^ (8 * 256) := by gcongr
    _ ≤ exp (0.9 / 2 ^ 77) := by
        simp only [← exp_add, ← exp_nat_mul]
        apply exp_le_exp.2
        push_cast; nlinarith
    _ ≤ _ := (exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans (by norm_num)

theorem of_lists {ws ws' : List ℕ} (h : Smooth 1 ws ∧ Smooth 1 ws' ∧ ws.length ≤ 5 ∧ ws'.length ≤ 4) (x : Pair) :
    pair (1 :: ws) (1 :: ws') x ≤ .ofReal (1 + 1 / 2 ^ 77) * gauss₂ (spread (1 :: ws)) (spread (1 :: ws')) x := by
  have D0 : 0 ≤ D := by unfold D; positivity
  have J0 : 0 ≤ J := by unfold J; positivity
  exact pair_near (by positivity) (by positivity) (value_cons D0 draw_near ws h.1) (value_cons D0 draw_near ws' h.2.1)
    (cost h.2.2.1 h.2.2.2) x

/-- The list starts with the weight 1, each later join is smooth, and at most n weights follow. -/
abbrev Good (l : List ℕ) (n : ℕ) : Prop := l = 1 :: l.tail ∧ Smooth 1 l.tail ∧ l.tail.length ≤ n
theorem of_good {l l' : List ℕ} (h : Good l 5) (h' : Good l' 4) (x : Pair) :
    pair l l' x ≤ .ofReal (1 + 1 / 2 ^ 77) * gauss₂ (spread l) (spread l') x := by
  rw [h.1, h'.1]; exact of_lists ⟨h.2.1, h'.2.1, h.2.2, h'.2.2⟩ x

/-- **The sampler's pairs.** For weights that start with 1, join smoothly and number at most six and five, the pair is at
most `1 + 2^-77` times the exact Gaussian pair. -/
theorem pair_ratio {l l' : List ℕ} (h : Good l 5) (h' : Good l' 4) :
    RatioLe (.ofReal (1 + 1 / 2 ^ 77)) (pair l l') (gauss₂ (spread l) (spread l')) := of_good h h'
end ShortLived.Draw
