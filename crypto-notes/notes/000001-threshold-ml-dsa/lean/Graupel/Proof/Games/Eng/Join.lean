import Graupel.Proof.Games.Eng.Draw
import Graupel.Proof.Games.Tab.Join
open Common Common.Gauss

noncomputable section
namespace Graupel.Proof.Games.Engine
open Classical Finset Real
open scoped ENNReal

theorem delta_eq (a : ℝ) : delta a = Gauss.delta a := rfl
theorem delta_three : Gauss.delta 3 ≤ 1 / 2 ^ 255 := by
  refine delta_three_le.trans ?_
  calc (2 : ℝ) ^ (-(255.2 : ℝ)) ≤ 2 ^ (-(255 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ ≤ _ := by rw [Real.rpow_neg (by norm_num), one_div]; norm_num
theorem one_le_J (a : ℝ) : 1 ≤ J a := by
  unfold J; rw [delta_eq]; linarith [delta_nonneg a, show (0 : ℝ) ≤ 1 / 2 ^ 250 by positivity]

theorem Near.one_le {p : PMF ℤ} {s F : ℝ} (h : Near p s F) : 1 ≤ F := by
  have := ENNReal.tsum_le_tsum h
  rw [ENNReal.tsum_mul_left, p.tsum_coe, (gauss s 0).tsum_coe, mul_one] at this
  exact ENNReal.one_le_ofReal.1 this
theorem Near.mono {p : PMF ℤ} {s F G : ℝ} (h : Near p s F) (hG : F ≤ G) : Near p s G := fun z =>
  (h z).trans (by gcongr)

theorem thetas {s1 s2 s' s'' a : ℝ} (h1 : 3 ≤ s1) (h2 : 3 ≤ s2) (h' : 3 ≤ s') (ha : 1 ≤ a) (h'' : a ≤ s'')
    (hm : s'' * s' = s1 * s2) (u : ℝ) : theta s'' u * theta s' 0 ≤ J a * (theta s1 0 * theta s2 0) := by
  have x := (theta_mem (a := a) (by linarith) h'' u).2
  have b := (theta_mem (a := 3) (by norm_num) h' 0).2
  have c := (theta_mem (a := 3) (by norm_num) h1 0).1
  have d := (theta_mem (a := 3) (by norm_num) h2 0).1
  have e2 := delta_three
  have p1 := delta_nonneg a; have p2 := delta_nonneg 3
  have hp : 0 < √(2 * π) := by positivity
  have hJ : (1 + Gauss.delta a) * (1 + 1 / 2 ^ 255) ≤ J a * ((1 - 1 / 2 ^ 255) * (1 - 1 / 2 ^ 255)) := by
    unfold J; rw [delta_eq]; linarith [delta_lt_one ha]
  have hJ0 : 0 ≤ J a := zero_le_one.trans (one_le_J a)
  have t0 := (theta_pos (s := s') (by linarith) 0).le
  have s0 : 0 < s'' := by linarith
  calc _ ≤ (s'' * √(2 * π) * (1 + Gauss.delta a)) * (s' * √(2 * π) * (1 + 1 / 2 ^ 255)) := by
        refine mul_le_mul x (b.trans (by gcongr)) t0 (by positivity)
    _ = (s'' * s') * √(2 * π) ^ 2 * ((1 + Gauss.delta a) * (1 + 1 / 2 ^ 255)) := by ring
    _ ≤ (s1 * s2) * √(2 * π) ^ 2 * (J a * ((1 - 1 / 2 ^ 255) * (1 - 1 / 2 ^ 255))) := by
        rw [hm]; gcongr
    _ = J a * ((s1 * √(2 * π) * (1 - 1 / 2 ^ 255)) * (s2 * √(2 * π) * (1 - 1 / 2 ^ 255))) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (le_trans (by gcongr) c) (le_trans (by gcongr) d)
          (by positivity) (theta_pos (by linarith) 0).le) hJ0

theorem join : Join := by
  intro p p' s1 s2 F1 F2 a k hp hp' h1 h2 ha s' h'' z
  have f1 : 0 ≤ F1 := zero_le_one.trans hp.one_le
  have f2 : 0 ≤ F2 := zero_le_one.trans hp'.one_le
  have hs : s' ^ 2 = s1 ^ 2 + k ^ 2 * s2 ^ 2 := sq_sqrt (by positivity)
  have h' : 3 ≤ s' := Real.le_sqrt_of_sq_le (by nlinarith [show 0 ≤ (k : ℝ) ^ 2 * s2 ^ 2 by positivity])
  clear_value s'
  set u : ℝ := k * s2 ^ 2 * z / s' ^ 2
  have t1 := theta_pos (s := s1) (by linarith) 0
  have t2 := theta_pos (s := s2) (by linarith) 0
  have t' := theta_pos (s := s') (by linarith) 0
  have hr := rho_pos s' (z - 0)
  have hJ0 : 0 ≤ J a := zero_le_one.trans (one_le_J a)
  set M := F1 * F2 * rho s' (z - 0) / (theta s1 0 * theta s2 0)
  have hM : 0 ≤ M := by positivity
  rw [Annex.Tab.add_apply]
  calc _ ≤ ∑' x : ℤ, ENNReal.ofReal M * .ofReal (rho (s1 * s2 / s') (x - u)) := by
        refine ENNReal.tsum_le_tsum fun x => (mul_le_mul' (hp _) (hp' x)).trans (le_of_eq ?_)
        have r1 := rho_pos s1 (((z - k * x : ℤ) : ℝ) - 0)
        have r2 := rho_pos s2 ((x : ℝ) - 0)
        rw [gauss_apply (by linarith), gauss_apply (by linarith), ← ENNReal.ofReal_mul f1, ← ENNReal.ofReal_mul f2,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hM]
        congr 1
        have := Annex.Tab.square_join (z := z) (a := x) (by linarith : 0 < s1) (by linarith : 0 < s2) hs
        push_cast
        calc _ = F1 * F2 * (rho s1 (z - k * x - 0) * rho s2 (x - 0)) / (theta s1 0 * theta s2 0) := by
              field_simp
          _ = _ := by rw [this]; simp only [M, u]; ring
    _ = .ofReal M * .ofReal (theta (s1 * s2 / s') u) := by
        rw [ENNReal.tsum_mul_left]; congr 1
        exact tsum_weights (by positivity) u
    _ ≤ _ := by
        rw [gauss_apply (by linarith), ← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h := thetas h1 h2 h' ha h'' (by field_simp) u
        calc M * theta (s1 * s2 / s') u
            = F1 * F2 * (rho s' (z - 0) / theta s' 0) * (theta (s1 * s2 / s') u * theta s' 0) /
              (theta s1 0 * theta s2 0) := by simp only [M]; field_simp
          _ ≤ F1 * F2 * (rho s' (z - 0) / theta s' 0) * (J a * (theta s1 0 * theta s2 0)) /
              (theta s1 0 * theta s2 0) := by gcongr
          _ = _ := by field_simp

def norm2 (ws : List ℕ) : ℝ := (ws.map fun k : ℕ => (k : ℝ) ^ 2).sum
theorem norm2_snoc (ws : List ℕ) (k : ℕ) : norm2 (ws ++ [k]) = norm2 ws + k ^ 2 := by simp [norm2]
theorem value_snoc (p : PMF ℤ) (ws : List ℕ) (k : ℕ) :
    weightedSum p (ws ++ [k]) = (do let v ← weightedSum p ws; let x ← p; pure (v + k * x)) := by
  simp [weightedSum]
theorem value_one (p : PMF ℤ) : weightedSum p [1] = p := by
  show (PMF.pure 0).bind (fun v => p.bind fun x => PMF.pure (v + ((1 : ℕ) : ℤ) * x)) = p
  simp

theorem near_snoc {p : PMF ℤ} {s F G : ℝ} {ws : List ℕ} {k : ℕ} (hs : 6.8542 ≤ s) (hp : Near p s G)
    (h : Near (weightedSum p ws) (chainDeviation s ws) F) (h1 : 1 ≤ norm2 ws) (hk : norm2 ws + k ^ 2 ≤ 6.8542 ^ 2 * norm2 ws) :
    Near (weightedSum p (ws ++ [k])) (chainDeviation s (ws ++ [k])) (F * G * J (s / 6.8542)) := by
  have s0 : 0 < s := by linarith
  have g1 : 1 ≤ √(norm2 ws) := Real.le_sqrt_of_sq_le (by linarith)
  have e : √(chainDeviation s ws ^ 2 + k ^ 2 * s ^ 2) = chainDeviation s (ws ++ [k]) := by
    show √((s * √(norm2 ws)) ^ 2 + k ^ 2 * s ^ 2) = s * √(norm2 (ws ++ [k]))
    rw [norm2_snoc, mul_pow, sq_sqrt (by linarith), mul_comm ((k : ℝ) ^ 2), ← mul_add, sqrt_mul (by positivity),
      sqrt_sq s0.le]
  have hj := join _ _ _ _ _ _ (s / 6.8542) k h hp (show 3 ≤ s * √(norm2 ws) by nlinarith) (by linarith)
    (by rw [le_div_iff₀ (by norm_num)]; linarith)
  simp only [e] at hj
  rw [value_snoc]
  refine hj ?_
  show s / 6.8542 ≤ s * √(norm2 ws) * s / (s * √(norm2 (ws ++ [k])))
  have g2 : √(norm2 (ws ++ [k])) ≤ 6.8542 * √(norm2 ws) := by
    rw [norm2_snoc, sqrt_le_left (by positivity), mul_pow, sq_sqrt (by linarith)]; exact hk
  have g3 : 0 < √(norm2 (ws ++ [k])) := sqrt_pos.2 (by rw [norm2_snoc]; positivity)
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left g2 (mul_pos s0 s0).le]

theorem w_step : ∀ k, chainWeight (k + 1) ≤ chainWeight (k + 2) ∧ 10000 * chainWeight (k + 2) ≤ 68542 * chainWeight (k + 1)
  | 0 => by decide
  | k + 1 => by
    have := w_step k
    have e : chainWeight (k + 3) = 7 * chainWeight (k + 2) - chainWeight (k + 1) := rfl
    show chainWeight (k + 2) ≤ chainWeight (k + 3) ∧ 10000 * chainWeight (k + 3) ≤ 68542 * chainWeight (k + 2)
    omega

def chain (i : ℕ) : List ℕ := (List.range' 1 i).map chainWeight
theorem chain_succ (i : ℕ) : chain (i + 1) = chain i ++ [chainWeight (i + 1)] := by
  simp [chain, List.range'_concat, add_comm]
theorem chain_norm : ∀ i, 1 ≤ norm2 (chain (i + 1)) ∧
    norm2 (chain (i + 1)) + chainWeight (i + 2) ^ 2 ≤ 6.8542 ^ 2 * norm2 (chain (i + 1))
  | 0 => by norm_num [chain, norm2, chainWeight]
  | i + 1 => by
    obtain ⟨a, b⟩ := chain_norm i
    have h : (10000 * chainWeight (i + 3) : ℝ) ≤ 68542 * chainWeight (i + 2) := by exact_mod_cast (w_step (i + 1)).2
    have h0 : (0 : ℝ) ≤ chainWeight (i + 3) := Nat.cast_nonneg _
    have h2 : (chainWeight (i + 3) : ℝ) ^ 2 ≤ 6.8542 ^ 2 * chainWeight (i + 2) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ h0 (by linarith) 2
    rw [chain_succ (i + 1), norm2_snoc]
    constructor <;> nlinarith [sq_nonneg (chainWeight (i + 2) : ℝ)]

theorem chain_near {p : PMF ℤ} {s G : ℝ} (hs : 6.8542 ≤ s) (hp : Near p s G) :
    ∀ i, Near (weightedSum p (chain (i + 1))) (chainDeviation s (chain (i + 1))) (G ^ (i + 1) * J (s / 6.8542) ^ i)
  | 0 => by
    have e : chain 1 = [1] := rfl
    rw [zero_add, e, value_one]; simpa [chainDeviation] using hp
  | i + 1 => by
    have := near_snoc hs hp (chain_near hs hp i) (chain_norm i).1 (chain_norm i).2
    rw [← chain_succ] at this
    convert this using 1; ring

theorem values : Values := by
  intro s K n i last hs hi hl ws
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hp := draw_near s K n (by linarith)
  have hc := chain_near hs hp i
  by_cases h0 : last = 0
  · have e : ws = chain (i + 1) := by simp [ws, chainWeights, h0, chain]
    have l : (chain (i + 1)).length = i + 1 := by simp [chain]
    rw [e, l]; exact hc
  · have e : ws = chain (i + 1) ++ [last] := by simp [ws, chainWeights, h0, chain]
    have l : (chain (i + 1) ++ [last]).length = i + 2 := by simp [chain]
    have hl' : (last : ℝ) ^ 2 ≤ chainWeight (i + 2) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hl 2
    have := near_snoc (k := last) hs hp hc (chain_norm i).1 (by linarith [(chain_norm i).2])
    rw [e, l]; convert this using 1
    rw [show i + 2 - 1 = i + 1 from rfl]; ring

end Graupel.Proof.Games.Engine
