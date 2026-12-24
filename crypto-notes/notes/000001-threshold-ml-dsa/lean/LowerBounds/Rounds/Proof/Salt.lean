import LowerBounds.Rounds.Statement.Salt
import LowerBounds.Rounds.Proof.Level
/-! A request with a free part: search first, then try salts. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

theorem grind_run {R G : ℕ} (g₀ : Fin G) (f : Fin R → Fin G) :
    (grind R g₀).run f = Fin.find? fun s => decide (f s = g₀) := by
  simp [grind, Tree.run_map, Tree.run_all, Tree.run]

theorem grind_calls {R G : ℕ} (g₀ : Fin G) (f : Fin R → Fin G) : ((grind R g₀).tr f).length ≤ R := by
  simp [grind, Tree.tr_map, Tree.tr_all, Tree.tr, List.length_flatten, List.sum_ofFn]

/-- Some of `R` uniform factors equals `g₀` with chance $1 - (1 - 1/G)^R$. -/
theorem some_hit {R G : ℕ} (g₀ : Fin G) :
    avg (fun f : Fin R → Fin G => ind (∃ s, f s = g₀)) = 1 - (1 - 1 / (G : ℝ)) ^ R := by
  have : Nonempty (Fin G) := ⟨g₀⟩
  have one : avg (fun g : Fin G => ind (¬g = g₀)) = 1 - 1 / (G : ℝ) := by
    simp only [ind_not]
    rw [avg_sub, avg_const]
    have := avg_single g₀ fun _ : Fin G => (1 : ℝ)
    simp only [mul_one, Fintype.card_fin] at this
    rw [← this]
    exact congrArg (1 - ·) (congrArg avg (funext fun g => ind_congr eq_comm))
  have e : ∀ f : Fin R → Fin G, ind (∃ s, f s = g₀) = 1 - ∏ s, ind (¬f s = g₀) := fun f => by
    rw [← ind_forall, ← ind_not]; exact ind_congr (by simp)
  simp only [e]
  rw [avg_sub, avg_const, avg_pi_prod fun (_ : Fin R) (g : Fin G) => ind (¬g = g₀)]
  simp [one]

section
variable {Ω V M W Y C Z : Type} {R G : ℕ} (S : Salted Ω V M W Y C Z R G) (g₀ : Fin G) (w₀ : V → W)

def singleLister : Lister (S.ground g₀) 1 1 where
  prog := single w₀
  calls _ _ _ := by simp [single, Tree.tr]
  size _ _ _ := by simp [single, Tree.run]
  queried _ _ _ e he := by
    simp only [single, Tree.run, List.mem_singleton] at he
    subst he
    simp [single, Tree.tr]

theorem ends_single [Fintype Ω] [Nonempty Ω] [Fintype M] [Fintype W] [Fintype Y] [Nonempty Y] {p : ℝ}
    (h : S.SignsAt g₀ w₀ p) (ν : M) :
    p * (1 - (1 - 1 / (G : ℝ)) ^ R) ≤ ends (singleLister S g₀ w₀) (plainOn (C := C) (Z := Z) w₀) ν := by
  have : Nonempty (Fin G) := ⟨g₀⟩
  let E : (Fin R → Fin G) → Ω → (W → Y) → Prop := fun f ω row => ∃ s, (grind R g₀).run f = some s ∧
    (S.fmt (S.view ω)).Lands row (S.session ω ν s g₀ row) (w₀ (S.view ω))
  calc _ = avg fun F : M → Fin R → Fin G => p * ind (∃ s, F ν s = g₀) := by
        rw [avg_mul_left, avg_eval ν fun f : Fin R → Fin G => ind (∃ s, f s = g₀), some_hit]
    _ ≤ avg fun F : M → Fin R → Fin G => avg fun ω => avg fun row => ind (E (F ν) ω row) := by
        refine avg_mono fun F => ?_
        by_cases hF : ∃ s, F ν s = g₀
        · obtain ⟨s, hs⟩ : ∃ s, (grind R g₀).run (F ν) = some s := by
            rw [grind_run, ← Option.isSome_iff_exists, Fin.isSome_find?_iff]; simpa using hF
          rw [ind_pos hF, mul_one]
          refine (h ν s).trans ?_
          rw [pr_eq, avg_prod]
          exact avg_mono fun ω => avg_mono fun row => ind_mono fun hl => ⟨s, hs, hl⟩
        · rw [ind_neg hF, mul_zero]
          exact avg_nonneg fun _ => avg_nonneg fun _ => ind_nonneg
    _ ≤ _ := by
        rw [ends, pr_eq, avg_prod, avg_prod, avg_comm]
        refine avg_mono fun ω => avg_mono fun F => avg_mono fun row => ind_mono ?_
        rintro ⟨s, hs, hl⟩
        have hg : F ν s = g₀ := by
          rw [grind_run] at hs; simpa using Fin.eq_true_of_find?_eq_some hs
        have hses : (S.ground g₀).session (ω, F) ν row = S.session ω ν s g₀ row := by
          simp [Salted.ground, hs, hg]
        refine ⟨w₀ (S.view ω), ?_, ?_, ?_⟩
        · dsimp only; rw [hses]; exact hl
        · dsimp only; rw [hses]
          obtain ⟨z, ho, hc⟩ := hl
          exact ⟨(), _, z, ho, by simp [plainOn, Salted.ground], by simpa [plainOn, Salted.ground] using hc⟩
        · simp [singleLister, single, Tree.run, Salted.ground]
end

theorem free_salt_proof : FreeSalt := by
  intro Ω V M W Y C Z _ _ _ _ _ _ R G m m' S g₀ w₀ μ μ' lo hi p hinj hlo hB hm hr _ h
  have : Nonempty (Fin G) := ⟨g₀⟩
  have hb := birthday_proof _ _ M W Y C Z Unit (S.ground g₀) 1 1 m m' (singleLister S g₀ w₀) (plainOn w₀) μ μ' lo hi
    (p * (1 - (1 - 1 / (G : ℝ)) ^ R)) hinj hlo hB one_pos hm (by simpa using hr)
    (by calc (m : ℝ) * _ = ∑ _i : Fin m, p * (1 - (1 - 1 / (G : ℝ)) ^ R) := by simp
          _ ≤ _ := sum_le_sum fun i _ => ends_single S g₀ w₀ h (μ i))
  exact ⟨singleLister S g₀ w₀, rfl, by simpa using hb.1, grind_calls g₀, by simpa using hb.2⟩

set_option exponentiation.threshold 600 in
theorem salt_arith {B G Q p s : ℝ} {m n : ℕ} {Gn : ℕ} (hG : G = Gn) (hG1 : 1 ≤ G) (hB : 2 ^ 225 ≤ B) (hB' : B ≤ 2 ^ 226)
    (h1 : √B ≤ m) (h2 : (m : ℝ) < √B + 1) (h3 : B / m ≤ n) (h4 : (n : ℝ) < B / m + 1) (hQ : Q ≤ 2 ^ 100)
    (hp : 1 / 2 ^ 60 ≤ p) (hGp : G / p ≤ 3 * 2 ^ 189)
    (hs : 0.999 / B / (1.001 / B) * (1 - (1 - m * (1.001 / B)) ^ n) *
      (p * (1 - (1 - 1 / G) ^ Gn) - (m - 1) * (1.001 / B) / 2) ≤ s) :
    Q + G + m + n < 2 ^ 192 * s := by
  have hB0 : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have r1 : (2 : ℝ) ^ 112 ≤ √B := Real.le_sqrt_of_sq_le (by linarith [show ((2 : ℝ) ^ 112) ^ 2 ≤ 2 ^ 225 by norm_num])
  have r2 : √B ≤ 2 ^ 113 := Real.sqrt_le_iff.2 ⟨by positivity, by linarith [show (2 : ℝ) ^ 226 = (2 ^ 113) ^ 2 by norm_num]⟩
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) (r1.trans h1)
  have hmU : (m : ℝ) ≤ 2 ^ 114 := by linarith [show (2 : ℝ) ^ 113 + 1 ≤ 2 ^ 114 by norm_num]
  have hnU : (n : ℝ) ≤ 2 ^ 115 := by
    have : B / m ≤ 2 ^ 114 := by
      rw [div_le_iff₀ hm0]; nlinarith [show (2 : ℝ) ^ 226 = 2 ^ 114 * 2 ^ 112 by norm_num]
    linarith [show (2 : ℝ) ^ 114 + 1 ≤ 2 ^ 115 by norm_num]
  have hξ : (m : ℝ) * (1.001 / B) ≤ 1 / 2 ^ 100 := by
    rw [← mul_div_assoc, div_le_iff₀ hB0]
    nlinarith [show (2 : ℝ) ^ 114 * 1.001 ≤ 1 / 2 ^ 100 * 2 ^ 225 by norm_num]
  have a1 : 0.632 ≤ 1 - (1 - m * (1.001 / B)) ^ n := by
    refine match_ge (hξ.trans (by norm_num)) ?_
    have : B ≤ m * n := by rwa [div_le_iff₀ hm0, mul_comm] at h3
    rw [show (m : ℝ) * (1.001 / B) * n = 1.001 * (m * n) / B by ring, le_div_iff₀ hB0]; nlinarith
  have a2 : 0.632 ≤ 1 - (1 - 1 / G) ^ Gn := by
    refine match_ge (by rw [div_le_one (by linarith)]; exact hG1) ?_
    rw [← hG, one_div, inv_mul_cancel₀ (by linarith)]
  have a3 : 0.6319 * p ≤ p * (1 - (1 - 1 / G) ^ Gn) - (m - 1) * (1.001 / B) / 2 := by
    have b : (0 : ℝ) < 1.001 / B := by positivity
    have c : ((m : ℝ) - 1) * (1.001 / B) / 2 ≤ 1 / 2 ^ 100 := by nlinarith
    have d : (1 : ℝ) / 2 ^ 100 ≤ 0.0001 * (1 / 2 ^ 60) := by norm_num
    nlinarith
  have r : (0.999 : ℝ) / B / (1.001 / B) = 999 / 1001 := by field_simp; norm_num
  rw [r] at hs
  have a4 : 0.398 * p ≤ s := by
    refine le_trans ?_ hs
    have := mul_le_mul a1 a3 (by positivity) (by linarith)
    nlinarith
  have hG2 : G ≤ 3 * 2 ^ 189 * p := by rwa [div_le_iff₀ hp0] at hGp
  have e1 : (2 : ℝ) ^ 100 + 2 ^ 114 + 2 ^ 115 < 0.02 * 2 ^ 192 * (1 / 2 ^ 60) := by norm_num
  have e2 : (3 : ℝ) * 2 ^ 189 = 0.375 * 2 ^ 192 := by norm_num
  have e3 : 0.02 * 2 ^ 192 * (1 / 2 ^ 60) ≤ (0.02 : ℝ) * 2 ^ 192 * p := by gcongr
  rw [e2] at hG2
  have e4 : (2 : ℝ) ^ 192 * (0.398 * p) ≤ 2 ^ 192 * s := by gcongr
  nlinarith

theorem requests_one (B : ℕ) : requests 1 1 1 B = ⌈√(B : ℝ)⌉₊ := by simp [requests]
theorem targets_one (B : ℕ) : targets 1 1 1 B = ⌈(B : ℝ) / requests 1 1 1 B⌉₊ := by simp [targets]

set_option exponentiation.threshold 600 in
theorem free_salt65_proof : FreeSalt65 := by
  intro Ω V M W Y C Z _ _ _ _ _ _ G Q S g₀ w₀ p B m m' μ μ' hinj hB hQ hp h hGp
  have b1 : (2 : ℝ) ^ 225 ≤ B := by exact_mod_cast (show 2 ^ 225 ≤ ballSize 49 by rw [ball49]; decide +kernel)
  have b2 : (B : ℝ) ≤ 2 ^ 226 := by exact_mod_cast (show ballSize 49 ≤ 2 ^ 226 by rw [ball49]; decide +kernel)
  have hmdef : m = ⌈√(B : ℝ)⌉₊ := requests_one B
  have hndef : m' = ⌈(B : ℝ) / m⌉₊ := targets_one B
  clear_value B m m'
  have hB0 : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) b1
  have h1 : √(B : ℝ) ≤ m := hmdef ▸ Nat.le_ceil _
  have h2 : (m : ℝ) < √(B : ℝ) + 1 := hmdef ▸ Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hm0 : (0 : ℝ) < m := (Real.sqrt_pos.2 hB0).trans_le h1
  have r2 : √(B : ℝ) ≤ 2 ^ 113 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by linarith [show (2 : ℝ) ^ 226 = (2 ^ 113) ^ 2 by norm_num]⟩
  obtain ⟨Λ, hΛ, -, -, hs⟩ := free_salt_proof Ω V M W Y C Z G G m m' S g₀ w₀ μ μ' (0.999 / B) (1.001 / B) p hinj
    (by positivity) hB (by exact_mod_cast hm0)
    (by rw [← mul_div_assoc, div_le_one hB0]; nlinarith [show ((2 : ℝ) ^ 113 + 1) * 1.001 ≤ 2 ^ 225 by norm_num])
    (le_trans (by positivity) hp) h
  refine ⟨Λ, hΛ, salt_arith rfl (by exact_mod_cast g₀.pos) b1 b2 h1 h2 (hndef ▸ Nat.le_ceil _)
    (hndef ▸ Nat.ceil_lt_add_one (by positivity)) (by exact_mod_cast hQ) hp hGp hs⟩

end LowerBounds.Rounds
