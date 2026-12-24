import Rime.Proof.Lemmas.Sampler.SHaarDec

open scoped BigOperators Nat
open PowerSeries

namespace Rime.Lemmas.Sampler.S
open Rime.Lemmas.Sampler

theorem ex_cs (m : List ℕ) (b D : ℕ) (a g : ℤ → ℝ) (ha : ∀ u : ℤ, 0 ≤ u → u ≤ mu m b D → 0 ≤ a u) :
    (ex m b D fun u => a u * g u) ^ 2 ≤ ex m b D a * ex m b D fun u => a u * g u ^ 2 := by
  have hq : ∀ x : ℝ, 0 ≤ ex m b D a * (x * x) + (-2 * ex m b D fun u => a u * g u) * x +
      ex m b D fun u => a u * g u ^ 2 := by
    intro x
    have hnn : 0 ≤ ex m b D fun u => a u * (g u - x) ^ 2 :=
      ex_nonneg m b D _ fun u h0 h1 => mul_nonneg (ha u h0 h1) (sq_nonneg _)
    have hfun : (fun u => a u * (g u - x) ^ 2) =
        fun u => (a u * g u ^ 2 - (2 * x) • (a u * g u)) + (x * x) • a u := by
      funext u; simp only [smul_eq_mul]; ring
    rw [hfun, ex_add, ex_sub, ex_smul, ex_smul, smul_eq_mul, smul_eq_mul] at hnn
    linarith
  have := discrim_le_zero hq
  unfold discrim at this
  nlinarith

theorem OS_split (m : List ℕ) (b D : ℕ) (s : ℤ) :
    OS m 0 (b + D) s = (2 : ℝ) ^ b • ex m 0 b fun u =>
      if (2 : ℤ) ^ b ∣ u - s then eS (2 * (u : ℝ) - (mu m 0 b : ℝ)) * OS m b D ((s - u) / 2 ^ b) else 0 := by
  have hmu : (mu m 0 (b + D) : ℝ) = (mu m 0 b : ℝ) + 2 ^ b * (mu m b D : ℝ) := by
    rw [mu_add]; push_cast; simp
  unfold OS
  rw [ex_split, pow_add, mul_smul, ← ex_smul]
  congr 1
  congr 1
  funext u
  simp only [zero_add]
  by_cases hd : (2 : ℤ) ^ b ∣ u - s
  · rw [if_pos hd]
    obtain ⟨c, hc⟩ := hd
    have hσ : (s - u) / 2 ^ b = -c := by
      rw [show s - u = 2 ^ b * (-c) by linear_combination -hc]
      exact Int.mul_ediv_cancel_left _ (pow_ne_zero b two_ne_zero)
    rw [hσ, mul_smul_comm, ex_mul_left]
    congr 2
    funext v
    rw [mul_smul_comm, eS_mul]
    have h1 : u + 2 ^ b * v - s = 2 ^ b * (v + c) := by linear_combination hc
    rw [h1, chiD_pow_mul, sub_neg_eq_add, pow_zero, one_mul, hmu]
    congr 2
    push_cast; ring
  · rw [if_neg hd]
    have h0 : ∀ v : ℤ, chiD (b + D) (u + 2 ^ b * v - s) = 0 := by
      intro v
      apply chiD_of_not_dvd_low
      intro h
      apply hd
      have := dvd_sub h (dvd_mul_right ((2 : ℤ) ^ b) v)
      rwa [show u + 2 ^ b * v - s - 2 ^ b * v = u - s by ring] at this
    simp only [h0, Int.cast_zero, zero_smul]
    rw [ex_const, smul_zero]

theorem coeff_level (m : List ℕ) (b D n : ℕ) (s : ℤ) :
    coeff n (KS m (b + D) * OS m 0 (b + D) s) = (2 : ℝ) ^ b * ex m 0 b fun u =>
      if (2 : ℤ) ^ b ∣ u - s then
        coeff n (eS (2 * (u : ℝ) - (mu m 0 b : ℝ)) * (KS m (b + D) * OS m b D ((s - u) / 2 ^ b))) else 0 := by
  rw [OS_split, mul_smul_comm, ex_mul_left, map_smul, ex_coeff, smul_eq_mul]
  congr 2
  funext u
  split_ifs
  · congr 1; ring
  · simp

theorem majC_nonneg (m : List ℕ) (l D : ℕ) (σ : ℤ) (n : ℕ) : 0 ≤ majC m l D σ n :=
  coeff_eS_absS_nonneg (Nat.cast_nonneg _) _ _

theorem majC_add_pow (m : List ℕ) (l D : ℕ) (σ : ℤ) (n : ℕ) : majC m l D (σ + 2 ^ D) n = majC m l D σ n := by
  unfold majC; rw [OS_add_pow, mul_neg, absS_neg]

theorem majC_emod (m : List ℕ) (l D : ℕ) (σ : ℤ) (n : ℕ) :
    majC m l D σ n = majC m l D (σ % 2 ^ D) n := by
  have hper : Function.Periodic (fun x : ℤ => majC m l D x n) ((2 : ℤ) ^ D) := fun x => majC_add_pow m l D x n
  have := hper.sub_int_mul_eq (x := σ) (σ / 2 ^ D)
  rw [Int.emod_def, mul_comm ((2 : ℤ) ^ D)]
  exact this.symm

theorem abs_level_le (m : List ℕ) (b D n : ℕ) (s : ℤ) :
    |coeff n (KS m (b + D) * OS m 0 (b + D) s)| ≤ (2 : ℝ) ^ b * ex m 0 b fun u =>
      if (2 : ℤ) ^ b ∣ u - s then majC m (b + D) D ((s - u) / 2 ^ b) n else 0 := by
  rw [coeff_level, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ b)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_ex_le _ _ _ _).trans (ex_mono _ _ _ _ _ fun u h0 h1 => ?_)
  split_ifs
  · unfold majC
    rw [Nat.add_sub_cancel]
    refine (abs_coeff_eS_mul_le _ _ _).trans (coeff_eS_absS_mono (abs_nonneg _) ?_ _ _)
    have h0' : (0 : ℝ) ≤ u := by exact_mod_cast h0
    have h1' : (u : ℝ) ≤ (mu m 0 b : ℝ) := by exact_mod_cast h1
    rw [abs_le]; constructor <;> linarith
  · simp

theorem level_sup (m : List ℕ) (b D n : ℕ) (hpos : ∀ i < b, 1 ≤ m.getD i 0) (M : ℝ)
    (hM : ∀ σ : ℤ, 0 ≤ σ → σ < 2 ^ D → majC m (b + D) D σ n ≤ M) (s : ℤ) :
    |coeff n (KS m (b + D) * OS m 0 (b + D) s)| ≤ M := by
  refine (abs_level_le m b D n s).trans ?_
  have hu := ex_uniform m 0 b (by simpa using hpos) s
  calc (2 : ℝ) ^ b * ex m 0 b (fun u => if (2 : ℤ) ^ b ∣ u - s then majC m (b + D) D ((s - u) / 2 ^ b) n else 0)
      ≤ (2 : ℝ) ^ b * ex m 0 b (fun u => M * if (2 : ℤ) ^ b ∣ u - s then (1 : ℝ) else 0) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine ex_mono _ _ _ _ _ fun u _ _ => ?_
        split_ifs
        · rw [majC_emod, mul_one]
          exact hM _ (Int.emod_nonneg _ (by positivity)) (Int.emod_lt_of_pos _ (by positivity))
        · simp
    _ = M := by
        rw [← ex_mul_left, mul_left_comm, hu, mul_one]

theorem res_sum (b N : ℕ) (u : ℤ) (H : ℤ → ℝ) :
    ∑ s ∈ Finset.range (2 ^ b * N), (if (2 : ℤ) ^ b ∣ u - (s : ℤ) then H (((s : ℤ) - u) / 2 ^ b) else 0) =
      ∑ t ∈ Finset.range N, H ((t : ℤ) - u / 2 ^ b) := by
  rw [sum_range_mul_split]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hb : (0 : ℤ) < 2 ^ b := by positivity
  have h0 := Int.emod_nonneg u hb.ne'
  have h1 := Int.emod_lt_of_pos u hb
  rw [Finset.sum_eq_single (u % 2 ^ b).toNat]
  · have hr : (((u % 2 ^ b).toNat : ℕ) : ℤ) = u % 2 ^ b := Int.toNat_of_nonneg h0
    have e : ((2 ^ b * t + (u % 2 ^ b).toNat : ℕ) : ℤ) - u = 2 ^ b * ((t : ℤ) - u / 2 ^ b) := by
      push_cast; rw [hr, Int.emod_def]; ring
    rw [if_pos, e, Int.mul_ediv_cancel_left _ hb.ne']
    rw [show u - ((2 ^ b * t + (u % 2 ^ b).toNat : ℕ) : ℤ) = -(2 ^ b * ((t : ℤ) - u / 2 ^ b)) by rw [← e]; ring]
    exact (dvd_neg).2 (dvd_mul_right _ _)
  · intro r hr hne
    rw [if_neg]
    intro hd
    apply hne
    have hr' : (r : ℤ) < 2 ^ b := by have := Finset.mem_range.1 hr; exact_mod_cast this
    have hd' : (2 : ℤ) ^ b ∣ u - r := by
      have := dvd_add hd (dvd_mul_right ((2 : ℤ) ^ b) (t : ℤ))
      rwa [show u - ((2 ^ b * t + r : ℕ) : ℤ) + 2 ^ b * t = u - r by push_cast; ring] at this
    have hm : (r : ℤ) ≡ u [ZMOD 2 ^ b] := Int.modEq_iff_dvd.2 hd'
    unfold Int.ModEq at hm
    rw [Int.emod_eq_of_lt (by positivity) hr'] at hm
    rw [← hm]; simp
  · intro h
    apply absurd _ h
    rw [Finset.mem_range]
    have h2 : (((u % 2 ^ b).toNat : ℕ) : ℤ) < (2 : ℤ) ^ b := by rw [Int.toNat_of_nonneg h0]; exact h1
    exact_mod_cast h2

theorem sum_per_blocks (D N : ℕ) (H : ℤ → ℝ) (hH : ∀ σ, H (σ + 2 ^ D) = H σ) (c : ℤ) :
    ∑ t ∈ Finset.range (2 ^ D * N), H ((t : ℤ) + c) = N * ∑ σ ∈ Finset.range (2 ^ D), H σ := by
  rw [sum_range_mul_split]
  have : ∀ t' ∈ Finset.range N, ∑ r ∈ Finset.range (2 ^ D), H (((2 ^ D * t' + r : ℕ) : ℤ) + c) =
      ∑ σ ∈ Finset.range (2 ^ D), H σ := by
    intro t' _
    have e : ∀ r : ℕ, (((2 ^ D * t' + r : ℕ) : ℤ) + c) = (r : ℤ) + (c + 2 ^ D * t') := by
      intro r; push_cast; ring
    simp_rw [e]
    exact sum_shift_periodic H (2 ^ D) (by exact_mod_cast hH) _
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem level_L2 (m : List ℕ) (b D n j : ℕ) (hj : b + D ≤ j) (hpos : ∀ i < b, 1 ≤ m.getD i 0) :
    ∑ s ∈ Finset.range (2 ^ j), coeff n (KS m (b + D) * OS m 0 (b + D) (s : ℤ)) ^ 2 ≤
      2 ^ j * ((∑ σ ∈ Finset.range (2 ^ D), majC m (b + D) D (σ : ℤ) n ^ 2) / 2 ^ D) := by
  set M : ℤ → ℝ := fun σ => majC m (b + D) D σ n with hMdef
  have hu := fun s : ℤ => ex_uniform m 0 b (by simpa using hpos) s
  have hpt : ∀ s : ℤ, coeff n (KS m (b + D) * OS m 0 (b + D) s) ^ 2 ≤
      (2 : ℝ) ^ b * ex m 0 b fun u => if (2 : ℤ) ^ b ∣ u - s then M ((s - u) / 2 ^ b) ^ 2 else 0 := by
    intro s
    have habs := abs_level_le m b D n s
    have hnn : 0 ≤ (2 : ℝ) ^ b * ex m 0 b (fun u => if (2 : ℤ) ^ b ∣ u - s then M ((s - u) / 2 ^ b) else 0) :=
      mul_nonneg (by positivity) (ex_nonneg _ _ _ _ fun u _ _ => by split_ifs <;> simp [hMdef, majC_nonneg])
    have h1 : coeff n (KS m (b + D) * OS m 0 (b + D) s) ^ 2 ≤
        ((2 : ℝ) ^ b * ex m 0 b fun u => if (2 : ℤ) ^ b ∣ u - s then M ((s - u) / 2 ^ b) else 0) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    refine h1.trans ?_
    set a : ℤ → ℝ := fun u => if (2 : ℤ) ^ b ∣ u - s then 1 else 0
    have e1 : (fun u => if (2 : ℤ) ^ b ∣ u - s then M ((s - u) / 2 ^ b) else 0) =
        fun u => a u * M ((s - u) / 2 ^ b) := by funext u; simp only [a]; split_ifs <;> simp
    have e2 : (fun u => if (2 : ℤ) ^ b ∣ u - s then M ((s - u) / 2 ^ b) ^ 2 else 0) =
        fun u => a u * M ((s - u) / 2 ^ b) ^ 2 := by funext u; simp only [a]; split_ifs <;> simp
    rw [e1, e2]
    have hcs := ex_cs m 0 b a (fun u => M ((s - u) / 2 ^ b)) (fun u _ _ => by simp only [a]; split_ifs <;> simp)
    have hau : (2 : ℝ) ^ b * ex m 0 b a = 1 := hu s
    calc ((2 : ℝ) ^ b * ex m 0 b fun u => a u * M ((s - u) / 2 ^ b)) ^ 2
        = (2 : ℝ) ^ b * (2 : ℝ) ^ b * (ex m 0 b fun u => a u * M ((s - u) / 2 ^ b)) ^ 2 := by ring
      _ ≤ (2 : ℝ) ^ b * (2 : ℝ) ^ b * (ex m 0 b a * ex m 0 b fun u => a u * M ((s - u) / 2 ^ b) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (2 : ℝ) ^ b * ex m 0 b (fun u => a u * M ((s - u) / 2 ^ b) ^ 2) := by
          rw [← mul_assoc, mul_assoc ((2 : ℝ) ^ b), hau]; ring
  calc ∑ s ∈ Finset.range (2 ^ j), coeff n (KS m (b + D) * OS m 0 (b + D) (s : ℤ)) ^ 2
      ≤ ∑ s ∈ Finset.range (2 ^ j), (2 : ℝ) ^ b * ex m 0 b (fun u =>
          if (2 : ℤ) ^ b ∣ u - (s : ℤ) then M (((s : ℤ) - u) / 2 ^ b) ^ 2 else 0) :=
        Finset.sum_le_sum fun s _ => hpt s
    _ = (2 : ℝ) ^ b * ex m 0 b (fun u => ∑ s ∈ Finset.range (2 ^ j),
          if (2 : ℤ) ^ b ∣ u - (s : ℤ) then M (((s : ℤ) - u) / 2 ^ b) ^ 2 else 0) := by
        rw [← Finset.mul_sum, ex_sum]
    _ = (2 : ℝ) ^ b * ex m 0 b (fun _ => ((2 ^ (j - (b + D)) : ℕ) : ℝ) *
          ∑ σ ∈ Finset.range (2 ^ D), M σ ^ 2) := by
        congr 1
        congr 1
        funext u
        have hsplit : 2 ^ j = 2 ^ b * (2 ^ D * 2 ^ (j - (b + D))) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hsplit, res_sum b _ u (fun σ => M σ ^ 2)]
        have := sum_per_blocks D (2 ^ (j - (b + D))) (fun σ => M σ ^ 2)
          (fun σ => by simp only [hMdef]; rw [majC_add_pow]) (-(u / 2 ^ b))
        simpa [sub_eq_add_neg] using this
    _ = 2 ^ j * ((∑ σ ∈ Finset.range (2 ^ D), majC m (b + D) D (σ : ℤ) n ^ 2) / 2 ^ D) := by
        rw [ex_const]
        have hj' : (2 : ℝ) ^ j = 2 ^ b * 2 ^ D * 2 ^ (j - (b + D)) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hj']
        simp only [hMdef]
        push_cast
        field_simp

end Rime.Lemmas.Sampler.S
