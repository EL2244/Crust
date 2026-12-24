import Glaze.Centred.Proof.Check.Roots
import Glaze.Counted.Statement.Ledger
/-! # The charge of a challenge -/
noncomputable section
namespace Glaze.Game.Joined.Counted
open JointTest Glaze.Game.Centred Glaze.Proof JointTest.Proof Finset
variable {c : Chal} {τ θ : ℕ}

/-- `c c*`. -/
abbrev auto (c : Chal) : Fin 256 → ℤ := polyMul c (conjugate c)
theorem power_eq (c : Chal) (j) : power c j = ‖value (real c 1) j‖ ^ 2 := by
  rw [power, value, Glaze.root]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  congr 2
  · simp [Centred.real]
  · ring_nf
theorem value_auto (c : Chal) (j) : value (real (auto c) 1) j = (power c j : ℝ) := by
  have := value_norm c 1 j
  rwa [mul_one, ← power_eq] at this
theorem adjoint_auto (c : Chal) : SelfAdjoint (real (auto c) 1) := adjoint_of_real (value_auto c)
theorem auto_zero (c : Chal) : auto c 0 = ∑ k, c k ^ 2 := by
  rw [← Equiv.sum_comp (Equiv.neg (Fin 256)) fun k => c k ^ 2]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e = 0
  · subst h; simp [conjugate, sq]
  · rw [if_neg (by simpa using h), conjugate, if_neg h, zero_sub, Equiv.neg_apply]; ring
theorem re_value {a : Glaze.Elt} (h : SelfAdjoint a) (j : Fin 256) :
    (value a j).re = co a 0 + 2 * ∑ t : Fin 128 with t ≠ 0, co a t * Real.cos (Real.pi * t.val * (2 * j.val + 1) / 256) := by
  have re (k : ℕ) : (Glaze.root j ^ k).re = Real.cos (Real.pi * k * (2 * j + 1) / 256) := by
    rw [Glaze.root, ← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
    congr 2; push_cast; ring
  have := halves (fun t => co a t * Real.cos (Real.pi * t * (2 * j + 1) / 256)) (fun t h0 h1 => by
    rw [co_back h h0 (by omega), Nat.cast_sub (by omega), show Real.pi * ((256 : ℕ) - t) * (2 * j + 1) / 256 =
      (j : ℕ) * (2 * Real.pi) + (Real.pi - Real.pi * t * (2 * j + 1) / 256) by push_cast; ring, add_comm,
      Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]; ring) (by simp [co_half h])
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one] at this
  rw [← this, value, Complex.re_sum]
  exact sum_congr rfl fun k _ => by rw [Complex.re_ofReal_mul, re, co_val]
theorem power_cos (c : Chal) (j : Fin 256) : power c j = co (real (auto c) 1) 0 +
    2 * ∑ t : Fin 128 with t ≠ 0, co (real (auto c) 1) t * Real.cos (Real.pi * t.val * (2 * j.val + 1) / 256) := by
  rw [← re_value (adjoint_auto c), value_auto, Complex.ofReal_re]
theorem power_rev (c : Chal) (j : Fin 256) : power c j.rev = power c j := by
  rw [power_cos, power_cos]
  congr 2
  refine sum_congr rfl fun t _ => ?_
  rw [Fin.val_rev, show 256 - (j.val + 1) = 255 - j.val by omega, Nat.cast_sub (by omega), show Real.pi * t.val * (2 * ((255 : ℕ) - j.val) + 1) / 256 =
    (t : ℕ) * (2 * Real.pi) - Real.pi * t.val * (2 * j.val + 1) / 256 by push_cast; ring, Real.cos_nat_mul_two_pi_sub]
theorem power_nonneg (c : Chal) (j) : 0 ≤ power c j := sq_nonneg _
theorem sum_power (c : Chal) : ∑ j, power c j = 256 * (∑ k, c k ^ 2 : ℤ) := by
  have := avg_value_sq (real c 1)
  rw [sq_real, Glaze.avg] at this
  simp only [power_eq]; linarith
theorem sum_power_sq (c : Chal) : ∑ j, power c j ^ 2 = 256 * (∑ k, auto c k ^ 2 : ℤ) := by
  have := avg_value_sq (real (auto c) 1)
  rw [sq_real, Glaze.avg] at this
  simp only [value_auto, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
  linarith
theorem co_auto (c : Chal) (t : Fin 128) : co (real (auto c) 1) t = auto c (t.castLE (by norm_num)) := by
  have := co_val (real (auto c) 1) (t.castLE (by norm_num))
  rw [Fin.val_castLE] at this
  rw [this, Centred.real, div_one]
/-- The integer value misses the real one by under `2¹⁵`. -/
theorem atRoot_close (h : Admissible τ θ c) (t1 : τ ≤ 60) (t2 : θ ≤ 5490) (z : Fin 128) :
    |(Row.atRoot (fun t => auto c (t.castLE (by norm_num))) z : ℝ) - 2 ^ 48 * power c (z.castLE (by norm_num))| ≤ 2 ^ 15 := by
  have near := atRoot_near (fun t => auto c (t.castLE (by norm_num))) (fun t => co (real (auto c) 1) t) 0 (fun t => by rw [co_auto, sub_self, abs_zero]) z
  rw [power_cos]
  refine near.trans ?_
  have sq := squares (adjoint_auto c)
  rw [sq_real] at sq
  simp only [co_auto, Centred.real, div_one, one_pow, auto_zero, h.1] at sq
  have b : (10 : ℝ) ^ 4 * ((∑ t, auto c t ^ 2 : ℤ) - τ ^ 2) ≤ θ ^ 2 := by exact_mod_cast h.2.1
  have cs := sq_sum_le_card_mul_sum_sq (s := ({t | t ≠ 0} : Finset (Fin 128))) (f := fun t => |(auto c (t.castLE (by norm_num)) : ℝ)|)
  simp only [card_rest, sq_abs, Nat.cast_ofNat] at cs
  have z0 : auto c (Fin.castLE (by norm_num) (0 : Fin 128)) = τ := (auto_zero c).trans h.1
  have t1 : (τ : ℝ) ≤ 60 := by exact_mod_cast t1
  have t2 : (θ : ℝ) ^ 2 ≤ 5490 ^ 2 := by gcongr; exact_mod_cast t2
  rw [mass, z0]
  push_cast at sq b ⊢
  rw [abs_of_nonneg (Nat.cast_nonneg τ)]
  generalize ∑ t : Fin 128 with t ≠ 0, |(auto c (t.castLE _) : ℝ)| = S at cs ⊢
  have : S ≤ 440 := by
    by_contra n
    nlinarith [not_le.1 n]
  linarith
theorem charge_mem (h : Admissible τ θ c) (t1 : τ ≤ 60) (t2 : θ ≤ 5490) (z : Fin 128) :
    2 ^ 16 * power c (z.castLE (by norm_num)) ≤ charge c z ∧ charge c z < 2 ^ 16 * power c (z.castLE (by norm_num)) + 1 + 2⁻¹ ^ 16 := by
  obtain ⟨l, u⟩ := abs_le.1 (atRoot_close h t1 t2 z)
  rw [charge]
  generalize Row.atRoot _ z = a at l u ⊢
  have a1 : a + 2 ^ 15 ≤ (a + 2 ^ 15 + 2 ^ 32 - 1) / 2 ^ 32 * 2 ^ 32 := by omega
  have a2 : (a + 2 ^ 15 + 2 ^ 32 - 1) / 2 ^ 32 * 2 ^ 32 ≤ a + 2 ^ 15 + 2 ^ 32 - 1 := by omega
  generalize (a + 2 ^ 15 + 2 ^ 32 - 1) / 2 ^ 32 = q at a1 a2 ⊢
  have a1 : (a : ℝ) + 2 ^ 15 ≤ q * 2 ^ 32 := by exact_mod_cast a1
  have a2 : (q : ℝ) * 2 ^ 32 ≤ a + 2 ^ 15 + 2 ^ 32 - 1 := by exact_mod_cast a2
  constructor <;> norm_num at * <;> linarith
theorem peak_sq (h : Admissible τ θ c) (j : Fin 256) : 10 ^ 4 * (power c j - τ) ^ 2 ≤ 128 * θ ^ 2 := by
  have b : (10 : ℝ) ^ 4 * ((∑ t, auto c t ^ 2 : ℤ) - τ ^ 2) ≤ θ ^ 2 := by exact_mod_cast h.2.1
  have e : ∑ j, (power c j - τ) ^ 2 = 256 * ((∑ t, auto c t ^ 2 : ℤ) - τ ^ 2) := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum, ← sum_mul, sum_power, sum_power_sq, h.1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have ne : j ≠ j.rev := fun q => by have := congrArg Fin.val q; rw [Fin.val_rev] at this; omega
  have := sum_le_sum_of_subset_of_nonneg (s := {j, j.rev}) (subset_univ _) (f := fun j => (power c j - τ) ^ 2) fun _ _ _ => sq_nonneg _
  rw [sum_pair ne, power_rev, e] at this
  linarith
theorem formats_le : ∀ f ∈ formats, 0 < f.1 ∧ f.1 ≤ 60 ∧ f.2.1 ≤ 5490 ∧ f.1 ≤ f.2.2 ∧ 128 * f.2.1 ^ 2 ≤ 10 ^ 4 * (f.2.2 - f.1) ^ 2 := by decide +kernel
theorem charges : Charges := fun f hf c h => by
  obtain ⟨-, t1, t2, t3, t4⟩ := formats_le f hf
  refine ⟨charge_mem h t1 t2, fun j => ⟨power_rev c j, ?_⟩, by rw [sum_power, h.1]; push_cast; rfl⟩
  have a := peak_sq h j
  have t3' : (f.1 : ℝ) ≤ f.2.2 := by exact_mod_cast t3
  have t4 : (128 : ℝ) * f.2.1 ^ 2 ≤ 10 ^ 4 * (f.2.2 - f.1) ^ 2 := by exact_mod_cast t4
  exact sub_le_sub_iff_right (f.1 : ℝ) |>.1 (abs_le_of_sq_le_sq' (by linarith) (by linarith)).2
/-- Each root has its place. -/
theorem exists_place (j : Fin 256) : ∃ z : Fin 128, ∀ c, power c (z.castLE (by norm_num)) = power c j := by
  by_cases h : j.val < 128
  · exact ⟨⟨j, h⟩, fun _ => rfl⟩
  · exact ⟨⟨j.rev, by rw [Fin.val_rev]; omega⟩, fun c => power_rev c j⟩
theorem sum_covered {l : List Chal} (h : ∀ c ∈ l, Admissible τ θ c) (t1 : τ ≤ 60) (t2 : θ ≤ 5490) (z : Fin 128) :
    2 ^ 16 * (l.map (power · (z.castLE (by norm_num)))).sum ≤ ((l.map (charge · z)).sum : ℤ) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have := (charge_mem (h c List.mem_cons_self) t1 t2 z).1
    have := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp only [List.map_cons, List.sum_cons, Int.cast_add]; linarith
theorem sum_roots {l : List Chal} (h : ∀ c ∈ l, Admissible τ θ c) : ∑ j, (l.map (power · j)).sum = 256 * (l.length * τ) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih fun c hc => h c (List.mem_cons_of_mem _ hc), sum_power, (h c List.mem_cons_self).1, List.length_cons]
    push_cast; ring
theorem length_le {l : List Chal} {U : ℕ} (h : ∀ c ∈ l, Admissible τ θ c) (t0 : 0 < τ) (b : ∀ j, (l.map (power · j)).sum ≤ U) : l.length ≤ U / τ := by
  have := (sum_roots h).ge.trans (sum_le_sum fun j _ => b j)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [Nat.le_div_iff_mul_le t0]
  exact_mod_cast (show (l.length * τ : ℝ) ≤ U by push_cast at this; linarith)
theorem roots_le {l : List Chal} {U : ℕ} (h : ∀ c ∈ l, Admissible τ θ c) (t1 : τ ≤ 60) (t2 : θ ≤ 5490) (b : ∀ z, (l.map (charge · z)).sum ≤ 2 ^ 16 * U) (j) :
    (l.map (power · j)).sum ≤ U := by
  obtain ⟨z, e⟩ := exists_place j
  have a := sum_covered h t1 t2 z
  have b : (((l.map (charge · z)).sum : ℤ) : ℝ) ≤ 2 ^ 16 * U := by exact_mod_cast b z
  simp only [e] at a
  linarith
theorem bounds : Bounds := fun f hf _ _ h b =>
  have ⟨t0, t1, t2, _⟩ := formats_le f hf
  ⟨roots_le h t1 t2 b, length_le h t0 (roots_le h t1 t2 b)⟩
theorem fit₁ : Admissible 49 4476 fun k => if k.val < 49 then (if k.val * k.val % 90 < 50 then 1 else -1) else 0 := by unfold Admissible; decide +kernel
theorem fit₂ : Admissible 60 5490 fun k => if k.val < 60 then (if k.val * k.val % 90 < 50 then 1 else -1) else 0 := by unfold Admissible; decide +kernel
theorem overflows : Overflows := fun f hf => by
  obtain ⟨t0, t1, t2, -⟩ := formats_le f hf
  refine ⟨?_, fun U l h long => ⟨?_, ?_⟩⟩
  · simp only [formats, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    exacts [⟨_, fit₁⟩, ⟨_, fit₂⟩]
  · exact by_contra fun n => long.not_ge (length_le h t0 fun j => not_lt.1 fun c => n ⟨j, c⟩)
  · exact by_contra fun n => long.not_ge (length_le h t0 (roots_le h t1 t2 fun z => not_lt.1 fun c => n ⟨z, c⟩))

end Glaze.Game.Joined.Counted
