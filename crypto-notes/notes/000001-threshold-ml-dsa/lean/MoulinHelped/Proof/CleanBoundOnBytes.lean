import MoulinHelped.Model.Bytes.CleanBound
import MoulinHelped.Proof.KeyOnly.Top
import MoulinHelped.Proof.ManyKeys.All
open MoulinMajority MoulinMajority.Reduction MoulinHelped.Clean MoulinHelped.ManyKeys
noncomputable section
namespace MoulinHelped.CleanOnBytes
open Finset Shared.Games Moulin.Proof Common _root_.Real
open MoulinHelped.Byte (near_final staged_collide core_mixed)
set_option exponentiation.threshold 6000
variable {G : Setup}

theorem hashes_le {c N : ℝ} (N0 : 0 ≤ N) (h : N ≤ c) {c' : ℝ} (c0 : 0 ≤ c') (h' : c' ≤ c) :
    max 0 (c' * (2 / 2 ^ 256)) + 3 * max 0 (c' * (N / 2 ^ 512)) + 3 * N / 2 ^ 256 + 3 * N ^ 2 / 2 ^ 512 ≤
      5 * c / 2 ^ 256 + 6 * c ^ 2 / 2 ^ 512 := by
  rw [max_eq_right (by positivity), max_eq_right (by positivity)]
  have a : c' * N ≤ c ^ 2 := by nlinarith
  have b : N ^ 2 ≤ c ^ 2 := by nlinarith
  have p : (0 : ℝ) < (2 ^ 256)⁻¹ := by positivity
  have p' : (0 : ℝ) < (2 ^ 512)⁻¹ := by positivity
  simp only [div_eq_mul_inv]
  generalize ((2 : ℝ) ^ 256)⁻¹ = u at *; generalize ((2 : ℝ) ^ 512)⁻¹ = w at *
  nlinarith [mul_le_mul_of_nonneg_right a p'.le, mul_le_mul_of_nonneg_right b p'.le, mul_le_mul_of_nonneg_right h p.le,
    mul_le_mul_of_nonneg_right h' p.le]
theorem pairs_le {x c : ℝ} (x0 : 0 ≤ x) (h : x ≤ c) : max 0 (x * (x - 1) / 2 * (1 / 2 ^ 512)) ≤ c ^ 2 / 2 / 2 ^ 512 := by
  refine max_le (by positivity) ?_
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
theorem price_mono {a b x c : ℝ} (a0 : 0 ≤ a) (x0 : 0 ≤ x) (h : x ≤ c) : Mix.price a b x (1 / 2 ^ 512) ≤ Mix.price a b c (1 / 2 ^ 512) := by
  unfold Mix.price; gcongr
theorem price_nonneg {a b x : ℝ} (a0 : 0 ≤ a) (x0 : 0 ≤ x) : 0 ≤ Mix.price a b x (1 / 2 ^ 512) := by unfold Mix.price; positivity
theorem calls_own (M : ℕ) : (calls M : ℝ) ≤ own M ∧ ((1024 * (2 ^ 30 * (M + 2) + 2) + 2 ^ 3 * (M + 2) : ℕ) : ℝ) ≤ own M := by
  constructor <;> exact_mod_cast (by simp only [own, calls]; omega)

theorem kems_nonneg (k : Kit G) {α : Type} (last) (A : ByteAdversary G α) : 0 ≤ kemTerms' (k := k) last A := by
  have f : 0 ≤ k.K.fail := ENNReal.toReal_nonneg
  have c : 0 ≤ k.K.clash := ENNReal.toReal_nonneg
  exact add_nonneg (by positivity) (abs_nonneg _)
theorem ko_nonneg (all) (B : Adversary G Win) {e : ℝ} (e0 : 0 ≤ e) : 0 ≤ KeyOnly.bound G all B e :=
  add_nonneg (by positivity) (sum_nonneg fun κ _ => add_nonneg (mul_nonneg (by norm_num) (rpow_nonneg (add_nonneg (add_nonneg
    (KeyOnly.nma_nonneg _) (by split_ifs; exacts [KeyOnly.recover_nonneg _, le_rfl])) e0) _)) (by positivity))
theorem staged_search (v : Gains) (n0 x : ℕ) (μ : ℝ) :
    (((v.under (2 * ·) n0).under id 0).under (max · 1) 0).search 1 x μ = v.search 2 (x + n0) μ := by
  simp only [Gains.under, id, max_self, one_mul, mul_one, mul_zero, add_zero]
theorem staged_fresh (v : Gains) (n0 x m : ℕ) (μ : ℝ) :
    (((v.under (2 * ·) n0).under id 0).under (max · 1) 0).freshE 1 x m μ = v.freshE 2 (x + n0) m μ ∧
    (((v.under (2 * ·) n0).under id 0).under (max · 1) 0).freshX 1 x m μ = v.freshX 2 (x + n0) m μ := by
  simp only [Gains.under, id, max_self, one_mul, mul_one, mul_zero, add_zero, and_self]
theorem search_own {M j : ℕ} (hj : j ≤ 4096 * (2 ^ 30 * (M + 2) + 2)) : ((j + 2 ^ 3 * (M + 2) : ℕ) : ℝ) ≤ own M := by
  exact_mod_cast (by simp only [own]; omega)

theorem againstClassical : AgainstClassical := fun G k M n A ok hs hn hA hM => by
  intro c b
  have hv := (Hop.tools.meets _ _ _ _ ByteMove.isOra).1 A n hA
  obtain ⟨hu, hs'⟩ := Byte.reduced_counts G k Win ok A _ M hv hM
  have C := (ManyKeys.security.2.1 G k 4096 ok (by norm_num) (by norm_num)).1 A _ M hv hM
  have x := sum_le (M := 2 ^ 30 * (M + 2)) hs.1 hs.2.1 (reduced (k := k) A) _ fun κ => (Byte.core_counted G.caps n (2 ^ 3 * (M + 2))
    (1024 * (2 ^ 30 * (M + 2) + 2)) _ _).trans (core_figure (C := G.caps) (show 8 * G.maxBatches ≤ 2 ^ 67 by have := hs.2.1; omega) hs.2.2.1
      (by have := hs.2.2.1; have := hs.2.2.2; show _ + (34 * (G.maxAttempts + _) + 74 + _ + _ + 0) ≤ _; omega) _ le_rfl)
  obtain ⟨o1, o2⟩ := calls_own M
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ calls M := Nat.cast_nonneg _
  have cp : 0 ≤ c := by positivity
  have K := KeyOnly.wins_of ok.1 (M := 2 ^ 30 * (M + 2)) hs.1 hs.2.1 hs.2.2.1 (by have := hs.2.2.2; omega) _ _ hu hs' (e := c / 2 ^ 512)
    (fun j hj => by
      rw [staged_search]; simp only [Gains.counted, Nat.cast_ofNat]
      have := search_own hj
      refine max_le (div_nonneg cp (pow_nonneg zero_le_two _)) ?_
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by simp only [c]; linarith) (by positivity))
    (fun j hj => by
      rw [(staged_fresh _ _ j G.maxAttempts _).1, (staged_fresh _ _ j G.maxAttempts _).2]
      have := KeyOnly.fresh_small (n := 2 * n + (j + 2 ^ 3 * (M + 2))) (by have := hs.2.2.2; omega) hs.2.2.1
      refine ⟨by simp only [Gains.counted]; unfold Chain.eCell; positivity, ?_, sqrt_nonneg _⟩
      simp only [Gains.counted]; exact_mod_cast this)
  have e := hashes_le (c := c) c0 (by simp only [c]; linarith) (c' := 2 * n + calls M) (by positivity) (by simp only [c]; linarith)
  have p1 := pairs_le (c := c) (x := 2 * n + calls M) (by positivity) (by simp only [c]; linarith)
  have p2 : ((((Gains.counted n).under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).collide 1 (1024 * (2 ^ 30 * (M + 2) + 2))
      (1 / 2 ^ 512) ≤ c ^ 2 / 2 / 2 ^ 512 := by
    rw [staged_collide]; simp only [Gains.counted, Nat.cast_ofNat]
    exact (le_max_right _ _).trans (pairs_le (by positivity) (by simp only [c]; linarith))
  have cc : (0 : ℝ) ≤ c ^ 2 / 2 / 2 ^ 512 := by positivity
  have two : 7 * c ^ 2 / 2 ^ 512 = 6 * c ^ 2 / 2 ^ 512 + c ^ 2 / 2 / 2 ^ 512 + c ^ 2 / 2 / 2 ^ 512 := by ring
  have fin (last) (z y : ℝ) (z0 : 0 ≤ z) (hy : y ≤ z + c ^ 2 / 2 / 2 ^ 512) (h : Close' (k := k) last (Gains.counted n) M A y) :
      (onBytes k last).chance A ≤ z + kemTerms' (k := k) last A + 5 * c / 2 ^ 256 + 7 * c ^ 2 / 2 ^ 512 := by
    unfold Close' Near at h
    simp only [Gains.counted, Nat.cast_ofNat, max_self, mul_zero, add_zero] at h
    have h' := h.trans (sqrt_le_sqrt (show _ ≤ z + kemTerms' (k := k) last A + 5 * c / 2 ^ 256 + 7 * c ^ 2 / 2 ^ 512 by rw [two]; linarith))
    exact (sqrt_le_sqrt_iff (add_nonneg (add_nonneg (add_nonneg z0 (kems_nonneg ..)) (by positivity)) (by positivity))).1 h'
  have L (all) := (linked G k Win (KeyOnly.stock all b) ok fun a _ _ => by cases a <;> rfl).1 A _ M hv hM
  cases b
  · exact ⟨fin _ _ _ (bound_nonneg ..) (add_le_add x p2) C.2, fun all =>
      fin _ _ _ (ko_nonneg _ _ (by positivity)) ((K all).2.trans (add_le_add le_rfl p2)) (L all)⟩
  · exact ⟨fin _ _ _ (bound_nonneg ..) (x.trans (le_add_of_nonneg_right cc)) C.1, fun all =>
      fin _ _ _ (ko_nonneg _ _ (by positivity)) ((K all).1.trans (le_add_of_nonneg_right cc)) (L all)⟩

theorem againstQuantum : AgainstQuantum := fun G k M n d h A ok hs hn hA hM => by
  intro c x₀ b
  have hv := Mix.claim _ _ _ _ _ A n d h hA
  obtain ⟨hu, hs'⟩ := Byte.reduced_counts G k Win ok A.shadow _ M hv hM
  have C := (ManyKeys.security.2.1 G k 4096 ok (by norm_num) (by norm_num)).1 A.shadow (Mix.mixed n d h) M hv hM
  have x := sum_le (M := 2 ^ 30 * (M + 2)) hs.1 hs.2.1 (reduced (k := k) A.shadow) _ fun κ => (core_mixed G.caps n d h (2 ^ 3 * (M + 2))
    (1024 * (2 ^ 30 * (M + 2) + 2)) _ _).trans_le (core_figure (C := G.caps) (show 8 * G.maxBatches ≤ 2 ^ 67 by have := hs.2.1; omega) hs.2.2.1
      (by have := hs.2.2.1; have := hs.2.2.2; show _ + (34 * (G.maxAttempts + _) + 74 + _ + _ + _) ≤ _; omega) _ le_rfl)
  obtain ⟨o1, o2⟩ := calls_own M
  have n0 : (0 : ℝ) ≤ 3 * n := by positivity
  have c0 : (0 : ℝ) ≤ calls M := Nat.cast_nonneg _
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have cp : 0 ≤ c := by positivity
  have K := KeyOnly.wins_of ok.1 (M := 2 ^ 30 * (M + 2)) hs.1 hs.2.1 hs.2.2.1 (by have := hs.2.2.2; omega) _ _ hu hs'
    (e := (√(c / 2 ^ 512) + 2 * √(2 * d * n / 2 ^ 512)) ^ 2)
    (fun j hj => by
      rw [staged_search]; simp only [Mix.mixed, Gains.quantum, Nat.cast_ofNat]
      have := search_own hj
      refine max_le (sq_nonneg _) ?_
      rw [mul_one_div, mul_one_div]
      gcongr
      simp only [c]; linarith)
    (fun j hj => by
      rw [(staged_fresh _ _ j G.maxAttempts _).1, (staged_fresh _ _ j G.maxAttempts _).2]
      have := KeyOnly.fresh_small (n := 2 * n + (j + 2 ^ 3 * (M + 2) + 2 * h)) (by have := hs.2.2.2; omega) hs.2.2.1
      refine ⟨by simp only [Mix.mixed, Gains.quantum]; unfold Chain.eCell; positivity, ?_, le_rfl⟩
      simp only [Mix.mixed, Gains.quantum]; exact_mod_cast this)
  have e := hashes_le (c := c) c0 (by simp only [c]; linarith) (c' := calls M + 2 * h) (by positivity) (by simp only [c]; linarith)
  have p1 := price_mono (b := 3 * d) (c := c) (x := calls M + 2 * h) n0 (by positivity) (by simp only [c]; linarith)
  have p2 : ((((Mix.mixed n d h).under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).collide 1 (1024 * (2 ^ 30 * (M + 2) + 2))
      (1 / 2 ^ 512) ≤ Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512) := by
    rw [staged_collide]; simp only [Mix.mixed, Nat.cast_ofNat, show max (2 * 2 - 1 : ℝ) 0 = 3 by norm_num]
    exact price_mono n0 (by positivity) (by simp only [c]; linarith)
  have pc := price_nonneg (b := 3 * d) (x := c) n0 cp
  have p0 := price_nonneg (b := 3 * d) (x := calls M + 2 * h) n0 (by positivity)
  have fin (last) (z y : ℝ) (hy : y ≤ z + Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512))
      (hc : Close' (k := k) last (Mix.mixed n d h) M A.shadow y) : (onBytes k last).chance A.shadow ≤
      (x₀ + √(z + kemTerms' (k := k) last A.shadow + 5 * c / 2 ^ 256 + 6 * c ^ 2 / 2 ^ 512 +
        2 * Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512))) ^ 2 := by
    unfold Close' at hc
    simp only [Mix.mixed, Gains.quantum, Nat.cast_ofNat, show max (2 * 2 - 1 : ℝ) 0 = 3 by norm_num] at hc
    rw [max_eq_right p0] at hc
    have hx : max 0 (2 * √(2 * d * n * (2 / 2 ^ 256 : ℝ))) + 3 * max 0 (2 * √(2 * d * n * ((calls M : ℝ) / 2 ^ 512))) ≤ x₀ := by
      rw [max_eq_right (by positivity), max_eq_right (by positivity),
        show (2 * d * n * (2 / 2 ^ 256) : ℝ) = 2 ^ 2 * (d * n / 2 ^ 256) by ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
      have : √(2 * d * n * ((calls M : ℝ) / 2 ^ 512)) ≤ √(2 * d * n * own M / 2 ^ 512) := by
        rw [mul_div_assoc]; gcongr
      simp only [x₀]; linarith
    have := near_final (B₁ := z + 5 * c / 2 ^ 256 + 6 * c ^ 2 / 2 ^ 512)
      (B₂ := 2 * Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512)) hc (Byte.chance_nonneg _ _) hx (by linarith) le_rfl
    refine this.trans_eq ?_
    congr 3; ring
  have L (all) := (linked G k Win (KeyOnly.stock all b) ok fun a _ _ => by cases a <;> rfl).1 A.shadow _ M hv hM
  cases b
  · exact ⟨fin _ _ _ (add_le_add x p2) C.2, fun all => fin _ _ _ ((K all).2.trans (add_le_add le_rfl p2)) (L all)⟩
  · exact ⟨fin _ _ _ (x.trans (le_add_of_nonneg_right pc)) C.1, fun all => fin _ _ _ ((K all).1.trans (le_add_of_nonneg_right pc)) (L all)⟩
end MoulinHelped.CleanOnBytes
