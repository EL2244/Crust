import WitnessStatements
/-! Runs over GF(2¹²⁸) that meet all the hypotheses of Theorems 13 and 14 at once. -/
open Finset Classical Matrix Module MvPolynomial LowDegreeOracle QueryPcd CurveInstance
noncomputable section
namespace QueryPcdResults
/-- The reflection about the uniform state. It sends a basis state to a superposition of all of them. -/
def spread (X : Type) [Fintype X] : Matrix X X ℂ := fun a b => 2 / Fintype.card X - if a = b then 1 else 0
theorem spread_unitary (X : Type) [Fintype X] [Nonempty X] : (spread X)ᴴ * spread X = 1 := by
  have c : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  ext a b
  simp only [mul_apply, conjTranspose_apply, spread, star_sub, star_div₀, star_ofNat, star_natCast, apply_ite star, star_one, star_zero,
    sub_mul, mul_sub, sum_sub_distrib, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, sum_ite_eq', mem_univ, if_true, sum_const,
    card_univ, nsmul_eq_mul, one_apply]
  by_cases h : a = b
  · simp only [h, if_true]; field_simp; ring
  · simp only [h, Ne.symm h, if_false]; field_simp; ring
abbrev K128 : Type := GaloisField 2 128
instance : Fintype K128 := Fintype.ofFinite _
theorem card128 : Fintype.card K128 = 2 ^ 128 := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 128 (by norm_num)
/-- The one-curve protocol over GF(2¹²⁸). -/
abbrev curve128 := curveSys (par card128).some
/-- The hypotheses of Theorems 13 and 14 on the scheme, with η = 2⁻²⁵⁶ and n = 2⁴⁰. -/
theorem curve128_sizes : curve128.Z.O.u = 2723842 ∧ curve128.Z.O.u' ≤ curve128.Z.Lc.B' ∧ curve128.Z.Eta (1 / 2 ^ 256) ∧
    (0 ≤ curve128.Z.O.δ ∧ curve128.Z.O.δ ≤ 1 / 2 ^ 256) ∧ (∀ d, P ((id : Dig K128 → _) · = d) ≤ 1 / 2 ^ 256) ∧
    (2 ^ 40 + (2 * curve128.Z.O.u + 1) : ℕ) * (1 / 2 ^ 256 : ℝ) ≤ 1 / 1000 := by
  have u : curve128.Z.O.u = 2723842 := by show 2 * (2048 * (g _).e + 1) = _; rw [ge]
  have u' : curve128.Z.O.u' = 2723842 := u
  have d : curve128.Z.O.δ = 1 / (2 ^ 128) ^ 8 := by
    show 1 / (Fintype.card K128 : ℝ) ^ Fintype.card (Fin 8) = _
    rw [card128, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact ⟨u, by rw [u']; show _ ≤ 2 ^ (23 + 1) - 2; norm_num, fun d r => by rw [← cardDig card128]; exact eta d r,
    by rw [d]; exact ⟨by positivity, by norm_num⟩, fun d => by rw [← cardDig card128]; exact nonce d, by rw [u]; norm_num⟩
theorem curve_eps {K : Type} [Field K] [Fintype K] (A : Par K) (hK : Fintype.card K = 2 ^ 128) :
    (curveSys A).Z.O.ε ≤ 5447680 / 2 ^ 128 := by
  show max (0:ℝ) (max (((2:ℕ):ℝ) * (((8 - 1 : ℕ):ℝ) * (1 / Fintype.card K)))
    (((2:ℕ):ℝ) * ((2:ℕ):ℝ) * (((2048 * (g A).e : ℕ):ℝ) * (1 / Fintype.card K)))) ≤ _
  rw [ge, hK]; norm_num
/-- The bound is at most 2⁻²⁰ at n = 2⁴⁰ and these counts. -/
theorem bound_small {u u' N k : ℕ} {t ε : ℝ} (t0 : 0 ≤ t) (a : u ≤ 2723842) (b : u' ≤ 2723842) (c : N ≤ 2 ^ 30) (d : k ≤ 2 ^ 40)
    (e : t ≤ 2 ^ 40) (f : ε ≤ 5447680 / 2 ^ 128) : bound 2 u u' (2 ^ 40) N k t ε (1 / 2 ^ 256) ≤ 1 / 2 ^ 20 :=
  (bound_mono (by positivity) t0 a b c d e f).trans curve_num
/-- A last call, and a fixed claim with a child that its answers under one oracle make the verifier accept. -/
theorem curve128_last : ∃ J T k f, k.1.2.2 = 1 ∧ curve128.Accepted J T (curve128.tbl f J T) k ∧
    (∀ o, curve128.π.weight curve128.cl o J T ≤ 560595) ∧ #J + #T ≤ 560594 := by
  obtain ⟨J, T, k, a, b, c, d⟩ := curve_accepts (par card128).some 0 0
  refine ⟨J, T, k, 0, c, d, fun o => ((weight_form (M := Unit) curve128 (.inr 0, 0, 0, 0) 0).2.2.1 o J T).trans ?_, by omega⟩
  show 2 * _ + _ ≤ _
  omega
theorem dec_fin : (fun a b => propDecidable (a = b) : DecidableEq (Fin 1312)) = instDecidableEqFin 1312 := Subsingleton.elim _ _
/-- Theorem 13 on a run with a query in superposition over all points, a simulated proof and that last call. -/
theorem extraction_total_run : ∃ (M : Type) (_ : Fintype M) (log v J T k f : _),
    Run curve128.π curve128.cl curve128.out ∅ (curve128.ok (κ := 3) id) M log 5 √2 1 v ∧
    k.1.2.2 = 1 ∧ curve128.Accepted J T (curve128.tbl f J T) k ∧
    (∀ m, curve128.π.weight curve128.cl (curve128.out (log m)) J T ≤ 560595) ∧
    curve128.risk log (fun _ => J) (fun _ => T) (fun _ => [k]) (2 ^ 40) v ≤
      bound 2 curve128.Z.O.u curve128.Z.O.u' (2 ^ 40) 1 560595 (√2 + √(560595 : ℕ)) curve128.Z.O.ε (1 / 2 ^ 256) ∧
    bound 2 curve128.Z.O.u curve128.Z.O.u' (2 ^ 40) 1 560595 (√2 + √(560595 : ℕ)) curve128.Z.O.ε (1 / 2 ^ 256) ≤ 1 / 2 ^ 20 ∧
    curve128.risk log (fun _ => J) (fun _ => T) (fun _ => [k]) (2 ^ 40) v ≤ 1 / 2 ^ 20 := by
  obtain ⟨J, T, k, f, a, b, c, -⟩ := curve128_last
  obtain ⟨u, h1, h2, h3, h4, h5⟩ := curve128_sizes
  obtain ⟨M, _, log, v, r⟩ : ∃ (M : Type) (_ : Fintype M) (log v : _),
      Run curve128.π curve128.cl curve128.out ∅ (curve128.ok (κ := 3) id) M log 5 √2 1 v := by
    have r := curve_run (par card128).some _ (by convert spread_unitary (Pt K128 × Y K128 × Unit))
    rw [show (0 + √(0 : ℕ) + √(2 : ℕ) : ℝ) = √2 by simp] at r
    exact ⟨_, _, _, _, r⟩
  have s : √2 + √(560595 : ℕ) ≤ 2 ^ 40 :=
    (add_le_add (rt (y := 2) (by norm_num) (by norm_num)) (rt (y := 1000) (by norm_num) (by norm_num))).trans (by norm_num)
  have key := fun r => extraction_total (D := 2048) (δ := 127) (δ' := 23) (n0 := 2 ^ 125) (κ := 3) (j := 5) (t := √2) (N' := 1) (k0 := 560595)
    (n := 2 ^ 40) (log := log) (v := v) (by simp) _ curve128 rfl id r (fun _ => J) (fun _ => T) (fun _ => [k]) (fun _ => c _) (by omega) (by rw [u]; omega) h1 h2 h3 h4 h5
  rw [dec_fin] at key
  exact ⟨_, _, _, _, J, T, k, f, r, a, b, fun _ => c _, key r,
    bound_small (by positivity) u.le u.le (by norm_num) (by norm_num) s (curve_eps _ card128),
    curve_extraction _ card128 r _ _ _ (fun _ => c _) (by norm_num) s (by norm_num)⟩
/-- Theorem 14 on a run with that query, a call on one cube point, a simulated proof and that last call. The unitary step counts in t. -/
theorem calls_total_run : ∃ (M : Type) (_ : Fintype M) (μ v J T k f : _),
    CallRun curve128.π curve128.cl curve128.out ∅ (curve128.ok (κ := 3) id) M μ 6 √2 1 2 2 1 v ∧ (∀ m, #(μ.S m) = 1) ∧
    k.1.2.2 = 1 ∧ curve128.Accepted J T (curve128.tbl f J T) k ∧
    (∀ m, curve128.π.weight curve128.cl (curve128.out (μ.log m)) J T ≤ 560595 ∧ #J + #T ≤ 560594) ∧
    curve128.risk μ.log (fun _ => J) (fun _ => T) (fun _ => [k]) (2 ^ 40) v ≤
      bound 2 curve128.Z.O.u curve128.Z.O.u' (2 ^ 40) 1 560595
        (√2 + √((2 : ℕ) * (2 : ℕ)) / 2 + √(1 + 560594 : ℕ) / 2 + √(2 ^ 40 : ℕ)) curve128.Z.O.ε (1 / 2 ^ 256) ∧
    bound 2 curve128.Z.O.u curve128.Z.O.u' (2 ^ 40) 1 560595
      (√2 + √((2 : ℕ) * (2 : ℕ)) / 2 + √(1 + 560594 : ℕ) / 2 + √(2 ^ 40 : ℕ)) curve128.Z.O.ε (1 / 2 ^ 256) ≤ 1 / 2 ^ 20 ∧
    curve128.risk μ.log (fun _ => J) (fun _ => T) (fun _ => [k]) (2 ^ 60) v ≤ 1 / 2 ^ 20 := by
  obtain ⟨J, T, k, f, a, b, c, c'⟩ := curve128_last
  obtain ⟨u, h1, h2, h3, h4, h5⟩ := curve128_sizes
  have r0 := CallRun.query (π := proto K128) (cl := curve128.cl) (out := curve128.out) (l0 := ∅) (ok := curve128.ok (κ := 3) id)
    (μ' := ⟨fun _ => ∅, fun _ => ∅, fun _ => ∅⟩) (fun _ => spread (Pt K128 × Y K128 × Unit)) (J := fun _ => ∅) (S := fun _ => ∅)
    (J' := fun _ => ∅) (S' := fun _ => ∅) 0 0 (.start (0, 0, ())) ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
    (fun _ => by convert spread_unitary (Pt K128 × Y K128 × Unit)) (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩) (fun _ => by simp [Pic.weight])
    fun _ => by simp
  have r1 := curve_query _ r0 fun _ _ _ _ => ⟨rfl, rfl, rfl⟩
  have r2 := copying_call curve128 (k := 1) (p := 1) r1 (fun _ => ∅) (fun _ => {fun _ => true}) fun m =>
    ⟨((weight_form (M := Unit) curve128 (.inr 0, 0, 0, 0) 0).2.2.1 _ _ _).trans (by simp), by simp⟩
  rw [show (0 + √(0 : ℕ) + √(2 : ℕ) : ℝ) = √2 by simp] at r2
  obtain ⟨M, _, μ, v, r3, one⟩ : ∃ (M : Type) (_ : Fintype M) (μ v : _),
      CallRun curve128.π curve128.cl curve128.out ∅ (curve128.ok (κ := 3) id) M μ 3 √2 0 2 2 1 v ∧ ∀ m, #(μ.S m) = 1 :=
    ⟨_, _, _, _, r2, fun _ => by simp⟩
  obtain ⟨M, _, μ, v, r, one⟩ : ∃ (M : Type) (_ : Fintype M) (μ v : _),
      CallRun curve128.π curve128.cl curve128.out ∅ (curve128.ok (κ := 3) id) M μ 6 √2 1 2 2 1 v ∧ ∀ m, #(μ.S m) = 1 :=
    ⟨_, _, _, _, r3.sim (fun m => (curveAsk (par card128).some 0 0 0).req id (μ.log m)) 3 fun _ => ⟨_, rfl, le_rfl⟩, fun _ => one _⟩
  have s : √2 + √((2 : ℕ) * (2 : ℕ)) / 2 ≤ 2 ^ 40 :=
    (add_le_add (rt (y := 2) (by norm_num) (by norm_num))
      (div_le_div_of_nonneg_right (rt (y := 2) (by norm_num) (by norm_num)) zero_le_two)).trans (by norm_num)
  have s' : √2 + √((2 : ℕ) * (2 : ℕ)) / 2 + √(1 + 560594 : ℕ) / 2 + √(2 ^ 40 : ℕ) ≤ 2 ^ 40 :=
    (add_le_add (add_le_add (add_le_add (rt (y := 2) (by norm_num) (by norm_num))
      (div_le_div_of_nonneg_right (rt (y := 2) (by norm_num) (by norm_num)) zero_le_two))
      (div_le_div_of_nonneg_right (rt (y := 1000) (by norm_num) (by norm_num)) zero_le_two))
      (rt (y := 2 ^ 20) (by norm_num) (by norm_num))).trans (by norm_num)
  have key := fun r => calls_total (D := 2048) (δ := 127) (δ' := 23) (δ'' := 85) (n0 := 2 ^ 125) (κ := 3) (j := 6) (tq := √2) (N' := 1) (t := 2)
    (n' := 2) (T' := 1) (k0 := 560595) (p := 560594) (μ := μ) (v := v) (by simp) _ curve128 rfl id r (fun _ => J) (fun _ => T) (fun _ => [k])
    (fun _ => ⟨c _, c'⟩) (by omega) (by omega) (by rw [u]; omega) h1 h2 h3 h4 h5
  rw [dec_fin] at key
  exact ⟨_, _, _, _, J, T, k, f, r, one, a, b, fun _ => ⟨c _, c'⟩, key r,
    bound_small (by positivity) u.le u.le (by norm_num) (by norm_num) s' (curve_eps _ card128),
    curve_calls _ card128 r _ _ _ (fun _ => ⟨c _, c'⟩) (by norm_num) (by norm_num) s (by norm_num)⟩
set_option exponentiation.threshold 1312 in
theorem toy_bits : Nonempty (TW (Fin 2 → K128) ↪ (Fin 1312 → Bool)) :=
  Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card128, Fintype.card_bool, ← pow_mul, ← pow_add]
    refine (Nat.mul_le_mul_right _ (by norm_num : 3 ≤ 2 ^ 2)).trans ?_
    exact (pow_add 2 2 _).ge.trans (Nat.pow_le_pow_right two_pos (by omega)))
theorem toy_digest (d : Fin 2 → K128) : P (id · = d) ≤ 1 / 2 ^ 256 := by rw [← cardDig card128]; exact nonce d
/-- The toy with a gate in App, at individual degree 5, with answers of two words as digests. -/
abbrev toy128 := toySys (picInd K128 (Fin 1312) (Fin 2) (d := 5) (by omega) (2 ^ 40)) id (fun _ => ())
  (locIndiv toy_bits.some toy_bits.some.injective (by omega) 0 0) toy_bits.some (link_ind _ _ _ _ _ _ _ _) _ toy_digest
/-- The toy has no probes and round error 0, so its bound at n = 5 does not depend on t. -/
theorem toy_small {ι : ℕ} (t : ℝ) : bound ι 0 0 5 0 3 t 0 (1 / 2 ^ 256) ≤ 1 / 2 ^ 200 := by
  have := bound_le (ι := ι) (u := 0) (u' := 0) (n := 5) (N := 0) (k := 3) (t := 0) (ε := 0) (η := 1 / 2 ^ 256) (a := 1) (b := 0)
    (c := 1 / 2 ^ 120) (d := 1 / 2 ^ 120) (e := 1) (s := 1 / 2 ^ 100) le_rfl (by positivity) (rt (by norm_num) (by norm_num)) (by simp)
    (rt (by positivity) (by norm_num)) (rt (by positivity) (by norm_num)) (rt (by norm_num) (by norm_num)) (by norm_num)
  refine le_trans (le_of_eq ?_) (this.trans (by norm_num))
  simp only [bound, kappa, Real.sqrt_zero, mul_zero]
/-- Theorems 13 and 14 at individual degree, on a run whose claim has a child and is accepted for certain. -/
theorem individual_run : ∃ (M : Type) (_ : Fintype M) (v T : _) (k : _ → Kid _ _ _ _ _),
    Run toy128.π toy128.cl toy128.out ∅ (toy128.ok (κ := 0) id) M (fun _ => ∅) 2 2 0 v ∧ (∀ m, (k m).1.1 = 2) ∧
    nn (cut (fun x => toy128.Accepted ∅ (T x.2.2.1) x.2.2.2 (k x.2.2)) (toy128.final (fun _ => ∅) (fun _ => ∅) T v)) = 1 ∧
    toy128.risk (fun _ => ∅) (fun _ => ∅) T (fun m => [k m]) 5 v ≤ bound 1 0 0 5 0 3 (2 + √(3 : ℕ)) 0 (1 / 2 ^ 256) ∧
    ∃ t n', CallRun toy128.π toy128.cl toy128.out ∅ (toy128.ok (κ := 0) id) M ⟨fun _ => ∅, fun _ => ∅, fun _ => ∅⟩ 2 2 0 t n' 0 v ∧
      toy128.risk (fun _ => ∅) (fun _ => ∅) T (fun m => [k m]) 5 v ≤
        bound 1 0 0 5 0 3 (2 + √(t * n') / 2 + √(0 + 3 : ℕ) / 2 + √(5 : ℕ)) 0 (1 / 2 ^ 256) ∧
      ∀ s, bound 1 0 0 5 0 3 s 0 (1 / 2 ^ 256) ≤ 1 / 2 ^ 200 := by
  obtain ⟨M, _, χ, T, k, r, w, a, b⟩ := toy_run toy128.π id (fun _ => ()) _ _ (link_ind _ _ _ toy_bits.some (Nat.le_succ 4) _ 0 0) _ toy_digest 0
  have r := r.run (l0 := ∅) (toy128.ok (κ := 0) id)
  obtain ⟨t, n', -, c⟩ := runs_call r
  have e : toy128.Z.Eta (1 / 2 ^ 256) := fun d _ => by
    simp only [show ∀ y r, (toy128.Z.O.kap y = r) = True from fun _ _ => eq_true rfl, true_and, P_true, mul_one]
    exact toy_digest d
  have rows : 0 ≤ toy128.Z.O.δ ∧ toy128.Z.O.δ ≤ 1 / 2 ^ 256 := ⟨show (0 : ℝ) ≤ 1 / 2 ^ 256 by positivity, le_rfl⟩
  have u : toy128.Z.O.u = 0 := rfl
  have k1 := fun r => extraction_individual (n0 := 2 ^ 40) (κ := 0) (j := 2) (t := 2) (N' := 0) (n := 5) (log := fun _ => ∅)
    (v := toy128.π.plain χ) (d := 5) (Nat.le_succ 4) toy128 rfl id r (fun _ => ∅) T (fun m => [k m]) (fun m => (w m).1) le_rfl (by rw [u]; norm_num) le_rfl e rows
    toy_digest (by rw [u]; norm_num)
  have k2 := fun r => calls_individual (n0 := 2 ^ 40) (κ := 0) (j := 2) (tq := 2) (N' := 0) (n := 5) (t := t) (n' := n') (T' := 0)
    (μ := ⟨fun _ => ∅, fun _ => ∅, fun _ => ∅⟩) (v := toy128.π.plain χ) le_rfl toy128 rfl id r (fun _ => ∅) T (fun m => [k m])
    (fun m => ⟨(w m).1, (zero_add _).trans_le (w m).2⟩) le_rfl (by rw [u]; norm_num) le_rfl e rows
    toy_digest (by rw [u]; norm_num)
  rw [dec_fin] at k1 k2
  exact ⟨M, _, _, T, k, r, a, (nn_inst _).trans b, k1 r, t, n', c, k2 c, toy_small⟩
/-- The same toy at total degree 2,048. -/
abbrev toyTot := toySys (picTot K128 (Fin 1312) (Fin 2) (D := 2048) (δ := 127) (δ' := 23) (n0 := 2 ^ 125) (by simp) (by norm_num)) id
  (fun _ => ()) (locTotal (D := 2048) (dl := 127) (dl' := 23) toy_bits.some toy_bits.some.injective (by simp)) toy_bits.some
  (link_tot _ _ _ _ _ _ _) _ toy_digest
/-- Theorems 13 and 14 at total degree, on a run whose claim has a child and is accepted for certain. -/
theorem total_run : ∃ (M : Type) (_ : Fintype M) (v T : _) (k : _ → Kid _ _ _ _ _),
    Run toyTot.π toyTot.cl toyTot.out ∅ (toyTot.ok (κ := 0) id) M (fun _ => ∅) 2 2 0 v ∧ (∀ m, (k m).1.1 = 2) ∧
    nn (cut (fun x => toyTot.Accepted ∅ (T x.2.2.1) x.2.2.2 (k x.2.2)) (toyTot.final (fun _ => ∅) (fun _ => ∅) T v)) = 1 ∧
    toyTot.risk (fun _ => ∅) (fun _ => ∅) T (fun m => [k m]) 5 v ≤ bound 2 0 0 5 0 3 (2 + √(3 : ℕ)) 0 (1 / 2 ^ 256) ∧
    ∃ t n', CallRun toyTot.π toyTot.cl toyTot.out ∅ (toyTot.ok (κ := 0) id) M ⟨fun _ => ∅, fun _ => ∅, fun _ => ∅⟩ 2 2 0 t n' 0 v ∧
      toyTot.risk (fun _ => ∅) (fun _ => ∅) T (fun m => [k m]) 5 v ≤
        bound 2 0 0 5 0 3 (2 + √(t * n') / 2 + √(0 + 3 : ℕ) / 2 + √(5 : ℕ)) 0 (1 / 2 ^ 256) ∧
      ∀ s, bound 2 0 0 5 0 3 s 0 (1 / 2 ^ 256) ≤ 1 / 2 ^ 200 := by
  obtain ⟨M, _, χ, T, k, r, w, a, b⟩ := toy_run toyTot.π id (fun _ => ()) _ _
    (link_tot (D := 2048) (dl := 127) (δ := 127) (δ' := 23) (n0 := 2 ^ 125) _ _ _ toy_bits.some (by simp) (by norm_num) (by simp)) _ toy_digest 0
  have r := r.run (l0 := ∅) (toyTot.ok (κ := 0) id)
  obtain ⟨t, n', -, c⟩ := runs_call r
  have e : toyTot.Z.Eta (1 / 2 ^ 256) := fun d _ => by
    simp only [show ∀ y r, (toyTot.Z.O.kap y = r) = True from fun _ _ => eq_true rfl, true_and, P_true, mul_one]
    exact toy_digest d
  have rows : 0 ≤ toyTot.Z.O.δ ∧ toyTot.Z.O.δ ≤ 1 / 2 ^ 256 := ⟨show (0 : ℝ) ≤ 1 / 2 ^ 256 by positivity, le_rfl⟩
  have u : toyTot.Z.O.u = 0 := rfl
  have k1 := fun r => extraction_total (D := 2048) (δ := 127) (δ' := 23) (n0 := 2 ^ 125) (κ := 0) (j := 2) (t := 2) (N' := 0) (n := 5)
    (log := fun _ => ∅) (v := toyTot.π.plain χ) (by simp) (by norm_num) toyTot rfl id r (fun _ => ∅) T (fun m => [k m]) (fun m => (w m).1) le_rfl (by rw [u]; norm_num)
    (Nat.zero_le _) e rows toy_digest (by rw [u]; norm_num)
  have k2 := fun r => calls_total (D := 2048) (δ := 127) (δ' := 23) (δ'' := 85) (n0 := 2 ^ 125) (κ := 0) (j := 2) (tq := 2) (N' := 0)
    (n := 5) (t := t) (n' := n') (T' := 0) (p := 3) (μ := ⟨fun _ => ∅, fun _ => ∅, fun _ => ∅⟩)
    (v := toyTot.π.plain χ) (by simp) (by norm_num) toyTot rfl id r (fun _ => ∅) T (fun m => [k m])
    (fun m => ⟨(w m).1, (zero_add _).trans_le (w m).2⟩) le_rfl (by norm_num) (by rw [u]; norm_num) (Nat.zero_le _) e rows
    toy_digest (by rw [u]; norm_num)
  rw [dec_fin] at k1 k2
  exact ⟨M, _, _, T, k, r, a, (nn_inst _).trans b, k1 r, t, n', c, k2 c, toy_small⟩
end QueryPcdResults
#print axioms QueryPcdResults.extraction_total_run
#print axioms QueryPcdResults.calls_total_run
#print axioms QueryPcdResults.individual_run
#print axioms QueryPcdResults.total_run
