import Graupel.Proof.NoiseMoveDown
import Graupel.Proof.NoiseMoveKey
import Graupel.Proof.NoiseMoveRound
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Noise.Moves
open Classical Finset Graupel.Proof.Rows

theorem coprime_apart {l s p : ℕ} {qs : List ℕ} (hp : p ∈ primes l s) (sub : ∀ q ∈ qs, q ∈ primes l s) (ne : ∀ q ∈ qs, p ≠ q) :
    IsCoprime (p : RingSk) ((qs.prod : ℕ) : RingSk) :=
  (Nat.coprime_list_prod_right_iff.2 fun q hq => (Nat.coprime_primes (primes_prime hp) (primes_prime (sub q hq))).2 (ne q hq)).cast
theorem sum_getD_le (L : List ℕ) {d : ℕ} (hd : d ≤ L.length) : ∑ g : Fin d, L.getD g 1 ≤ L.sum := by
  have (e : ℕ) (he : e ≤ L.length) : ∑ g ∈ range e, L.getD g 1 = (L.take e).sum := by
    induction e with
    | zero => simp
    | succ e ih => rw [sum_range_succ, ih (by omega), List.sum_take_succ L e (by omega), List.getD_eq_getElem _ _ (by omega)]
  rw [Fin.sum_univ_eq_sum_range (L.getD · 1), this d hd]
  exact (List.take_sublist d L).sum_le_sum (by simp)
theorem modulus_eq (n : Name) (l : ℕ) (g : Fin n.rows.length) :
    (n.moduli l).getD g 1 = (n.rows[g].digit.filter (· ∈ chainPrimes.take l)).prod := by
  rw [Name.moduli, List.getD_eq_getElem _ _ (by simp), List.getElem_map]; rfl
theorem modulus_mem {n : Name} {l p : ℕ} {g : Fin n.rows.length} :
    p ∈ n.rows[g].digit.filter (· ∈ chainPrimes.take l) ↔ p ∈ n.rows[g].digit ∧ p ∈ chainPrimes.take l := by simp
theorem modulus_pos (n : Name) (l : ℕ) (g : Fin n.rows.length) : 0 < (n.moduli l).getD g 1 :=
  modulus_eq n l g ▸ prod_pos (s := 0) fun _ hp => low_mem (modulus_mem.1 hp).2
theorem modulus_dvd {n : Name} {l : ℕ} {g : Fin n.rows.length} {y : RingSk} :
    (((n.moduli l).getD g 1 : ℕ) : RingSk) ∣ y ↔ ∀ p ∈ n.rows[g].digit, p ∈ chainPrimes.take l → (p : RingSk) ∣ y := by
  rw [modulus_eq, Rows.prod_dvd_iff _ _ (((shaped n).2.2.2.2.2 g).1.filter _) fun p hp =>
    primes_prime (s := 0) (low_mem (modulus_mem.1 hp).2)]
  simp only [modulus_mem, and_imp]
theorem specials_drop (s : ℕ) : ((specials s).drop s).prod = 1 := by
  rw [specials, List.drop_eq_nil_of_le (List.length_take_le ..), List.prod_nil]
theorem specials_pos (s : ℕ) : 0 < (specials s).prod := prod_pos (l := 0) fun _ hp => List.mem_append_right _ hp
theorem quotient_norm {P : ℕ} (pos : 0 < P) {x y N : RingSk} (e : x - y = P * N) {σ : Emb} {a b : ℝ} (hx : ‖σ x‖ ≤ a)
    (hy : ‖σ y‖ ≤ b * P) : ‖σ N‖ ≤ a / P + b := by
  have p : (0 : ℝ) < P := Nat.cast_pos.2 pos
  have := norm_sub_le (σ x) (σ y)
  rw [← map_sub, e, map_mul, map_natCast, norm_mul, Complex.norm_natCast] at this
  rw [div_add' _ _ _ p.ne', le_div_iff₀ p]
  linarith
theorem applies_phase (spread : Spread) {G : Ground} {h : Hidden} {n : Name} {l : ℕ} {c c' : RingSk × RingSk}
    (own : ∀ σ : Emb, ‖σ h.S‖ ≤ smax) (rows : Holds G h n) (main : n.sub = false) (a : Applies G n l c c') {F : ℝ} (pos : 0 ≤ F)
    (digit : ∀ (x : RingSk) (q : ℕ), 0 < q → Rounded x q → (q : RingSk) ∣ x - n.map c.2 → ∀ σ : Emb, ‖σ x‖ ≤ F * q) :
    ∃ N, Cong (chainPrimes.take l) (h.phase false c') (n.map c.1 + n.map c.2 * n.payload h.S + N) ∧ ∀ σ : Emb,
      ‖σ N‖ ≤ F * ((n.moduli l).sum * (one * n.err) / (specials n.shape.2.2.1).prod) + 14006991 := by
  obtain ⟨d, D, r, cuts, rd, r1, r2, near, div⟩ := a
  choose E small row using rows
  have ⟨hl, _, hd, _, cls⟩ := cuts
  have ph := gathered_rows cuts hd row (n.map c.1, 0)
  rw [main, phase_left] at ph
  have nd := List.nodup_append.1 (primes_nodup (hl.trans (shaped n).1) n.shape.2.2.1)
  obtain ⟨N, hN⟩ : (((specials n.shape.2.2.1).prod : ℕ) : RingSk) ∣ ∑ g, D g * E (g.castLE hd) - h.phase false r :=
    (Rows.prod_dvd_iff _ _ nd.2.1 fun p hp => primes_prime (l := l) (List.mem_append_right _ hp)).2 fun p hp => by
      convert dvd_sub (dvd_sub (phase_cong h false near p hp) (ph p (List.mem_append_right _ hp)))
        ((special_dvd hp).mul_right (n.map c.1 + n.map c.2 * n.payload h.S)) using 1
      ring
  refine ⟨N, fun p hp => (coprime_apart (low_mem hp) (fun q hq => List.mem_append_right _ hq) (nd.2.2 p hp)).dvd_of_dvd_mul_left ?_,
    fun σ => ?_⟩
  · have a := phase_cong h false div p (low_mem hp)
    rw [phase_nsmul, phase_sub] at a
    convert dvd_add a (ph p (low_mem hp)) using 1
    linear_combination hN
  · rw [← mul_div_assoc]
    refine quotient_norm (specials_pos _) hN ?_ (rounded_phase spread own r1 r2 σ)
    have each (g : Fin d) : ‖σ (D g * E (g.castLE hd))‖ ≤ F * ((n.moduli l).getD g 1 : ℕ) * (one * n.err) := by
      rw [map_mul, norm_mul]
      refine mul_le_mul (digit _ _ (modulus_pos n l (g.castLE hd)) (rd g) (modulus_dvd (g := g.castLE hd).2 fun p hp low => ?_) σ)
        (small _ σ) (norm_nonneg _) (by positivity)
      simpa only [specials_drop, Nat.cast_one, one_mul] using cls g p hp low
    rw [map_sum]
    refine (norm_sum_le_of_le _ fun g _ => each g).trans ?_
    rw [← sum_mul, ← mul_sum, ← Nat.cast_sum, mul_assoc]
    have := err_pos n
    gcongr
    exact sum_getD_le _ (by rwa [Name.moduli, List.length_map])
end Graupel.Proof.Noise.Moves
