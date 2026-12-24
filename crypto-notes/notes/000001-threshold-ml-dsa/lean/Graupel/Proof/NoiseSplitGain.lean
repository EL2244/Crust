import Graupel.Proof.NoiseSplitWide
noncomputable section
namespace Graupel.Proof.Noise.Walk
open Finset Graupel.Proof.Rows

def Laid (n : Name) : Prop := let s := n.shape.2.2.1
  (∀ r ∈ n.rows, r.specials = specials s ∧ (∀ p ∈ primes 6 s, p ∈ r.primes) ∧ ∀ p ∈ specials s, p ∉ r.digit) ∧
  (∀ g g' : Fin n.rows.length, ∀ p ∈ n.rows[g].digit, p ∈ n.rows[g'].digit → g = g') ∧ (specials s).Nodup ∧
  (∀ p ∈ specials s, p ∈ chainPrimes) ∧ (∀ p ∈ chainPrimes.take 6, Nat.gcd p (specials s).prod = 1) ∧ (specials s).prod ≠ 0 ∧
  (specials s).drop s = []
theorem laid : ∀ n, Laid n
  | .dealt i => by revert i; unfold Laid; decide +kernel
  | .made i => by revert i; unfold Laid; decide +kernel
theorem sum_getD (l : List ℕ) : ∀ d, ∑ g ∈ range d, (if l.getD g 1 = 1 then 0 else l.getD g 1) ≤ (l.filter (· ≠ 1)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rintro (_ | d)
    · simp
    · rw [sum_range_succ', List.filter_cons]
      have := ih d
      simp only [List.getD_cons_succ, List.getD_cons_zero] at this ⊢
      by_cases h : a = 1 <;> simp only [h, ne_eq, not_true, not_false_iff, decide_true, decide_false, if_true, if_false,
        Bool.false_eq_true, List.sum_cons] at this ⊢ <;> omega
theorem err_nonneg (n : Name) : 0 ≤ one * n.err := by cases n <;> norm_num [one, Name.err]
theorem key_le {G h} (hD : Dealt G h) (sub : Bool) (σ : Emb) : ‖σ (key h sub)‖ ≤ if sub then s2max else smax := by
  cases sub
  · exact hD.inside.1 σ
  · exact hD.sub σ

theorem gain_held (hF : Frame) : Gain := by
  rintro G h n c c' hD hH ⟨d, D, r, ⟨-, -, hd, cover, cuts⟩, hDr, r1, r2, low, high⟩
  choose E hE hK using hH
  obtain ⟨rows, apart, nd, mem, co, P0, drop⟩ := laid n
  simp only [drop, List.prod_nil, Nat.cast_one, one_mul, phase_eq] at cuts hK ⊢
  set s := n.shape.2.2.1
  set P := (specials s).prod
  set M := ∑ g : Fin d, D g * E (g.castLE hd) - r.1 - r.2 * key h n.sub with hM
  have step (p) (hp : p ∈ primes 6 s) : (p : RingSk) ∣ phase h n.sub (gathered G n s (n.map c.1, 0) D - r) -
      (P * n.map c.1 + n.payload h.S * ∑ g : Fin d, D g * (n.rows[g.castLE hd].gadget p : ℕ) + M) := by
    have := dvd_sum (s := univ) fun (g : Fin d) _ =>
      (hK (g.castLE hd) p ((rows _ (List.getElem_mem _)).2.1 p hp)).mul_left (D g)
    rw [gathered, map_sub, map_add, map_nsmul, map_sum, phase_apply h _ r, phase_apply h _ (_, 0), hM]
    simp only [map_smul, smul_eq_mul, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_sum, nsmul_eq_mul,
      mul_left_comm (D _) (n.payload h.S), Fin.val_castLE] at this ⊢
    convert this using 1; ring
  obtain ⟨N, hN⟩ : (P : RingSk) ∣ M := (Rows.prod_dvd_iff _ _ nd fun p hp => chain_prime p (mem p hp)).2 fun p hp => by
    have zero (g : Fin d) : n.rows[g.castLE hd].gadget p = 0 := if_neg ((rows _ (List.getElem_mem _)).2.2 p hp)
    have a := step p (List.mem_append_right _ hp)
    have b := Congs.phase low h n.sub p hp
    simp only [zero, Nat.cast_zero, mul_zero, sum_const_zero, map_sub] at a
    convert dvd_sub (dvd_sub b a) ((Nat.cast_dvd_cast (α := RingSk) (List.dvd_prod hp)).mul_right (n.map c.1)) using 1; ring
  refine ⟨N, ?_, fun p hp => ?_⟩
  · have Ppos : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero P0
    have dig (g : Fin d) : wide (D g * E (g.castLE hd)) ≤
        rho * (if (n.moduli 6).getD g 1 = 1 then 0 else (n.moduli 6).getD g 1 : ℕ) * (one * n.err) := by
      refine (wide_mul _ (err_nonneg n) (hE _)).trans (mul_le_mul_of_nonneg_right ?_ (err_nonneg n))
      split_ifs with e
      · rw [rounded_one (x := D g) (e ▸ hDr g), wide_zero]; simp
      · exact wide_rounded hF (hDr g)
    have tot : (∑ g : Fin d, (if (n.moduli 6).getD g 1 = 1 then 0 else (n.moduli 6).getD g 1 : ℕ) : ℝ) ≤
        (((n.moduli 6).filter (· ≠ 1)).sum : ℕ) := by
      exact_mod_cast (Fin.sum_univ_eq_sum_range (fun g => if (n.moduli 6).getD g 1 = 1 then 0 else (n.moduli 6).getD g 1) d).trans_le
        (sum_getD _ d)
    have B0 : 0 ≤ if n.sub then s2max else smax := by split_ifs <;> norm_num [s2max, smax]
    have all := (wide_sub _ _).trans (add_le_add ((wide_sub _ _).trans (add_le_add ((wide_sum univ _).trans
      (sum_le_sum fun g _ => dig g)) (wide_rounded hF r1)))
      ((wide_mul _ B0 (key_le hD n.sub)).trans (mul_le_mul_of_nonneg_right (wide_rounded hF r2) B0)))
    rw [← hM, hN, wide_nat, ← sum_mul, ← mul_sum] at all
    have more := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tot rho_pos.le) (err_nonneg n)
    refine le_of_mul_le_mul_left (all.trans ((add_le_add (add_le_add more le_rfl) le_rfl).trans_eq ?_)) Ppos
    rw [gain, ← rho, show (specials n.shape.2.2.1).prod = P from rfl]; field_simp; ring
  · have hp6 : p ∈ chainPrimes.take 6 := by simpa [primes, specials] using hp
    obtain ⟨g, hg⟩ := cover p hp6
    have gad : ∑ g' : Fin d, D g' * (n.rows[g'.castLE hd].gadget p : ℕ) = D g * P := by
      rw [sum_eq_single g (fun g' _ ne => ?_) (by simp), Row.gadget, if_pos hg, (rows n.rows[g.castLE hd] (List.getElem_mem _)).1]
      rw [Row.gadget, if_neg fun hg' => ne (Fin.castLE_injective hd (apart _ _ p hg' hg)), Nat.cast_zero, mul_zero]
    have a := step p (List.mem_append_left _ hp6)
    have b := Congs.phase high h n.sub p hp
    rw [gad, hN] at a
    rw [map_nsmul, nsmul_eq_mul] at b
    refine (Nat.Coprime.cast (R := RingSk) (co p hp6)).dvd_of_dvd_mul_left ?_
    convert dvd_add (dvd_add a b) ((cuts g p hg hp6).mul_left (P * n.payload h.S)) using 1; ring
end Graupel.Proof.Noise.Walk
