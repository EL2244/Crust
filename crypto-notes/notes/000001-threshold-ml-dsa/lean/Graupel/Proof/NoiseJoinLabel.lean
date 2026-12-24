import Graupel.Proof.GPlanStat
import Graupel.Proof.NoiseJoinRead
import Graupel.Proof.TwoRealRing
noncomputable section
namespace Graupel.Proof.Noise
open Classical Finset Real Graupel.Proof.Rows Mldsa.LawG.VG
open Graupel (RQ)
open Graupel.Proof.Two.Actual (q6_eq)
open Graupel (junk)
set_option maxRecDepth 100000

theorem gives {h : Hidden} {x'} (sub : h.S2 = RingOk.element x') {c : RQ × RQ} {A : ℤ} {J} {B r e cap : ℝ}
    (close : Close h c (A + junk J) (B * Graupel.Q)) (aims : EqModOne (A : ZQ) (r + e)) (small : |e| ≤ cap) :
    HoldsConstant (c.1 + c.2 * ringElement x') r cap B := let ⟨u, law, short⟩ := close
  ⟨A, J, u, by rw [map_intCast, ← law, sub]; rfl,
    ⟨fun _ => e, (Fin.sum_univ_one _).trans_le (sq_le_sq' (abs_le.1 small).1 (abs_le.1 small).2), fun _ => aims⟩, q6_eq ▸ short⟩
theorem dot_le {a n : Fin 256 → ℝ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : ∑ i, a i ^ 2 ≤ s ^ 2) (hn : ∑ i, n i ^ 2 ≤ t ^ 2) :
    |∑ i, a i * n i| ≤ s * t := abs_le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq ..).trans
  ((mul_le_mul ha hn (by positivity) (by positivity)).trans_eq (mul_pow ..).symm)) (by positivity)
theorem sum_filled (c : Challenge) (f : Fin 256 → ℤ) : ∑ i, filled c i * f i = ∑ k : Fin 128, autocorrelation c k * f (k.castLE (by decide)) :=
  (Fintype.sum_of_injective (Fin.castLE (by decide : 128 ≤ 256)) (Fin.castLE_injective _) _ _
    (fun i hi => by rw [filled, dif_neg fun h => hi ⟨⟨i, h⟩, rfl⟩, zero_mul]) fun k => by rw [filled, dif_pos (by exact k.2)]; rfl).symm
theorem filled_sq {c : Challenge} (hc : GoodChallenge c) : ∑ i, (filled c i : ℝ) ^ 2 ≤ 35.4 ^ 2 := by
  have side : sideSum (polyMul c (polyConj c) · ^ 2) ≤ 1250 := hc.2.1
  have : ∑ i, filled c i * filled c i ≤ 1251 := by
    rw [Plan.sides_eq, Fin.sum_univ_succ (n := 127)] at side
    rw [sum_filled, Fin.sum_univ_succ (n := 127)]
    have each (k : Fin 128) : filled c (k.castLE (by decide)) = autocorrelation c k := dif_pos k.2
    simp only [each, autocorrelation, if_true, Fin.succ_ne_zero, if_false, ← sq] at side ⊢
    omega
  have : ∑ i, (filled c i : ℝ) ^ 2 ≤ 1251 := by simp only [sq]; exact_mod_cast this
  exact this.trans (by norm_num)
theorem weigh_zero (v : Parts) (i : Fin 256) : weigh rowZero v i = v 0 (i.castLE (by decide)) := by
  rw [weigh, sum_eq_single 0 (fun a _ ha => sum_eq_zero fun t _ => ?_) (by simp),
    sum_eq_single 0 (fun t _ ht => by simp [rowZero, ht]) (by simp)]
  · simp only [rowZero, Pi.single_eq_same, one_mul]; exact congrArg _ (Fin.ext (by simp))
  · by_cases ht : t = 0 <;> simp [rowZero, ht, ha]
theorem part_sq {m n : ℕ} (h : m ≤ n) (f : Fin n → ℝ) : ∑ i : Fin m, f (i.castLE h) ^ 2 ≤ ∑ k, f k ^ 2 := by
  have := sum_le_sum_of_subset_of_nonneg (f := fun k => f k ^ 2) (subset_univ (univ.map (Fin.castLEEmb h))) fun _ _ _ => sq_nonneg _
  rwa [sum_map] at this
theorem row_sq {E : Parts} (h : size E ≤ 42200) : ∑ i : Fin 256, (E 0 (i.castLE (by decide)) : ℝ) ^ 2 ≤ 42200 ^ 2 := by
  have all : size E ^ 2 = ∑ a, ∑ k, (E a k : ℝ) ^ 2 := sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  refine (part_sq _ fun k => (E 0 k : ℝ)).trans (le_trans ?_ (all.ge.trans (pow_le_pow_left₀ (sqrt_nonneg _) h 2)))
  exact single_le_sum (f := fun a => ∑ k, (E a k : ℝ) ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ 0)
theorem nat_mod (n t : ℕ) : ((n % t : ℕ) : ℝ) = n - t * (n / t : ℕ) := by
  rw [eq_sub_iff_add_eq]; exact_mod_cast Nat.mod_add_div ..
theorem residue_val (X : ℤ) : ((modP4 X).val : ℝ) = X - P4 * (X / P4 : ℤ) := by
  have : ((modP4 X).val : ℤ) = X % P4 := Int.toNat_of_nonneg (Int.emod_nonneg X (by decide))
  rw [← Int.cast_natCast, this, Int.emod_def, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
theorem regroup {t Q : ℝ} (ht : t ≠ 0) (hQ : Q ≠ 0) (a k w w' g ε r C n z z' o : ℝ) :
    (a - w' - g + o - t * z) / t + (n / Q - w - ((r - Q / t) * g + ε) / Q + (C / Q - (k + o - t * z') / t)) =
      (a - k) / t + n / Q + -1 * (w' / t + w) + -1 * ((r * g + ε) / Q) + C / Q + (z' - z) := by
  field_simp; ring
theorem round_near (Q t n : ℕ) (hQ : 0 < Q) (ht : 0 < t) : |(((2 * Q * n + t) / (2 * t) : ℕ) : ℝ) / Q - n / t| ≤ 1 / Q := by
  have a := Nat.div_add_mod (2 * Q * n + t) (2 * t)
  have b := (Nat.mod_lt (2 * Q * n + t) (show 0 < 2 * t by omega)).le
  generalize (2 * Q * n + t) / (2 * t) = k, (2 * Q * n + t) % (2 * t) = m at a b
  have a : 2 * (t : ℝ) * k + m = 2 * Q * n + t := by exact_mod_cast a
  have b : (m : ℝ) ≤ 2 * t := by exact_mod_cast b
  have ht : (0 : ℝ) < t := by exact_mod_cast ht
  have hQ : (0 : ℝ) < Q := by exact_mod_cast hQ
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  rw [show (k : ℝ) / Q - n / t = (t - m) / (2 * t) / Q by field_simp; linarith, abs_div, abs_of_pos hQ]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hQ.le
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith
theorem constant_near : |(constant : ℝ) / Graupel.Q - ((K0 + 7661000000) % P4 : ℕ) / P4| ≤ 1 / Graupel.Q := by
  have all (k : ℕ) := round_near Graupel.Q P4 ((k + 7661000000) % P4) (by decide +kernel) (by norm_num)
  unfold constant
  generalize K0 = k
  exact all k
theorem aims_congr {x y : ZQ} {r : ℝ} (h : EqModOne x r) (e : y = x) : EqModOne y r := e ▸ h
variable {G : Ground} {h : Hidden} {P : Program} {ws : ℕ → Wire} {vs : ℕ → RingSk}
  {O : Outputs} {A sw bits}
theorem label_of (hr : Read) (hc : Const) (made : Made P O A G ws sw bits) (pass : ∀ k, (bits k).Pass)
    (bd : Bounded G h) {x'} (sub : h.S2 = RingOk.element x')
    (good : ∀ i < P.length, (ws i).Good h (vs i)) (k : Fin 7) {c : Challenge} (ok : GoodChallenge c) (u : Fin 256 → ℤ) (a : ℤ)
    (tilt : |((∑ i, autocorrelation c i * h.γ i : ℤ) : ℝ)| ≤ 2 ^ (26.9 : ℝ)) (su : Shows 1 Graupel.Q (vs (O.u k)) .univ u)
    (sh : Shows (headWeights k) Graupel.Q (vs (O.heads k)) {0} fun _ => a - K0) :
    HoldsConstant ((A.l k c).1 + (A.l k c).2 * ringElement x')
      ((modP4 (a - ∑ i, c i * u i - ∑ i, autocorrelation c i * h.γ i + 7661000000)).val / P4)
      (2 ^ (-101.49 : ℝ) - 1 / realQ) (2 ^ (-118.55 : ℝ)) := by
  have has (c : RingSk × RingSk) : ∃ y, Cong (primes 6 0) (h.phase false c) (RingSk.element y) :=
    let ⟨y, hy⟩ := elt_surjective (h.phase false c); ⟨y, fun p _ => by rw [hy, sub_self]; exact dvd_zero _⟩
  choose y hy using has
  obtain ⟨E, short, row⟩ := bd.gamma
  rw [mul_comm, ← Int.cast_natCast, ← elt_smul, ← elt_add] at row
  obtain ⟨J, close⟩ := (hc G h sw k bd made.rounds).1 (fun k => (ws (O.heads k)).c) (ws (O.u k)).c _ _ _ c
    (fun _ => hy _) (hy _) row ok
  obtain ⟨nu, norm, -, au⟩ := shown hr bd good (made.final.2.1 k).1 (hy _) su
  obtain ⟨nh, -, first, ah⟩ := shown hr bd good (made.final.2.1 k).2 (hy _) sh
  obtain ⟨vu, vh, -⟩ := verdict _ (pass k)
  obtain ⟨bu, bh, -⟩ := made.above k
  have gamma : ∑ i, filled c i * weigh rowZero ((roundedQuotient P4 : ℤ) • Pi.single 0 (padded h.γ) + E) i =
      roundedQuotient P4 * ∑ i, autocorrelation c i * h.γ i + ∑ i, filled c i * E 0 (i.castLE (by decide)) := by
    simp only [weigh_zero, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_add, sum_add_distrib]
    rw [sum_filled, mul_sum]
    exact congrArg (· + _) (sum_congr rfl fun i _ => by rw [padded, dif_pos (by exact i.2), mul_left_comm]; rfl)
  rw [gamma] at close
  rw [made.label]
  have eps := dot_le (by norm_num) (by norm_num) (filled_sq ok) (row_sq short)
  have cu := dot_le (a := fun i => c i) (s := 7) (by norm_num) (float_nonneg _)
    (by exact_mod_cast ((Signer.Gate.auto_zero c).symm.trans ok.auto).le) (scaled_le norm bu)
  generalize ∑ i, autocorrelation c i * h.γ i = g at tilt close ⊢
  obtain ⟨ε, hε⟩ : ∃ ε : ℤ, ∑ i, filled c i * E 0 (i.castLE (by decide)) = ε := ⟨_, rfl⟩
  rw [hε] at close
  have eps : |(ε : ℝ)| ≤ 35.4 * 42200 := by rw [← hε]; push_cast; exact eps
  have near := constant_near
  have share := gamma_share
  generalize constant = C at close near
  generalize K0 = k0 at ah near
  generalize roundedQuotient P4 = ρ at close share
  refine gives sub close (e := nh 0 / Graupel.Q - ∑ i, c i * (nu i / Graupel.Q) - ((ρ - Graupel.Q / P4) * g + ε) / Graupel.Q +
    (C / Graupel.Q - ((k0 + 7661000000) % P4 : ℕ) / P4)) ?_ ?_
  · have all := (((ah 0 rfl).add ((EqModOne.sum univ fun i _ => (au i trivial).times (c i)).times (-1))).add
      ((aims_int (ρ * g + ε)).times (-1))).add (aims_int C)
    obtain ⟨X, hX⟩ : ∃ X, a - ∑ i, c i * u i - g + 7661000000 = X := ⟨_, rfl⟩
    have e3 : (X : ℝ) = a - ∑ i, c i * (u i : ℝ) - g + (7661000000 : ℕ) := by
      simp only [← hX, Int.cast_add, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_ofNat, Nat.cast_ofNat]
    have s : ∑ i, (c i : ℝ) * (u i / P4 + nu i / Graupel.Q) = (∑ i, c i * (u i : ℝ)) / P4 + ∑ i, c i * (nu i / Graupel.Q) := by
      simp only [mul_add, sum_add_distrib, sum_div, mul_div_assoc]
    rw [hX, residue_val, nat_mod, e3, Nat.cast_add, regroup (by norm_num) q6_pos.ne']
    rw [s, Int.cast_sub a, Int.cast_add (_ * g), Int.cast_mul _ g] at all
    simp only [Int.cast_natCast, Int.cast_neg, Int.cast_one] at all
    refine aims_congr (all.shift ((((k0 + 7661000000) / P4 : ℕ) : ℤ) - X / P4) ?_) ?_
    · rw [Int.cast_sub, Int.cast_natCast, Int.cast_add (_ * g), Int.cast_mul _ g, Int.cast_natCast]
    · simp only [Int.cast_add, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast]; ring
  · have h1 : |nh 0 / Graupel.Q| ≤ 2 ^ (-120.5 : ℝ) := by
      rw [abs_div, abs_of_pos q6_pos]; exact (div_le_div_of_nonneg_right first q6_pos.le).trans (bh.trans vh)
    have h3 : |((ρ - Graupel.Q / P4) * g + ε) / (Graupel.Q : ℝ)| ≤ 2 ^ (-142 : ℝ) := by
      rw [abs_div, abs_of_pos q6_pos, div_le_iff₀ q6_pos]
      exact ((abs_add_le ..).trans (add_le_add ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left tilt (abs_nonneg _))) eps)).trans share
    have cap := Two.Actual.caps.1
    rw [q6_eq] at cap ⊢
    have := abs_le.1 h1; have := abs_le.1 h3; have := abs_le.1 cu; have := abs_le.1 near
    rw [abs_le]; constructor <;> linarith
end Graupel.Proof.Noise
