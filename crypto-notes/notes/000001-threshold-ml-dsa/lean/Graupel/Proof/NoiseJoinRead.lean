import Graupel.Proof.NoiseJoinBits
import Graupel.Proof.NoiseRuleSpec
import Graupel.Proof.RealRing
import Graupel.Proof.RowsField
import Graupel.Proof.RowsLimbs
import Graupel.Proof.TwoUpFit
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Noise
open Classical Finset Real Graupel.Proof.Rows Mldsa.LawG.VG
open Graupel (Within)

theorem six {x y : RingSk} (h : Cong (primes 6 0) x y) : (Q : RingSk) ∣ x - y := by
  have := (Rows.prod_dvd_iff (x - y) (primes 6 0) (by decide +kernel) fun p hp =>
    chain_prime p ((by decide +kernel : ∀ p ∈ primes 6 0, p ∈ chainPrimes) p hp)).2 h
  rwa [show (primes 6 0).prod = Q by decide +kernel] at this
theorem q6_pos : (0 : ℝ) < Q := by exact_mod_cast (by decide +kernel : 0 < Q)
theorem aims_int (a : ℤ) : EqModOne (a : ZQ) (a / Q) := by rw [EqModOne, ZMod.toAddCircle_intCast, Actual.same_modulus]
variable {G : Ground} {h : Hidden} {P : Program} {ws : ℕ → Wire} {vs : ℕ → RingSk}
theorem shown (hr : Read) (b : Bounded G h) (good : ∀ i < P.length, (ws i).Good h (vs i)) {i sub W y I x}
    (fin : Final P ws i sub) (has : Cong (primes 6 0) (h.phase sub (ws i).c) (RingSk.element y)) (s : Shows W Q (vs i) I x) :
    ∃ n : Fin 256 → ℝ, √(∑ j, n j ^ 2) ≤ (ws i).claim.norm (lam W) ∧ |n 0| ≤ (ws i).claim.first (lam W) ∧
      ∀ j ∈ I, EqModOne (weigh W y j : ℤ) (x j / P4 + n j / Q) := by
  obtain ⟨lt, level, ⟨special, key⟩, e, rfl, seeds⟩ := fin
  obtain ⟨-, -, K, carried, small, meets⟩ := good i lt
  have zero : K = 0 := Subtype.ext (norm_le_zero_iff.1 (by simpa [key] using small RingSk.val.toRingHom))
  rw [level, special, e, zero] at carried
  have whole : (Q : RingSk) ∣ Rows.tp ^ 4 * RingSk.element y - vs i := by
    have := dvd_sub (six carried) ((six has).mul_left (Rows.tp ^ 4))
    simp only [specials, List.take_zero, List.prod_nil, Nat.cast_one] at this
    convert this using 1; ring
  obtain ⟨m, n, plain, split, norm, first⟩ := hr _ _ _ W Q y _ b.inside seeds meets whole
  refine ⟨n, norm, first, fun j hj => ?_⟩
  obtain ⟨z, hz⟩ := (s m plain j hj).dvd
  refine (aims_int _).shift z ?_
  have : (x j : ℝ) = weigh W m j + P4 * z := by
    rw [eq_add_of_sub_eq' hz, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have t : (P4 : ℝ) ≠ 0 := by norm_num
  rw [split, this]; field_simp [q6_pos.ne']; ring
theorem scaled_le {n : Fin 256 → ℝ} {a c : ℝ} (h : √(∑ j, n j ^ 2) ≤ a) (above : a / Q ≤ c) : ∑ j, (n j / Q) ^ 2 ≤ c ^ 2 := by
  have := pow_le_pow_left₀ (div_nonneg (sqrt_nonneg _) q6_pos.le) ((div_le_div_of_nonneg_right h q6_pos.le).trans above) 2
  rwa [div_pow, sq_sqrt (by positivity), sum_div, ← funext fun j => div_pow (n j) _ 2] at this
theorem read_eq (k : Fin 7) (y : Fin 8 → Coefficients) (i : Fin (5 * 256 + 6 * 256)) : readNonce k (fun g => ringElement (y g)) i =
    (weigh (xWeights k ⟨i / 256, by omega⟩) (fun a => y (.ofNat 8 (4 * (nonceSource k ⟨i / 256, by omega⟩).1 + a))) ⟨i % 256, by omega⟩ : ℤ) := by
  simp only [readNonce, weigh, xWeights, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearEquiv.coe_coe, Actual.coef_red, smul_eq_mul, Int.cast_sum, Int.cast_mul]
theorem source_lt : ∀ (k : Fin 7) j, (nonceSource k j).1 < 2 := by decide
variable {O : Outputs} {A sw bits}
theorem cert_of (hr : Read) (made : Made P O A G ws sw bits) (pass : ∀ k, (bits k).Pass)
    (bd : Bounded G h) {x'} (sub : h.S2 = RingOk.element x')
    (good : ∀ i < P.length, (ws i).Good h (vs i)) (k : Fin 7) (x : Fin 11 → Fin 256 → ℤ)
    (shows : ∀ j, Shows (xWeights k j) Q (vs (O.x (nonceSource k j).1)) .univ (x j)) :
    Within (readNonce k fun g => (A.x g).1 + (A.x g).2 * ringElement x')
      (fun i => x ⟨i / 256, by omega⟩ ⟨i % 256, by omega⟩ / P4) (2 ^ (-121.5 : ℝ)) := by
  choose v0 hv0 using fun g => elt_surjective (ws (O.x g)).c.1
  choose v1 hv1 using fun g => elt_surjective (ws (O.x g)).c.2
  choose y hy using fun (g : ℕ) (a : Fin 4) => RingOk.element_bijective.2 (RingOk.element (v0 g a) + RingOk.element (v1 g a) * RingOk.element x')
  have each (g : Fin 8) : (A.x g).1 + (A.x g).2 * ringElement x' = ringElement (y (g / 4) (.ofNat 4 g)) := by
    obtain ⟨u0, u1, e, e'⟩ := made.xs g
    rw [e', elt_bijective.1 ((congrArg Prod.fst e).symm.trans (hv0 _).symm),
      elt_bijective.1 ((congrArg Prod.snd e).symm.trans (hv1 _).symm), ringElement, ringElement, ringElement, ringElement, hy, map_add, map_mul]
  have has (g : ℕ) : Cong (primes 6 0) (h.phase true (ws (O.x g)).c) (RingSk.element (y g)) := fun p _ => by
    rw [Hidden.phase, if_pos rfl, sub, ← hv0, ← hv1, elt_parts, elt_parts, elt_parts, sum_mul, ← sum_add_distrib, ← sum_sub_distrib,
      sum_eq_zero fun a _ => by rw [hy, map_add, map_mul]; ring]
    exact dvd_zero _
  choose n norm _ aims using fun j => shown hr bd good (made.final.1 _ (source_lt k j)) (has _) (shows j)
  refine ⟨fun i => n ⟨i / 256, by omega⟩ ⟨i % 256, by omega⟩ / Q, ?_, fun i => ?_⟩
  · refine le_trans (le_of_eq ?_) ((sum_le_sum fun j _ => scaled_le (norm j) ((made.above k).2.2.2 j)).trans (verdict _ (pass k)).2.2.2)
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (finProdFinEquiv (m := 11) (n := 256)).symm _ _ fun _ => rfl
  · rw [funext each, read_eq]
    convert aims ⟨i / 256, by omega⟩ ⟨i % 256, by omega⟩ trivial using 4 with a
    have := source_lt k ⟨i / 256, by omega⟩
    congr 1
    · simp only [Fin.val_ofNat]; omega
    · exact Fin.ext (by simp only [Fin.val_ofNat]; omega)
end Graupel.Proof.Noise
