import Aggregate.Inner.Statement.Count
import Aggregate.Outer.Proof.Opening.Frame
open Compressed

open Finset Polynomial

namespace Aggregate.Iop.Inner

theorem chance_pi {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] (U : ι → Set Ω) :
    chance {ω : ι → Ω | ∀ i, ω i ∈ U i} = ∏ i, chance (U i) := by
  classical
  have h : {ω : ι → Ω | ∀ i, ω i ∈ U i} = ↑(Fintype.piFinset fun i => (U i).toFinset) := by
    ext ω; simp
  simp only [OpFrame.chance_eq]
  rw [h, Set.ncard_coe_finset, Fintype.card_piFinset, Fintype.card_fun, prod_div_distrib,
    prod_const, card_univ]
  push_cast
  congr 1
  exact prod_congr rfl fun i _ => by rw [Set.ncard_eq_toFinset_card']

theorem prime_prime (π : Fin 2) : (prime π).Prime := by
  fin_cases π <;> simp only [prime] <;> norm_num

instance (π : Fin 2) : Fact (prime π).Prime := ⟨prime_prime π⟩

theorem cast_pow_mod (p a e : ℕ) : (a : ZMod p) ^ e = ((a ^ e % p : ℕ) : ZMod p) := by
  rw [ZMod.natCast_mod, Nat.cast_pow]

theorem nine_irreducible (p k : ℕ) [Fact p.Prime] (hk : p - 1 = 3 * k) (h2 : 2 < p)
    (hpow : 2 ^ k % p ≠ 1) : Irreducible (X ^ 9 - C 2 : (ZMod p)[X]) := by
  have := X_pow_sub_C_irreducible_of_prime_pow (K := ZMod p) (p := 3) (by norm_num)
    (by norm_num) 2 (a := 2) ?_
  · simpa using this
  intro b hb
  have h20 : ((2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by norm_num) h2
  have hb0 : b ≠ 0 := by
    rintro rfl; exact h20 (by simpa using hb.symm)
  have h1 : b ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hb0
  rw [hk, pow_mul, hb, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by simp, cast_pow_mod,
    ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_mod,
    Nat.mod_eq_of_lt (by omega : 1 < p)] at h1
  exact hpow h1

theorem modF_irreducible (π : Fin 2) : Irreducible (X ^ 9 - C 2 : (ZMod (prime π))[X]) := by
  fin_cases π
  · exact nine_irreducible _ 2793472 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact nine_irreducible _ 2752512 (by decide +kernel) (by decide +kernel) (by decide +kernel)

instance (π : Fin 2) : Fact (Irreducible (X ^ 9 - C 2 : (ZMod (prime π))[X])) :=
  ⟨modF_irreducible π⟩

theorem modF_monic (π : Fin 2) : (X ^ 9 - C 2 : (ZMod (prime π))[X]).Monic :=
  monic_X_pow_sub_C 2 (by norm_num)

theorem front_fields : FrontFieldsStmt := fun π => by
  refine ⟨prime_prime π, modF_irreducible π, ?_⟩
  let pb := AdjoinRoot.powerBasis (modF_monic π).ne_zero
  have : Module.Finite (ZMod (prime π)) (F π) := pb.finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod (prime π)) (V := F π), pb.finrank,
    AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C, Nat.card_zmod]

theorem bits_lt : ∀ (n : ℕ) (c : Fin n → ℕ), (∀ z, c z ≤ 1) → ∑ z : Fin n, 2 ^ (z : ℕ) * c z < 2 ^ n
  | 0, _, _ => by simp
  | n + 1, c, h => by
    have h1 := bits_lt n (fun z => c z.castSucc) fun z => h _
    have h2 : 2 ^ n * c (Fin.last n) ≤ 2 ^ n := by simpa using Nat.mul_le_mul_left (2 ^ n) (h _)
    rw [Fin.sum_univ_castSucc, pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

theorem bits_inj : ∀ (n : ℕ) (c d : Fin n → ℕ), (∀ z, c z ≤ 1) → (∀ z, d z ≤ 1) →
    ∑ z : Fin n, 2 ^ (z : ℕ) * c z = ∑ z : Fin n, 2 ^ (z : ℕ) * d z → c = d
  | 0, _, _, _, _, _ => Subsingleton.elim _ _
  | n + 1, c, d, hc, hd, h => by
    have h1 := bits_lt n (fun z => c z.castSucc) fun z => hc _
    have h2 := bits_lt n (fun z => d z.castSucc) fun z => hd _
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
    simp only [Fin.val_castSucc, Fin.val_last] at h
    have hl : c (Fin.last n) = d (Fin.last n) := by
      have h3 := hc (Fin.last n)
      have h4 := hd (Fin.last n)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h3 with e | e <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h4 with e' | e' <;> rw [e, e'] at h ⊢ <;> omega
    have h5 := bits_inj n (fun z => c z.castSucc) (fun z => d z.castSucc) (fun z => hc _)
      (fun z => hd _) (by rw [hl] at h; omega)
    funext z
    refine Fin.lastCases hl (fun z => congrFun h5 z) z

section Words
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)

theorem bit_val_le (w : K) (z : Fin 64) : (bit β w z).val ≤ 1 :=
  Nat.lt_succ_iff.1 (ZMod.val_lt _)

theorem wordNat_lt (w : K) : wordNat β w < 2 ^ 64 := bits_lt 64 _ (bit_val_le β w)

theorem wordNat_injective : Function.Injective (wordNat β) := fun v w h =>
  β.ext_elem fun z => ZMod.val_injective 2
    (congrFun (bits_inj 64 _ _ (bit_val_le β v) (bit_val_le β w) h) z)

include β in
theorem card_words [Fintype K] : Fintype.card K = 2 ^ 64 := by
  rw [Module.card_fintype β, ZMod.card, Fintype.card_fin]

noncomputable def wide (w : K) : ℕ := limb β w 0 + 2 ^ 23 * limb β w 1

def classSize (π : Fin 2) : ℕ := 2 ^ 46 / prime π + 1

theorem eps_eq (π : Fin 2) : eps π = ((classSize π : ℚ) / 2 ^ 46) ^ 9 := by
  have h : ⌈(2 : ℚ) ^ 46 / prime π⌉ = (classSize π : ℤ) := by
    rw [Int.ceil_eq_iff]
    fin_cases π <;> norm_num [classSize, prime]
  rw [eps, h, Int.cast_natCast]

theorem coordinate_mass [Fintype K] (π : Fin 2) (v : ZMod (prime π)) :
    chance {w : K | (wide β w : ZMod (prime π)) = v} ≤ (classSize π : ℚ) / 2 ^ 46 := by
  classical
  let T : Finset (ℕ × ℕ × ℕ) := range (classSize π) ×ˢ range (2 ^ 9) ×ˢ range (2 ^ 9)
  have h : {w : K | (wide β w : ZMod (prime π)) = v}.ncard ≤ (↑T : Set (ℕ × ℕ × ℕ)).ncard := by
    refine Set.ncard_le_ncard_of_injOn
      (fun w => (wide β w / prime π, wordNat β w / 2 ^ 23 % 2 ^ 9, wordNat β w / 2 ^ 55))
      (fun w _ => ?_) (fun w hw w' hw' hww => ?_) T.finite_toSet
    · have h1 := wordNat_lt β w
      have h2 : wide β w ≤ 2 ^ 46 := by simp only [wide, limb]; omega
      have h3 : wide β w / prime π ≤ 2 ^ 46 / prime π := Nat.div_le_div_right h2
      simp only [T, coe_product, coe_range, Set.mem_prod, Set.mem_Iio, classSize]
      omega
    · have hmod : wide β w % prime π = wide β w' % prime π :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hw.trans hw'.symm)
      simp only [Prod.mk.injEq] at hww
      have hwide : wide β w = wide β w' := by
        rw [← Nat.div_add_mod (wide β w) (prime π), hmod, hww.1, Nat.div_add_mod]
      apply wordNat_injective β
      have h1 := wordNat_lt β w
      have h2 := wordNat_lt β w'
      have h3 := hww.2.1
      have h4 := hww.2.2
      simp only [wide, limb] at hwide
      omega
  rw [Set.ncard_coe_finset] at h
  simp only [T, card_product, card_range] at h
  rw [OpFrame.chance_eq, card_words β, div_le_div_iff₀ (by positivity) (by positivity)]
  have h' : (({w : K | (wide β w : ZMod (prime π)) = v}.ncard : ℕ) : ℚ) ≤
      classSize π * (2 ^ 9 * 2 ^ 9) := by exact_mod_cast h
  push_cast
  nlinarith

theorem chalF_coeff (π : Fin 2) (ws : ℕ → K) {t : ℕ} (ht : t < 9) :
    (AdjoinRoot.modByMonicHom (modF_monic π) (chalF β π ws)).coeff t =
      (wide β (ws t) : ZMod (prime π)) := by
  have h1 : chalF β π ws = AdjoinRoot.mk _
      (∑ t ∈ range 9, monomial t (wide β (ws t) : ZMod (prime π))) := by
    rw [chalF, map_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
      map_natCast, wide]
  have h2 : (∑ t ∈ range 9, monomial t (wide β (ws t) : ZMod (prime π))).degree <
      (X ^ 9 - C 2 : (ZMod (prime π))[X]).degree := by
    rw [degree_X_pow_sub_C (by norm_num)]
    refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe 9)).2 ?_)
    exact fun t ht => lt_of_le_of_lt (degree_monomial_le _ _) (by exact_mod_cast mem_range.1 ht)
  rw [h1, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff (modF_monic π)).2 h2,
    finsetSum_coeff, sum_eq_single t]
  · simp
  · intro u _ hu; rw [coeff_monomial, if_neg hu]
  · intro h; exact absurd (mem_range.2 ht) h

theorem chalF_mass [Fintype K] (π : Fin 2) (v : F π) :
    chance {ws : Fin 9 → K | chalF β π (point ws) = v} ≤ eps π := by
  let U : Fin 9 → Set K := fun t =>
    {w | (wide β w : ZMod (prime π)) = (AdjoinRoot.modByMonicHom (modF_monic π) v).coeff t}
  refine le_trans (chance_mono (B := {ws | ∀ t, ws t ∈ U t}) fun ws hws t => ?_) ?_
  · have h := chalF_coeff β π (point ws) t.2
    rw [show chalF β π (point ws) = v from hws] at h
    simpa [U, point] using h.symm
  · rw [chance_pi, eps_eq]
    refine le_trans (prod_le_prod₀ (fun t _ => chance_nonneg _)
      fun t _ => coordinate_mass β π _) (le_of_eq ?_)
    rw [prod_const, card_univ, Fintype.card_fin]

end Words

theorem chance_roots_mass {Ω L : Type} [Fintype Ω] [Field L] (c : Ω → L) {ε : ℚ}
    (hε : ∀ v, chance {ω | c ω = v} ≤ ε) (p : L[X]) (hp : p ≠ 0) :
    chance {ω | p.eval (c ω) = 0} ≤ p.natDegree * ε := by
  classical
  have h0 : 0 ≤ ε := (chance_nonneg _).trans (hε 0)
  refine le_trans (chance_le_card_mul p.roots.toFinset (fun v => {ω | c ω = v})
    (fun ω hω => ⟨c ω, by simpa [hp] using hω, rfl⟩) fun v _ => hε v) ?_
  gcongr
  exact_mod_cast (Multiset.toFinset_card_le _).trans (card_roots' p)

theorem chance_zero_mass {Ω L : Type} [Fintype Ω] [Nonempty Ω] [Field L] (c : Ω → L) {ε : ℚ}
    (hε : ∀ v, chance {ω | c ω = v} ≤ ε) : ∀ (m : ℕ) (Φ : MvPolynomial (Fin m) L), Φ ≠ 0 →
    chance {ω : Fin m → Ω | MvPolynomial.eval (fun i => c (ω i)) Φ = 0} ≤ Φ.totalDegree * ε
  | 0, Φ, h => by
    have h0 : 0 ≤ ε := (chance_nonneg _).trans (hε 0)
    obtain ⟨a, rfl⟩ := MvPolynomial.C_surjective (Fin 0) Φ
    have ha : a ≠ 0 := fun e => h (by simp [e])
    simp [ha, chance_empty]
  | m + 1, Φ, h => by
    classical
    have h0 : 0 ≤ ε := (chance_nonneg _).trans (hε 0)
    set p := MvPolynomial.finSuccEquiv L m Φ with hp
    have hp0 : p ≠ 0 := by simpa [hp] using h
    have hl : p.coeff p.natDegree ≠ 0 := mt leadingCoeff_eq_zero.1 hp0
    have hdeg := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le Φ p.natDegree hl
    have ih := chance_zero_mass c hε m _ hl
    have hstep := chance_fst_or_snd_le (A := Fin m → Ω) (B := Ω)
      {r | MvPolynomial.eval (fun i => c (r i)) (p.coeff p.natDegree) = 0}
      (fun r => {ω | (p.map (MvPolynomial.eval fun i => c (r i))).eval (c ω) = 0}) ih
      (y := p.natDegree * ε) (by positivity) fun r hr => by
        refine le_trans (chance_roots_mass c hε _ fun e => hr ?_) ?_
        · simpa using congrArg (fun q => q.coeff p.natDegree) e
        · gcongr
          exact_mod_cast natDegree_map_le
    refine le_trans (OpFrame.chance_le_of_injOn (fun ω => (Fin.tail ω, ω 0)) (fun ω hω => ?_)
      (fun ω _ ω' _ e => ?_) (by simp [pow_succ])) (hstep.trans ?_)
    · refine Or.inr ?_
      have hω' : MvPolynomial.eval (fun i => c (ω i)) Φ = 0 := hω
      have e : (fun i => c (ω i)) = Fin.cons (c (ω 0)) fun i => c (Fin.tail ω i) := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [e, MvPolynomial.eval_eq_eval_mv_eval'] at hω'
      exact hω'
    · simp only [Prod.mk.injEq] at e
      rw [← Fin.cons_self_tail ω, ← Fin.cons_self_tail ω', e.1, e.2]
    · rw [← add_mul]
      gcongr
      exact_mod_cast hdeg

theorem mass_sound : MassStmt := fun _ _ _ _ β π =>
  ⟨chalF_mass β π, chance_zero_mass (fun ws => chalF β π (point ws)) (chalF_mass β π)⟩

end Aggregate.Iop.Inner
