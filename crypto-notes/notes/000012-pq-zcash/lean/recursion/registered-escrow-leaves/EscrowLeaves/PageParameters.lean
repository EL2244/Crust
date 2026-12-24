import EscrowLeaves.IopInstance
import EscrowLeaves.PublicGateTerm
/-! Theorem B1 for the rows of Section B, and its hypotheses at the first parameter set of Section I. -/
open Polynomial Finset Classical
set_option linter.unusedSectionVars false
namespace BinaryTwoChallenge
variable {B K F E σ α Λ ν : Type} [Field B] [Field K] [Field F] [Field E] [Algebra B K]
  [Algebra B F] [Algebra K F] [IsScalarTower B K F] [Algebra K E] [Fintype σ] [Fintype Λ]

theorem shape_pub (β : Module.Basis σ B K) (ε : Module.Basis α B F) (nQ k0 k P Ng : ℕ) (h : Λ → K)
    (Φ : Fin k0 → MvPolynomial ((Fin k0 × σ) ⊕ ℕ) K) (Gm : ℕ → Row Λ σ Empty 8 nQ → ℕ → K) (xr : ℕ → K) (Qb : Fin nQ → K[X])
    (rd : (ν → K[X]) → Λ → ℕ → K) (hh : Function.Injective h) (hk : k0 ≤ k) (hP : 0 < P)
    (hΦ : ∀ p, (Φ p).totalDegree ≤ 2) (hQd : ∀ i, (Qb i).natDegree ≤ nQ - 1) (V) :
    ((inst β ε 8 nQ k0 k P Ng h Φ Gm xr Qb 0).pub (fun V j => Lagrange.interpolate univ h fun l => rd V l j) V).Shape
      (Fintype.card Λ + 8 - 1) (nQ - 1) (Fintype.card Λ) :=
  shape β ε 8 nQ k0 k P Ng h Φ Gm xr Qb (rd V) hh hk hP hΦ hQd

/-- Lanes Λ, masks of degree 8, |Λ| + 15 quotient rows, row i combined with γ^(ix i) and the mask with γ^a.
The map rd gives each lane its public values: its constants, and the array v read from the rows V. Fact M enters as hM. -/
theorem soundness_page (β : Module.Basis σ B K) (ε : Module.Basis α B F) (k0 k P Ng : ℕ) (h : Λ → K)
    (hh : Function.Injective h) (Φ : Fin k0 → MvPolynomial ((Fin k0 × σ) ⊕ ℕ) K) (hΦ : ∀ p, (Φ p).totalDegree ≤ 2)
    (Gm : ℕ → Row Λ σ Empty 8 (Fintype.card Λ + 15) → ℕ → K) (xr : ℕ → K)
    (Qb : Fin (Fintype.card Λ + 15) → K[X]) (hQd : ∀ i, (Qb i).natDegree ≤ Fintype.card Λ + 14)
    (rd : (ν → K[X]) → Λ → ℕ → K) (hk : k0 ≤ k) (hP : 0 < P) (UV : ν → K → K) (Dm : Finset K) (A : ℕ)
    (hA : k + 2 * P ≤ A) (hJ : Dm.card * (k + P - 1) < A ^ 2)
    (U : Row Λ σ Empty 8 (Fintype.card Λ + 15) → K → K) (UM : K → E)
    (Fo : Finset F) (hFo : ∀ r ∈ Fo, (minpoly K r).natDegree = 8) (Θ Γ : Finset E)
    (ix : Row Λ σ Empty 8 (Fintype.card Λ + 15) → ℕ) (a Eb : ℕ)
    (hM : ∀ θ ∈ Θ, (Γ.filter fun γ => ¬ (inst β ε 8 _ k0 k P Ng h Φ Gm xr Qb 0).MCAok Dm A U UM θ
      (fun i => γ ^ ix i) (γ ^ a)).card ≤ Eb)
    (L : ℕ) (hL : L = Dm.card * (A - (k + P - 1)) / (A ^ 2 - Dm.card * (k + P - 1)))
    (n1 : Fo.Nonempty) (n2 : Θ.Nonempty) (n3 : Γ.Nonempty) :
    (((Fo ×ˢ Θ ×ˢ Γ).filter fun z => ¬ (inst β ε 8 _ k0 k P Ng h Φ Gm xr Qb 0).SoundV
        (fun V j => Lagrange.interpolate univ h fun l => rd V l j) Dm A U UM UV z.1 z.2.1
        (fun i => z.2.2 ^ ix i) (z.2.2 ^ a)).card : ℝ) / (Fo ×ˢ Θ ×ˢ Γ).card
      ≤ (L * (2 * Fintype.card Λ + 14) : ℕ) / Fo.card + Eb / Γ.card + (L * Ng : ℕ) / Θ.card := by
  have := (inst β ε 8 _ k0 k P Ng h Φ Gm xr Qb 0).soundness_pub_prob
    (fun V j => Lagrange.interpolate univ h fun l => rd V l j)
    (shape_pub β ε _ k0 k P Ng h Φ Gm xr Qb rd hh hk hP hΦ hQd) UV Dm A hA hJ U UM Fo
    (fun r hr => nodal_ne h univ r (by rw [hFo r hr]; norm_num)) Θ Γ (fun γ i => γ ^ ix i) (fun γ => γ ^ a)
    Eb hM L hL n1 n2 n3
  rwa [show max (2 * (Fintype.card Λ + 8 - 1)) (Fintype.card Λ + (Fintype.card Λ + 15 - 1))
    = 2 * Fintype.card Λ + 14 by omega] at this

/-- m = 400, k = 7174 + 3 * 56, P = 280, n = 65520, A = 22390, μ = 256: the conditions on A hold, L = 487,
e_1 < 2^-108 with the count of Fact M and 2^19 glue constraints, and e_2 < 2^-86. -/
theorem first_set : 7342 + 2 * 280 ≤ 22390 ∧ 513 ^ 2 * (65520 * 7621) ≤ 512 ^ 2 * 22390 ^ 2 ∧
    65520 * (22390 - 7621) / (22390 ^ 2 - 65520 * 7621) = 487 ∧
    (487 * 814 / 2 ^ 127 + (8 / 3 * 944 * 65520 ^ 2 * (256 + 1 / 2) ^ 3 / 7621 + 487 * 2 ^ 19) / (2 ^ 256 - 1) : ℝ)
      < 1 / 2 ^ 108 ∧ 2 ^ 86 * 22389 ^ 56 < 65520 ^ 56 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The certificate of soundness_pub_tensor for the same code, with ten challenges for the 945 words. -/
theorem first_set_cert : CorrAgreeCount.Cert 65520 7621 22390 245 719 123694 ∧
    (2 ^ 10 - 1) * CorrAgreeCount.bound 65520 7621 22390 719 123694 ≤ 2 ^ 54 := by decide +kernel

/-- The tensor form at the first set, with no hypothesis on correlated agreement: e_1 < 2^-108. -/
theorem first_set_tensor [CharP E 2] (β : Module.Basis σ B K) (ε : Module.Basis α B F) (Ng : ℕ) (hN : Ng ≤ 2 ^ 19)
    (hΛ : Fintype.card Λ = 400) (h : Λ → K) (hh : Function.Injective h) (Φ : Fin 7174 → MvPolynomial ((Fin 7174 × σ) ⊕ ℕ) K)
    (hΦ : ∀ p, (Φ p).totalDegree ≤ 2) (Gm : ℕ → Row Λ σ Empty 8 415 → ℕ → K) (xr : ℕ → K)
    (Qb : Fin 415 → K[X]) (hQd : ∀ i, (Qb i).natDegree ≤ 414) (rd : (ν → K[X]) → Λ → ℕ → K)
    (UV : ν → K → K) (Dm : Finset K) (hn : Dm.card = 65520)
    (ix : Option (Option (Row Λ σ Empty 8 415)) → Idx 10) (hix : Function.Injective ix) (h0 : ix none = zero 10)
    (U : Row Λ σ Empty 8 415 → K → K) (UM : K → E)
    (Fo : Finset F) (hFo : ∀ r ∈ Fo, (minpoly K r).natDegree = 8) (Θ Γ : Finset E)
    (n1 : 2 ^ 127 ≤ Fo.card) (n2 : 2 ^ 256 - 1 ≤ Θ.card) (n3 : 2 ^ 256 - 1 ≤ Γ.card) :
    (((Fo ×ˢ Θ ×ˢ ChS Γ 10).filter fun z => ¬ (inst β ε 8 415 7174 7342 280 Ng h Φ Gm xr Qb 0).SoundV
        (fun V j => Lagrange.interpolate univ h fun l => rd V l j) Dm 22390 U UM UV z.1 z.2.1
        (fun i => tc 10 z.2.2 (ix (some (some i)))) (tc 10 z.2.2 (ix (some none)))).card : ℝ)
      / (Fo ×ˢ Θ ×ˢ ChS Γ 10).card < 1 / 2 ^ 108 := by
  have := (inst β ε 8 415 7174 7342 280 Ng h Φ Gm xr Qb 0).soundness_pub_tensor 2
    (fun V j => Lagrange.interpolate univ h fun l => rd V l j)
    (shape_pub β ε 415 7174 7342 280 Ng h Φ Gm xr Qb rd hh (by norm_num) (by norm_num) hΦ hQd) UV Dm 22390
    (show 7342 + 2 * 280 ≤ 22390 by norm_num) (by omega)
    (show Dm.card * (7342 + 280 - 1) < 22390 ^ 2 by rw [hn]; norm_num) 245 719 123694 (by rw [hn]; exact first_set_cert.1) 10 ix hix h0 U UM Fo
    (fun r hr => nodal_ne h univ r (by rw [hFo r hr]; norm_num)) Θ Γ 487
    (show 487 = Dm.card * (22390 - (7342 + 280 - 1)) / (22390 ^ 2 - Dm.card * (7342 + 280 - 1)) by rw [hn]; norm_num)
    (card_pos.1 (lt_of_lt_of_le (show 0 < 2 ^ 127 by norm_num) n1)) (card_pos.1 (lt_of_lt_of_le (show 0 < 2 ^ 256 - 1 by norm_num) n2))
    (card_pos.1 (lt_of_lt_of_le (show 0 < 2 ^ 256 - 1 by norm_num) n3))
  have fin : ((487 * 814 : ℕ) / (2 ^ 127 : ℕ) + (2 ^ 54 : ℕ) / (2 ^ 256 - 1 : ℕ)
      + (487 * 2 ^ 19 : ℕ) / (2 ^ 256 - 1 : ℕ) : ℝ) < 1 / 2 ^ 108 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; norm_num
  refine lt_of_le_of_lt (le_trans this ?_) fin
  rw [hn]
  gcongr
  · simp [hΛ]
  · exact first_set_cert.2
  · exact hN

theorem index_exists (hΛ : Fintype.card Λ = 400) (hσ : Fintype.card σ = 16) : ∃ ix : Option (Option (Row Λ σ Empty 8 415)) → Idx 10,
    Function.Injective ix ∧ ix none = zero 10 := by
  have c : ∀ l, Fintype.card (Idx l) = 2 ^ l := fun l => by
    induction l with
    | zero => rfl
    | succ l ih => exact (Fintype.card_sum (α := Idx l) (β := Idx l)).trans (by rw [ih]; ring)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Option (Option (Row Λ σ Empty 8 415)))
    (β := Idx 10) (by simp [c, hσ, hΛ])
  exact ⟨Equiv.swap (e none) (zero 10) ∘ e, (Equiv.injective _).comp e.injective, by simp⟩

/-- Honest provers exist at the sizes of the first set. With trivial gates and no glue, every assignment has one,
so equal_views_inst compares provers whose lanes differ. -/
theorem honest_exists (β : Module.Basis σ B K) (ε : Module.Basis α B F) (hΛ : Fintype.card Λ = 400) (h : Λ → K)
    (hh : Function.Injective h) (s : Row Λ σ Empty 8 415 → ℕ → K) :
    ∃ H : (inst (δ := Empty) β ε 8 415 7174 7342 280 0 h 0 0 0 (fun i => X ^ (i : ℕ)) 0).Honest (fun j => Sum.inr (Sum.inl j)) 168 0,
      ∀ R l p, H.low R (Sum.inl l) p = s (Sum.inl l) p :=
  honest β ε 8 415 7174 7342 280 0 h 0 0 0 _ 0 hh 168 rfl (by norm_num) (by norm_num) (by simp)
    (fun i => by rw [natDegree_X_pow]; omega) (by norm_num) (by rw [hΛ]) (mono_span 415) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) s (fun _ _ => map_zero _)
    (fun _ h => absurd h (Nat.not_lt_zero _)) 0 fun d => d.elim

/-- The fields of Section B exist, with 2^127 points of degree 8. -/
theorem fields_exist : ∃ (K F E : Type) (_ : Field K) (_ : Field F) (_ : Field E) (_ : Algebra (ZMod 2) K)
    (_ : Algebra (ZMod 2) F) (_ : Algebra K F) (_ : IsScalarTower (ZMod 2) K F) (_ : Algebra K E),
    Module.finrank (ZMod 2) K = 16 ∧ Module.finrank K F = 8 ∧ Module.finrank K E = 16 ∧
      ∃ Fo : Finset F, 2 ^ 127 ≤ Fo.card ∧ ∀ r ∈ Fo, (minpoly K r).natDegree = 8 := by
  let K := GaloisField 2 16
  let F := FiniteField.Extension K 2 8
  letI : Algebra (ZMod 2) F := ((algebraMap K F).comp (algebraMap (ZMod 2) K)).toAlgebra
  have fF := FiniteField.finrank_extension K 2 8
  refine ⟨K, F, FiniteField.Extension K 2 16, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, IsScalarTower.of_algebraMap_eq fun _ => rfl, inferInstance,
    GaloisField.finrank 2 (by norm_num), fF, FiniteField.finrank_extension K 2 16, ?_⟩
  letI := Fintype.ofFinite K
  letI := Fintype.ofFinite F
  have cK : Fintype.card K = 2 ^ 16 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 16 (by norm_num)
  have cF : Fintype.card F = (2 ^ 16) ^ 8 := by rw [Module.card_eq_pow_finrank (K := K), cK, fF]
  let f : (Fin 5 → K) → K[X] := fun a => ∑ i, C (a i) * X ^ (i : ℕ)
  have bad : (univ.filter fun r : F => ¬ (minpoly K r).natDegree = 8).card ≤ (2 ^ 16) ^ 5 * 4 := by
    refine le_trans (card_le_card (t := (univ.filter fun a => f a ≠ 0).biUnion
      fun a => univ.filter fun r : F => aeval r (f a) = 0) fun r hr => ?_)
      ((card_biUnion_le_card_mul _ _ 4 fun a ha => (roots_le _ (mem_filter.1 ha).2 _).trans ?_).trans
        (Nat.mul_le_mul_right 4 ((card_le_univ _).trans (by simp [cK]))))
    · have i : IsIntegral K r := Algebra.IsIntegral.isIntegral r
      have d := minpoly.degree_dvd i
      rw [fF] at d
      have d5 : (minpoly K r).natDegree < 5 := by
        have := Nat.le_of_dvd (by norm_num) d
        have := (mem_filter.1 hr).2
        generalize (minpoly K r).natDegree = k at *
        interval_cases k <;> omega
      obtain ⟨a, ha⟩ := mono_span 5 (minpoly K r) (degree_le_natDegree.trans_lt (by exact_mod_cast d5))
      exact mem_biUnion.2 ⟨a, mem_filter.2 ⟨mem_univ _, by simp only [f, ha]; exact minpoly.ne_zero i⟩,
        mem_filter.2 ⟨mem_univ _, by simp only [f, ha]; exact minpoly.aeval K r⟩⟩
    · exact natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  refine ⟨univ.filter fun r => (minpoly K r).natDegree = 8, ?_, fun r hr => (mem_filter.1 hr).2⟩
  have := card_filter_add_card_filter_not (s := (univ : Finset F)) fun r => (minpoly K r).natDegree = 8
  rw [card_univ, cF] at this
  omega

/-- Toy gates of the page's form. Bit 0 of the first symbol is the switch e, public value 7174 is a lane constant c,
and gate p says w[p,1] + c e = e v[p]. -/
noncomputable def toyGate : Fin 7174 → MvPolynomial ((Fin 7174 × Fin 16) ⊕ ℕ) K :=
  switched 7174 (fun p => MvPolynomial.X (Sum.inl (p, 1)) + MvPolynomial.X (Sum.inr 7174) * MvPolynomial.X (Sum.inl (0, 0)))
    (MvPolynomial.X (Sum.inl (0, 0)))

/-- A toy relation at the sizes of the first set: these gates with public values vv, and one glue constraint, that the
first symbols of the 400 lanes add up to zero. -/
noncomputable def toy (β : Module.Basis (Fin 16) B K) (ε : Module.Basis α B F) (h : Fin 400 → K)
    (vv : Fin 400 → ℕ → K) :=
  inst (δ := Empty) β ε 8 415 7174 7342 280 1 h toyGate
    (fun _ => Sum.elim (fun _ p => if p = 0 then 1 else 0) 0) 0 (fun i => X ^ (i : ℕ)) vv

theorem toy_deg (p : Fin 7174) : (toyGate (K := K) p).totalDegree ≤ 2 :=
  switched_deg 7174 _ _ (fun _ => (MvPolynomial.totalDegree_add _ _).trans
    (max_le (by simp) ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))) (by simp) p

theorem toy_gates (β : Module.Basis (Fin 16) B K) (ε : Module.Basis α B F) (h : Fin 400 → K)
    (hh : Function.Injective h) (vv : Fin 400 → ℕ → K) (s : Row (Fin 400) (Fin 16) Empty 8 415 → ℕ → K) :
    (toy β ε h vv).Gates s ↔ ∀ l (p : Fin 7174), algebraMap B K (β.repr (s (Sum.inl l) p) 1)
      + vv l 7174 * algebraMap B K (β.repr (s (Sum.inl l) 0) 0) = algebraMap B K (β.repr (s (Sum.inl l) 0) 0) * vv l p := by
  refine (switched_gates β ε 8 415 7174 7342 280 1 h _ _ _ _ vv _ hh s).trans ?_
  simp only [map_add, map_mul, MvPolynomial.aeval_X]
  rfl

/-- Gates with a switch cannot be written with the public values alone on the right side: the zero assignment meets
them for all public values, and another assignment only for some. -/
theorem toy_not_additive (β : Module.Basis (Fin 16) B K) (ε : Module.Basis α B F) (h : Fin 400 → K)
    (hh : Function.Injective h) :
    ¬ ∃ (G : (Row (Fin 400) (Fin 16) Empty 8 415 → ℕ → K) → Fin 400 → Fin 7174 → K)
      (rd : (Fin 400 → ℕ → K) → Fin 400 → Fin 7174 → K),
      ∀ vv s, (toy β ε h vv).Gates s ↔ ∀ l p, G s l p = rd vv l p := by
  rintro ⟨G, rd, e⟩
  have z : ∀ vv l p, G 0 l p = rd vv l p := fun vv => (e vv 0).1 ((toy_gates β ε h hh vv 0).2 (by simp))
  have a := (e 0 fun _ _ => β 0).1 ((toy_gates β ε h hh _ _).2 (by simp))
  have b := (toy_gates β ε h hh _ _).1 ((e (fun _ j => if j = 0 then 1 else 0) fun _ _ => β 0).2
    fun l p => (a l p).trans ((z _ l p).symm.trans (z _ l p))) 0 0
  simp at b

/-- Public values for the toy: every v[l,p] is 1, and the constant is 1 in the first 200 lanes and 0 in the others. -/
def toyPublic (l : Fin 400) (j : ℕ) : K := if j = 7174 ∧ 200 ≤ (l : ℕ) then 0 else 1

theorem first_set_data : ∃ (K F E : Type) (_ : Field K) (_ : Field F) (_ : Field E) (_ : Algebra (ZMod 2) K)
    (_ : Algebra (ZMod 2) F) (_ : Algebra K F) (_ : IsScalarTower (ZMod 2) K F) (_ : Algebra K E)
    (_ : Fintype K) (_ : Fintype E) (_ : Module.Basis (Fin 16) (ZMod 2) K) (_ : Module.Basis (Fin 128) (ZMod 2) F)
    (h : Fin 400 → K), Function.Injective h ∧ Fintype.card K = 2 ^ 16 ∧ Fintype.card E = 2 ^ 256 ∧
      Module.finrank K F = 8 ∧ ∃ Fo : Finset F, 2 ^ 127 ≤ Fo.card ∧ ∀ r ∈ Fo, (minpoly K r).natDegree = 8 := by
  obtain ⟨K, F, E, _, _, _, _, _, _, _, _, hK, hF, hE, Fo⟩ := fields_exist
  haveI := Module.finite_of_finrank_pos (R := ZMod 2) (M := K) (by omega)
  haveI := Module.finite_of_finrank_pos (R := K) (M := F) (by omega)
  haveI := Module.finite_of_finrank_pos (R := K) (M := E) (by omega)
  haveI := Module.Finite.trans (R := ZMod 2) K F
  haveI := Module.finite_of_finite (ZMod 2) (M := K)
  haveI := Module.finite_of_finite K (M := E)
  letI := Fintype.ofFinite K
  letI := Fintype.ofFinite E
  have cK : Fintype.card K = 2 ^ 16 := by rw [Module.card_eq_pow_finrank (K := ZMod 2), hK, ZMod.card]
  have cE : Fintype.card E = 2 ^ 256 := by rw [Module.card_eq_pow_finrank (K := K), cK, hE, ← pow_mul]
  obtain ⟨h⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 400) (β := K) (by simp [cK])
  exact ⟨K, F, E, _, _, _, _, _, _, inferInstance, inferInstance, _, _, Module.finBasisOfFinrankEq _ _ hK,
    Module.finBasisOfFinrankEq _ _ (by rw [← Module.finrank_mul_finrank (ZMod 2) K F, hK, hF]), h, h.injective,
    cK, cE, hF, Fo⟩

/-- The hypotheses of the tensor form hold together at the first set, for these gates and this glue. -/
theorem first_set_closed : ∃ (K F E : Type) (_ : Field K) (_ : Field F) (_ : Field E) (_ : Algebra (ZMod 2) K)
    (_ : Algebra (ZMod 2) F) (_ : Algebra K F) (_ : IsScalarTower (ZMod 2) K F) (_ : Algebra K E)
    (β : Module.Basis (Fin 16) (ZMod 2) K) (ε : Module.Basis (Fin 128) (ZMod 2) F) (h : Fin 400 → K)
    (Dm : Finset K) (Fo : Finset F) (Θ : Finset E)
    (ix : Option (Option (Row (Fin 400) (Fin 16) Empty 8 415)) → Idx 10),
    (∀ vv, (toy β ε h vv).Shape 407 414 400) ∧ Dm.card = 65520 ∧ 2 ^ 127 ≤ Fo.card ∧
    (∀ r ∈ Fo, (minpoly K r).natDegree = 8) ∧ Θ.card = 2 ^ 256 - 1 ∧ Function.Injective ix ∧ ix none = zero 10 ∧
    ∀ (ν : Type) (rd : (ν → K[X]) → Fin 400 → ℕ → K) UV U UM,
      (((Fo ×ˢ Θ ×ˢ ChS Θ 10).filter fun z => ¬ (toy β ε h 0).SoundV
        (fun V j => Lagrange.interpolate univ h fun l => rd V l j) Dm 22390 U UM UV z.1 z.2.1
        (fun i => tc 10 z.2.2 (ix (some (some i)))) (tc 10 z.2.2 (ix (some none)))).card : ℝ)
      / (Fo ×ˢ Θ ×ˢ ChS Θ 10).card < 1 / 2 ^ 108 := by
  obtain ⟨K, F, E, _, _, _, _, _, _, _, _, _, _, β, ε, h, hh, cK, cE, -, Fo, n1, hFo⟩ := first_set_data
  haveI : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  haveI : CharP E 2 := charP_of_injective_algebraMap (algebraMap K E).injective 2
  obtain ⟨Dm, -, hn⟩ : ∃ D ⊆ (univ : Finset K), D.card = 65520 :=
    exists_subset_card_eq (by rw [card_univ, cK]; norm_num)
  obtain ⟨ix, hix, h0⟩ := index_exists (Λ := Fin 400) (σ := Fin 16) (by simp) (by simp)
  have hΘ : (univ.erase (0 : E)).card = 2 ^ 256 - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, cE]
  have hQ : ∀ i : Fin 415, (X ^ (i : ℕ) : K[X]).natDegree ≤ 414 := fun i => by rw [natDegree_X_pow]; omega
  refine ⟨K, F, E, _, _, _, _, _, _, inferInstance, inferInstance, β, ε, h, Dm, Fo, univ.erase 0, ix, fun vv => ?_, hn, n1, hFo,
    hΘ, hix, h0, fun ν rd UV U UM => ?_⟩
  · simpa [toy] using shape (δ := Empty) β ε 8 415 7174 7342 280 1 h _
      (fun _ => Sum.elim (fun _ p => if p = 0 then 1 else 0) 0) 0 _ vv hh (by norm_num) (by norm_num) toy_deg hQ
  · unfold toy
    convert first_set_tensor β ε 1 (by norm_num) (by simp) h hh _ toy_deg _ _ _ hQ rd UV Dm hn
      ix hix h0 U UM Fo hFo _ _ n1 hΘ.ge hΘ.ge

/-- Two honest provers for these gates, this glue and these public values, which some assignments break. One has the
switch off and all symbols zero, and the other has it on. Their views at 168 points have the same distribution. -/
theorem equal_views_closed : ∃ (K F E : Type) (_ : Field K) (_ : Field F) (_ : Field E) (_ : Algebra (ZMod 2) K)
    (_ : Algebra (ZMod 2) F) (_ : Algebra K F) (_ : IsScalarTower (ZMod 2) K F) (_ : Algebra K E)
    (β : Module.Basis (Fin 16) (ZMod 2) K) (ε : Module.Basis (Fin 128) (ZMod 2) F) (h : Fin 400 → K)
    (H H' : (toy β ε h toyPublic).Honest (fun j => Sum.inr (Sum.inl j)) 168 0) (x : Fin 168 → K) (r : F),
    (∃ s, ¬ (toy β ε h toyPublic).Gates s) ∧ (∃ s, ¬ (toy β ε h toyPublic).Glue s) ∧
    (∀ R l p, H.low R (Sum.inl l) p = 0 ∧ β.repr (H'.low R (Sum.inl l) p) 0 = 1) ∧
    Function.Injective x ∧ (∀ j, x j ≠ 0) ∧ (minpoly K r).natDegree = 8 ∧
    ∀ (θ : E) cf cM, cM ≠ 0 → ∃ e : IOP.Coins _ E _ 168 ≃ IOP.Coins _ E _ 168,
      ∀ z, H.view x r θ cf cM z = H'.view x r θ cf cM (e z) := by
  obtain ⟨K, F, E, _, _, _, _, _, _, _, _, _, _, β, ε, h, hh, cK, -, hF, Fo, n1, hFo⟩ := first_set_data
  haveI := Module.finite_of_finrank_pos (R := K) (M := F) (by omega)
  haveI : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  obtain ⟨r, hr⟩ := card_pos.1 (lt_of_lt_of_le (show 0 < 2 ^ 127 by norm_num) n1)
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 168) (β := Kˣ) (by simp [Fintype.card_units, cK])
  let on : Row (Fin 400) (Fin 16) Empty 8 415 → ℕ → K :=
    Sum.elim (fun l _ => β 0 + if 200 ≤ (l : ℕ) then β 1 else 0) 0
  have glue : ∀ s, ∑ l : Fin 400, s (Sum.inl l) 0 = 0 → (toy β ε h toyPublic).Glue s := fun s e ρ _ => by
    simpa [toy, inst, Fintype.sum_sum_type] using e
  have gOn : (toy β ε h toyPublic).Gates on := (toy_gates β ε h hh _ _).2 fun l p => by
    have := p.2.ne
    by_cases c : 200 ≤ (l : ℕ) <;> simp [on, toyPublic, c, this]
  have sOn : ∑ l : Fin 400, on (Sum.inl l) 0 = 0 := by
    have c4 : ((400 : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K 2 400).2 (by norm_num)
    have c2 : ((200 : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K 2 200).2 (by norm_num)
    have n : (univ.filter fun l : Fin 400 => 200 ≤ (l : ℕ)).card = 200 := by decide +kernel
    simp only [on, Sum.elim_inl, sum_add_distrib, ← sum_filter, sum_const, card_univ, Fintype.card_fin, n,
      nsmul_eq_mul, c4, c2, zero_mul, add_zero]
  have mk := fun s hg hl => honest (δ := Empty) β ε 8 415 7174 7342 280 1 h _ _ 0 _ toyPublic hh
    168 rfl (by norm_num) (by norm_num) toy_deg (fun i => by rw [natDegree_X_pow]; omega) (by norm_num) (by simp)
    (mono_span 415) (fun _ _ _ => rfl) (fun _ _ _ => rfl) s hg (glue s hl) 0 fun d => d.elim
  obtain ⟨H, hH⟩ := mk 0 ((toy_gates β ε h hh _ _).2 (by simp)) (by simp)
  obtain ⟨H', hH'⟩ := mk on gOn sOn
  have hx : Function.Injective fun j => (x j : K) := Units.val_injective.comp x.injective
  refine ⟨K, F, E, _, _, _, _, _, _, inferInstance, _, β, ε, h, H, H', _, r,
    ⟨fun _ _ => β 1, fun g => by simpa using (toy_gates β ε h hh _ _).1 g 0 0⟩,
    ⟨fun i _ => if i = Sum.inl 0 then 1 else 0, fun g => ?_⟩, fun R l p => ⟨hH R l p, ?_⟩, hx, fun j => (x j).ne_zero,
    hFo r hr, fun θ cf cM hc => equal_views_inst β ε 8 415 7174 7342 280 1 h _ _ 0 _ toyPublic 168 rfl (by norm_num)
      (by norm_num) (by norm_num) hF 0 (fun d => d.elim) H H' _ hx (fun j => (x j).ne_zero) r (hFo r hr) θ cf cM hc⟩
  · simpa [toy, inst, Fintype.sum_sum_type] using g 0 one_pos
  · rw [hH' R l p]
    by_cases c : 200 ≤ (l : ℕ) <;> simp [on, c]

end BinaryTwoChallenge
#print axioms BinaryTwoChallenge.soundness_page
#print axioms BinaryTwoChallenge.first_set
#print axioms BinaryTwoChallenge.first_set_cert
#print axioms BinaryTwoChallenge.first_set_tensor
#print axioms BinaryTwoChallenge.honest_exists
#print axioms BinaryTwoChallenge.index_exists
#print axioms BinaryTwoChallenge.fields_exist
#print axioms BinaryTwoChallenge.toy_not_additive
#print axioms BinaryTwoChallenge.first_set_closed
#print axioms BinaryTwoChallenge.equal_views_closed
