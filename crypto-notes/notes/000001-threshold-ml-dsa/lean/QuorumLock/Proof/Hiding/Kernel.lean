import QuorumLock.Proof.Hiding.Trees
import QuorumLock.Statement.Dealt
/-! # Polynomials with given rows and columns at the corrupt parties -/
open Finset Polynomial
open scoped BigOperators ENNReal Classical
namespace QuorumLock
open Shared.QueryTrees

variable {P : Params}

noncomputable def Zp (P : Params) : P.F[X] := ∏ c ∈ P.Corrupt, (X - C (P.x c))
theorem Zp_monic : (Zp P).Monic := monic_prod_X_sub_C _ _
theorem Zp_deg : (Zp P).natDegree = P.g := by
  unfold Zp; rw [natDegree_prod_of_monic _ _ fun c _ => monic_X_sub_C _]; simp [Params.g]
theorem Zp_eval (y : P.F) : (Zp P).eval y = P.Z y := by simp [Zp, Params.Z, eval_prod]

theorem eval_ofFn {N : ℕ} (p : Fin N → P.F) (a : P.F) : (ofFn N p).eval a = evalAt p a := by
  rw [ofFn_eq_sum_monomial, eval_finsetSum]; simp [evalAt]

noncomputable def zc (P : Params) (d N : ℕ) : (Fin d → P.F) →ₗ[P.F] (Fin N → P.F) :=
  toFn N ∘ₗ LinearMap.mulLeft P.F (Zp P) ∘ₗ ofFn d

section one
variable {d N : ℕ} (hd : 1 ≤ d) (hN : N = d + P.g)
include hd hN

theorem ofFn_zc (r : Fin d → P.F) : ofFn N (zc P d N r) = Zp P * ofFn d r := by
  refine ofFn_comp_toFn_eq_id_of_natDegree_lt (p := Zp P * ofFn d r) (natDegree_mul_le.trans_lt ?_)
  have := ofFn_natDegree_lt hd r
  rw [Zp_deg]; omega

theorem ev_zc (r : Fin d → P.F) (a : P.F) : evalAt (zc P d N r) a = P.Z a * evalAt r a := by
  rw [← eval_ofFn, ofFn_zc hd hN, eval_mul, Zp_eval, eval_ofFn]

theorem zc_inj : Function.Injective (zc P d N) := fun r r' h => by
  have := (ofFn_zc hd hN r).symm.trans ((congrArg (ofFn N) h).trans (ofFn_zc hd hN r'))
  exact injective_ofFn d (mul_left_cancel₀ Zp_monic.ne_zero this)

theorem zc_surj (p : Fin N → P.F) (hp : ∀ c ∈ P.Corrupt, evalAt p (P.x c) = 0) : ∃ r, zc P d N r = p := by
  obtain ⟨s, hs⟩ : Zp P ∣ ofFn N p :=
    Finset.prod_dvd_of_coprime (fun a _ b _ h => pairwise_coprime_X_sub_C P.x_inj h)
      fun c hc => dvd_iff_isRoot.2 (by rw [IsRoot, eval_ofFn, hp c hc])
  have hdeg : s.natDegree < d := by
    by_cases h0 : s = 0
    · rw [h0, natDegree_zero]; omega
    · have h1 := ofFn_natDegree_lt (n := N) (by omega) p
      rw [hs, natDegree_mul Zp_monic.ne_zero h0, Zp_deg] at h1; omega
  refine ⟨toFn d s, injective_ofFn N ?_⟩
  rw [ofFn_zc hd hN, ofFn_comp_toFn_eq_id_of_natDegree_lt hdeg, hs]
end one

theorem ev_lin {d N E : ℕ} (R : Fin d → Fin E → P.F) (l : Fin N) (b : P.F) :
    evalAt (fun τ => zc P d N (fun l' => R l' τ) l) b = zc P d N (fun l' => evalAt (R l') b) l := by
  have : (fun l' => evalAt (R l') b) = ∑ τ : Fin E, b ^ (τ : ℕ) • fun l' => R l' τ := by
    funext l'; simp [evalAt, mul_comm]
  rw [this, map_sum]; simp [evalAt, mul_comm, -smul_eq_mul, map_smul]; rfl

theorem Z_corrupt {c : P.Party} (hc : c ∈ P.Corrupt) : P.Z (P.x c) = 0 := Finset.prod_eq_zero hc (sub_self _)

noncomputable def zz (φ : P.Free) : Polys P := fun k l τ =>
  zc P P.D (P.N - P.f) (fun l' => zc P P.E (P.f + 1) (φ k l') τ) l

theorem ev_add {N : ℕ} (p r : Fin N → P.F) (a : P.F) : evalAt (fun l => p l + r l) a = evalAt p a + evalAt r a := by
  simp [evalAt, add_mul, Finset.sum_add_distrib]
theorem ev_sub {N : ℕ} (p r : Fin N → P.F) (a : P.F) : evalAt (fun l => p l - r l) a = evalAt p a - evalAt r a := by
  simp [evalAt, sub_mul, Finset.sum_sub_distrib]

section two
variable (hn : 3 * P.f + 1 ≤ P.N) (hg : P.g ≤ P.f)
include hn hg

theorem hD1 : 1 ≤ P.D ∧ P.N - P.f = P.D + P.g := by unfold Params.D; omega
omit hn in
theorem hE1 : 1 ≤ P.E ∧ P.f + 1 = P.E + P.g := by unfold Params.E; omega

theorem asFunctions_zz (Ψ : Polys P) (φ : P.Free) : asFunctions (Ψ + zz φ) = P.Phi (asFunctions Ψ) φ := by
  funext k a b
  have e : ∀ Φ : Polys P, asFunctions Φ k a b = evalAt (fun τ => evalAt (fun l => Φ k l τ) a) b := fun Φ => by
    simp only [asFunctions, evalAt, Finset.sum_mul]; exact Finset.sum_comm
  have h : asFunctions (zz φ) k a b = P.Z a * P.Z b * ∑ l, ∑ τ, φ k l τ * a ^ (l : ℕ) * b ^ (τ : ℕ) := by
    rw [e]
    have h1 : ∀ τ, evalAt (fun l => zz φ k l τ) a = P.Z a * evalAt (fun l' => zc P P.E (P.f + 1) (φ k l') τ) a :=
      fun τ => ev_zc (hD1 hn hg).1 (hD1 hn hg).2 _ a
    have h2 := fun l' => ev_zc (hE1 hg).1 (hE1 hg).2 (φ k l') b
    simp only [h1]
    simp only [evalAt] at h2 ⊢
    calc _ = ∑ l' : Fin P.D, P.Z a * a ^ (l' : ℕ) * ∑ τ, zc P P.E (P.f + 1) (φ k l') τ * b ^ (τ : ℕ) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          simp only [h2, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  unfold Params.Phi
  rw [← h]
  simp [asFunctions, add_mul, Finset.sum_add_distrib]

theorem same_zz (Ψ : Polys P) (φ : P.Free) : Same Ψ (Ψ + zz φ) := by
  intro k c hc
  refine ⟨fun τ => ?_, fun l => ?_⟩
  · have := ev_zc (hD1 hn hg).1 (hD1 hn hg).2 (fun l' => zc P P.E (P.f + 1) (φ k l') τ) (P.x c)
    rw [Z_corrupt hc, zero_mul] at this
    exact (ev_add (fun l => Ψ k l τ) (fun l => zz φ k l τ) _).trans (by rw [show evalAt (fun l => zz φ k l τ) (P.x c) = 0 from this, add_zero])
  · have h0 : evalAt (zz φ k l) (P.x c) = 0 := by
      refine (ev_lin (fun l' => zc P P.E (P.f + 1) (φ k l')) l _).trans ?_
      simp only [ev_zc (hE1 hg).1 (hE1 hg).2, Z_corrupt hc, zero_mul]
      exact congrFun (map_zero (zc P P.D (P.N - P.f))) l
    exact (ev_add (Ψ k l) (zz φ k l) _).trans (by rw [h0, add_zero])

theorem kernel_bij (Ψ : Polys P) :
    Function.Bijective fun φ : P.Free => (⟨Ψ + zz φ, same_zz hn hg Ψ φ⟩ : {Φ : Polys P // Same Ψ Φ}) := by
  obtain ⟨d1, d2⟩ := hD1 hn hg
  obtain ⟨e1, e2⟩ := hE1 hg
  constructor
  · intro φ φ' h
    have h1 : zz φ = zz φ' := add_left_cancel (congrArg Subtype.val h)
    funext k l'
    refine zc_inj e1 e2 (funext fun τ => ?_)
    exact congrFun (zc_inj d1 d2 (funext fun l => congrFun (congrFun (congrFun h1 k) l) τ)) l'
  · rintro ⟨Φ, hΦ⟩
    have s1 : ∀ k τ, ∃ r, zc P P.D (P.N - P.f) r = fun l => Φ k l τ - Ψ k l τ := fun k τ =>
      zc_surj d1 d2 _ fun c hc => by rw [ev_sub, (hΦ k c hc).1 τ, sub_self]
    choose R hR using s1
    have s2 : ∀ k l', ∃ r, zc P P.E (P.f + 1) r = fun τ => R k τ l' := fun k l' =>
      zc_surj e1 e2 _ fun c hc => by
        have : zc P P.D (P.N - P.f) (fun l' => evalAt (fun τ => R k τ l') (P.x c)) = zc P P.D (P.N - P.f) 0 := by
          rw [map_zero]
          funext l
          rw [← ev_lin (fun l' τ => R k τ l') l]
          simp only [hR]
          exact (ev_sub (Φ k l) (Ψ k l) _).trans (by rw [(hΦ k c hc).2 l, sub_self]; rfl)
        exact congrFun (zc_inj d1 d2 this) l'
    choose φ hφ using s2
    refine ⟨φ, Subtype.ext ?_⟩
    funext k l τ
    simp only [Pi.add_apply, zz, hφ, hR]
    abel

theorem kernel_uniform (Ψ : Polys P) (G : P.Known → ℝ≥0∞) :
    Ex (unif {Φ : Polys P // Same Ψ Φ}) (fun Φ => G (asFunctions Φ.1)) = Ex (unif P.Free) fun φ => G (P.Phi (asFunctions Ψ) φ) := by
  rw [← Ex_unif_equiv (Equiv.ofBijective _ (kernel_bij hn hg Ψ))]
  exact Ex_congr _ fun φ => congrArg G (asFunctions_zz hn hg Ψ φ)
end two

end QuorumLock
