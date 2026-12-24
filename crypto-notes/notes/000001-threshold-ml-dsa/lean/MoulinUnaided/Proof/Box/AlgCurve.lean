import MoulinUnaided.Proof.Box.AlgSpec
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Polynomial
open Common (q)
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {G : Setup}

def Wide (F : Type) [Field F] : Prop := ∀ a b : ℕ, a ≤ 128 → b ≤ 128 → (a : F) = b → a = b
theorem wide_zmod (p : ℕ) [Fact p.Prime] (hp : 128 < p) : Wide (ZMod p) := fun a b ha hb h => by
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rwa [Nat.mod_eq_of_lt (ha.trans_lt hp), Nat.mod_eq_of_lt (hb.trans_lt hp)] at this
theorem node_ne (hF : Wide F) (hG : G.Ok) (j : Party G) : node F (some j) ≠ 0 := fun h => by
  have := hF (G.point j) 0 (hG.1 j).2 (Nat.zero_le _) (by rw [Nat.cast_zero]; exact h)
  have := (hG.1 j).1
  omega
theorem node_injOn (hF : Wide F) (hG : G.Ok) (ρ : ℕ) :
    Set.InjOn (fun j : Party G => node F (some j)) (G.on ρ) := fun i hi j hj h =>
  (hG.2 ρ).1.injOn hi hj (hF _ _ (hG.1 i).2 (hG.1 j).2 h)

theorem sum_weight {P : Finset (Party G)} (hP : Set.InjOn (fun j : Party G => node F (some j)) P) (f : F[X])
    (hf : f.natDegree < #P) : ∑ j ∈ P, weight F P j * f.eval (node F (some j)) = f.eval 0 := by
  have hd : f.degree < #P := degree_le_natDegree.trans_lt (by exact_mod_cast hf)
  conv_rhs => rw [Lagrange.eq_interpolate_of_eval_eq (r := fun j => f.eval (node F (some j))) hP hd fun _ _ => rfl]
  simp only [Lagrange.interpolate_apply, Lagrange.basis, Lagrange.basisDivisor, eval_finsetSum, eval_mul, eval_prod,
    eval_C, eval_sub, eval_X, weight]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [← neg_sub (node F (some j)), inv_neg]
  ring
def lagPoly (F : Type) [Field F] (G : Setup) (ρ : ℕ) : F[X] := ∏ c ∈ G.on ρ ∩ G.C, (1 - X * C (node F (some c))⁻¹)
theorem lag_eq (ρ : ℕ) (j : Party G) : lag F ρ j = (lagPoly F G ρ).eval (node F (some j)) := by
  simp only [lag, lagPoly, eval_prod, eval_sub, eval_one, eval_mul, eval_X, eval_C]
theorem lagPoly_zero (ρ : ℕ) : (lagPoly F G ρ).eval 0 = 1 := by
  simp only [lagPoly, eval_prod, eval_sub, eval_one, eval_mul, eval_X, zero_mul, sub_zero, prod_const_one]
theorem lagPoly_degree (ρ : ℕ) : (lagPoly F G ρ).natDegree ≤ #(G.on ρ ∩ G.C) := by
  refine (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun c _ => ?_).trans_eq (by simp))
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_mul_C_le _ _).trans natDegree_X_le))
theorem lag_corrupt (hF : Wide F) (hG : G.Ok) {ρ : ℕ} {c : Party G} (hc : c ∈ G.on ρ ∩ G.C) : lag F ρ c = 0 :=
  prod_eq_zero hc (by rw [mul_inv_cancel₀ (node_ne hF hG c), sub_self])

theorem curve_corrupt (hF : Wide F) (hG : G.Ok) {ρ : ℕ} (k : V) (ψ : Fin 127 → V) {c : Party G} (hc : c ∈ G.on ρ ∩ G.C) :
    curve F ρ k ψ c = 0 := by rw [curve, lag_corrupt hF hG hc, zero_smul]
theorem curve_add (ρ : ℕ) (k k' : V) (ψ ψ' : Fin 127 → V) (j : Party G) :
    curve F ρ (k + k') (ψ + ψ') j = curve F ρ k ψ j + curve F ρ k' ψ' j := by
  simp only [curve, Pi.add_apply, smul_add, sum_add_distrib]
  abel
theorem sum_curve (hF : Wide F) (hG : G.Ok) {ρ : ℕ} (k : V) (ψ : Fin 127 → V) {P : Finset (Party G)} (hP : P ⊆ G.on ρ)
    (ht : G.t ρ ≤ #P) : ∑ j ∈ P, weight F P j • curve F ρ k ψ j = k := by
  have hi := (node_injOn hF hG ρ).mono (coe_subset.2 hP)
  have hd := lagPoly_degree (F := F) (G := G) ρ
  have hc := (hG.2 ρ).2.2.2.1
  simp only [curve, smul_add, smul_sum, smul_smul, sum_add_distrib, lag_eq]
  rw [← sum_smul, sum_weight hi _ (by omega), lagPoly_zero, one_smul, sum_comm, add_eq_left]
  refine sum_eq_zero fun e he => ?_
  have h := sum_weight hi (lagPoly F G ρ * X ^ (e.val + 1)) (by
    have := (mem_filter.1 he).2
    have := natDegree_mul_le (p := lagPoly F G ρ) (q := X ^ (e.val + 1))
    rw [natDegree_X_pow] at this
    omega)
  simp only [eval_mul, eval_pow, eval_X, zero_pow (Nat.succ_ne_zero _), mul_zero] at h
  rw [← sum_smul, h, zero_smul]
theorem curvesOn (hF : Wide F) : CurvesOn F := fun G ρ V _ _ hG =>
  ⟨fun k ψ c hc => curve_corrupt hF hG k ψ hc, curve_add ρ, fun k ψ P hP ht => by
    refine (sum_subset sdiff_subset fun j hj hn => ?_).trans (sum_curve hF hG k ψ hP ht)
    have hc : j ∈ G.C := by_contra fun h => hn (mem_sdiff.2 ⟨hj, h⟩)
    rw [curve_corrupt hF hG k ψ (mem_inter.2 ⟨hP hj, hc⟩), smul_zero]⟩
theorem prime_q : q.Prime := by norm_num
theorem curves : Curves :=
  haveI := Fact.mk prime_q
  ⟨curvesOn (wide_zmod Moulin.P (by norm_num)), curvesOn (wide_zmod q (by norm_num))⟩
end MoulinUnaided.Box
