import IncrementalProofs.ChosenParameters
/-! Small claims: parameter inequalities, encoding of polynomials, the design. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs

theorem parLg_lt (k lam l : ℕ) (hk : 1 ≤ k) : 2 ^ parLg k lam l < 2 * (2 * 2 ^ lam * parE k lam l) := by
  have he : 1 ≤ parE k lam l := le_trans (Nat.mul_pos hk (by positivity)) (Nat.le_add_right _ _)
  have h1 : 1 < 2 * 2 ^ lam * parE k lam l := by
    have : 1 ≤ 2 ^ lam * parE k lam l := Nat.mul_pos (by positivity) he
    rw [mul_assoc]; omega
  have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
  have hp := Nat.clog_pos (b := 2) (by norm_num) h1
  unfold parLg
  rw [← Nat.succ_pred_eq_of_pos hp, pow_succ]; omega

/-- L Del < 2^a* < 4L(e+1)^4 and D+2 ≤ 2^a* -/
theorem par_bounds {k lam : ℕ} (l : ℕ) (hk : 6 ≤ k) (h : 1 ≤ lam) :
    2 ^ lam * 2 ^ parLg k lam l < 2 ^ ((parA k lam l + 1) * lam) ∧
    2 ^ ((parA k lam l + 1) * lam) < 4 * 2 ^ lam * (parE k lam l + 1) ^ 4 ∧
    parD k lam l + 2 ≤ 2 ^ ((parA k lam l + 1) * lam) := by
  have sp := parA_spec k l h
  have up : (parE k lam l + 1) ^ 4 ≤ 2 ^ ((parA k lam l + 1) * lam) :=
    calc _ = ((parE k lam l + 1) ^ 2) ^ 2 := by ring
      _ ≤ (2 ^ ((parA k lam l + 1) * lam / 2)) ^ 2 := Nat.pow_le_pow_left sp 2
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL : 2 * 2 ^ lam ≤ parE k lam l := (Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_add_right _ _)
  have L1 : 1 ≤ 2 ^ lam := Nat.one_le_two_pow
  refine ⟨lt_of_lt_of_le ?_ up, ?_, le_trans ?_ up⟩
  · have := parLg_lt k lam l (by omega)
    generalize parE k lam l = e at *
    generalize 2 ^ parLg k lam l = Del at *
    generalize 2 ^ lam = L at *
    calc L * Del ≤ L * (2 * (2 * L * e)) := Nat.mul_le_mul_left _ this.le
      _ = (2 * L) * (2 * L) * e := by ring
      _ ≤ e * e * e := by gcongr
      _ < (e + 1) ^ 4 := by nlinarith [Nat.zero_le (e ^ 4), Nat.zero_le (e ^ 3), Nat.zero_le (e ^ 2)]
  · rcases hA : parA k lam l with _ | A
    · have : 1 ≤ (parE k lam l + 1) ^ 4 := Nat.pow_pos (by omega)
      rw [zero_add, one_mul]; nlinarith
    · have hn : ¬ (parE k lam l + 1) ^ 2 ≤ 2 ^ ((A+1) * lam / 2) :=
        Nat.notMem_of_lt_sInf (s := {A | (parE k lam l + 1) ^ 2 ≤ 2 ^ ((A+1) * lam / 2)})
          (by rw [show sInf _ = A + 1 from hA]; omega)
      calc 2 ^ ((A+1+1) * lam) ≤ 2 ^ (2 + lam + (A+1) * lam / 2 * 2) :=
            Nat.pow_le_pow_right (by norm_num) (by rw [Nat.add_one_mul (A+1)]; omega)
        _ = 4 * 2 ^ lam * (2 ^ ((A+1) * lam / 2)) ^ 2 := by rw [pow_add, pow_add, pow_mul]; rfl
        _ < 4 * 2 ^ lam * ((parE k lam l + 1) ^ 2) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (not_le.1 hn) (by norm_num)) (by omega)
        _ = _ := by ring
  · have h1 : Nat.log 2 (4*k) ≤ 4 * k := Nat.log_le_self _ _
    have h2 : lam ≤ 2 ^ lam := Nat.lt_two_pow_self.le
    have h3 : 4 * k ^ 2 * l ≤ parE k lam l := Nat.le_add_left _ _
    have h4 : parD k lam l ≤ 2 * (parE k lam l * parE k lam l) :=
      calc _ ≤ l * 2 ^ lam * (4 * k) ^ 2 := by unfold parD; gcongr
        _ = 2 * ((4 * k ^ 2 * l) * (2 * 2 ^ lam)) := by ring
        _ ≤ _ := by gcongr
    generalize parE k lam l = e at *
    nlinarith [Nat.zero_le (e ^ 4), Nat.zero_le (e ^ 3), Nat.zero_le (e ^ 2)]

variable {K : Type} [Field K] [Fintype K] {V : Type} [AddCommGroup V] [Module K V]
/-- values at d+1 distinct points encode coefficient vectors one to one -/
theorem values_bij [Finite V] {d : ℕ} (x : Fin (d+1) → K) (hx : Function.Injective x) :
    Function.Bijective (fun (p : Fin (d+1) → V) i => ev p (x i)) := by
  refine Finite.injective_iff_bijective.1 fun p q h => by_contra fun hn => ?_
  have := (Finset.card_le_card (s := Finset.univ.image x) fun y hy => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, congrFun h i⟩).trans (card_ev_eq hn)
  rw [Finset.card_image_of_injective _ hx] at this
  simp at this

/-- the design: graphs of different polynomials of degree ≤ d on n points -/
theorem design {d : ℕ} (U : Finset K) {p q : Fin (d+1) → K} (h : p ≠ q) :
    (U.image fun u => (u, ev p u)).card = U.card ∧
    ((U.image fun u => (u, ev p u)) ∩ U.image fun u => (u, ev q u)).card ≤ d := by
  refine ⟨Finset.card_image_of_injective _ fun _ _ e => (Prod.mk.inj e).1,
    le_trans (Finset.card_le_card_of_injOn Prod.fst ?_ ?_) (card_ev_eq (K := K) h)⟩
  · intro z hz
    simp only [Finset.coe_inter, Finset.coe_image, Set.mem_inter_iff, Set.mem_image] at hz
    obtain ⟨⟨u, -, rfl⟩, u', -, e⟩ := hz
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    simp [e]
  · intro z hz z' hz' e
    simp only [Finset.coe_inter, Finset.coe_image, Set.mem_inter_iff, Set.mem_image] at hz hz'
    obtain ⟨⟨u, -, rfl⟩, -⟩ := hz
    obtain ⟨⟨u', -, rfl⟩, -⟩ := hz'
    obtain rfl : u = u' := e
    rfl

#print axioms par_bounds
#print axioms values_bij
#print axioms design
end IncrementalProofs
