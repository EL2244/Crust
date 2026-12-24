import Gyre.Engine.Proof.CarryDefs
import Gyre.Engine.Proof.Points
/-! # Two sharings that agree on the padded corrupt set -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup}

/-- Two polynomials of degree at most f that agree on the padded set differ by a multiple of one fixed polynomial. -/
theorem eval_of_padded (hp : p.Ok) {P P' : Fq[X]} (h : P.natDegree ≤ p.f) (h' : P'.natDegree ≤ p.f)
    (hc : ∀ c ∈ p.padded, P.eval (point c) = P'.eval (point c)) (j : Party p) :
    P.eval (point j) = P'.eval (point j) + (∏ c ∈ p.padded, (1 - point j * (point c)⁻¹)) * (P.eval 0 - P'.eval 0) := by
  have hoff : ∀ x : Fq, (offPoly p).eval x = ∏ c ∈ p.padded, (1 - x * (point c)⁻¹) := by
    intro x; unfold offPoly; rw [eval_prod]; refine prod_congr rfl fun c _ => ?_
    rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_comm]
  let Q : Fq[X] := P - P' - C (P.eval 0 - P'.eval 0) * offPoly p
  have hQ : Q = 0 := by
    have hdeg : Q.natDegree ≤ p.f := by
      refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le h h')) ?_)
      exact (natDegree_C_mul_le _ _).trans (offPoly_natDegree hp)
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q (insert 0 (p.padded.image point)) ?_ ?_
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · simp [Q, hoff]
      · obtain ⟨c, hc', rfl⟩ := mem_image.1 hx
        have : ∏ c' ∈ p.padded, (1 - point c * (point c')⁻¹) = 0 :=
          prod_eq_zero hc' (by rw [mul_inv_cancel₀ (point_ne_zero hp.1 c), sub_self])
        simp [Q, hoff, this, hc c hc']
    · rw [card_insert_of_notMem, card_image_of_injective _ (point_injective hp.1), (padded_spec hp).2]
      · omega
      · intro hx; obtain ⟨c, -, hc⟩ := mem_image.1 hx; exact point_ne_zero hp.1 c hc
  have := congrArg (eval (point j)) hQ
  simp only [Q, eval_sub, eval_mul, eval_C, hoff, eval_zero] at this
  linear_combination this

/-- Lagrange interpolation at 0. -/
theorem sum_weight_eval (hN : p.N ≤ 128) (G : Finset (Party p)) {P : Fq[X]} (h : P.natDegree < #G) :
    ∑ a ∈ G, weight G a * P.eval (point a) = P.eval 0 := by
  have hinj : Set.InjOn (point (p := p)) G := (point_injective hN).injOn
  have hP : P = Lagrange.interpolate G point fun a => P.eval (point a) :=
    Lagrange.eq_interpolate hinj (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h))
  conv_rhs => rw [hP]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_congr rfl fun a ha => ?_
  rw [eval_mul, eval_C, mul_comm, Lagrange.basis, eval_prod, weight]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have hne : point i - point a ≠ 0 := sub_ne_zero.2 fun h => (ne_of_mem_erase hi) (point_injective hN h)
  have hne' : point a - point i ≠ 0 := fun h => hne (by linear_combination -h)
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
  field_simp
  ring

variable {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
theorem rowPoly_padded {ω₁ ω₂ : Coins p} {c : Party p} (hc : ∀ m t, (ω₁.of m t).at c = (ω₂.of m t).at c) (M h i t) :
    (rowPoly ω₁ M h i t).eval (point c) = (rowPoly ω₂ M h i t).eval (point c) := by
  unfold rowPoly
  split
  · split
    · rfl
    · simp only [Poly.eval_poly, trim]; split <;> simp [hc]
  · simp only [Poly.eval_poly, trim]; split <;> simp [hc]
theorem tapePoly_padded {ω₁ ω₂ : Coins p} {c : Party p} (hc : ∀ m t, (ω₁.of m t).at c = (ω₂.of m t).at c) (M D h x) :
    (tapePoly ω₁ M D h x).eval (point c) = (tapePoly ω₂ M D h x).eval (point c) := by
  unfold tapePoly
  simp only [eval_finsetSum, eval_mul, eval_C]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  unfold nth
  split
  · exact rowPoly_padded hc ..
  · rfl
theorem run_eval (hN : Natural) (G : Γ.Good) (n) (task : Task p) (s1 : Vec 5 Fq[X]) (τ : ℕ → Fq[X]) (x : Fq) (V : View p) :
    (programIn Γ H E n (fun i => (s1 i).eval x) (fun i => (τ i).eval x) task).run V =
      (((programIn Γ H E n s1 τ task).run V).1.map (eval x), ((programIn Γ H E n s1 τ task).run V).2) := by
  obtain ⟨h1, -, h3⟩ := hN p Γ G H E n task
  have := h1 Fq[X] Fq (Polynomial.aeval x) s1 τ
  have e : (⇑(Polynomial.aeval x : Fq[X] →ₐ[Fq] Fq)) = eval x := by funext P; simp [coe_aeval_eq_eval]
  rw [e] at this
  rw [← h3, ← this]; rfl
theorem keyPoly_padded (hN : Natural) (G : Γ.Good) {ω₁ ω₂ : Coins p} {c : Party p}
    (hc : ∀ m t, (ω₁.of m t).at c = (ω₂.of m t).at c) (name : Name p) (i) :
    (keyPoly Γ H E ω₁ name i).eval (point c) = (keyPoly Γ H E ω₂ name i).eval (point c) := by
  unfold keyPoly
  rcases name.view with _ | ⟨e, V⟩
  · rfl
  rcases e with ⟨D, h⟩ | _ | _ | _ | _ | _ | _
  rotate_left
  iterate 6 rfl
  · dsimp only
    have h1 := run_eval (H := H) (E := E) hN G (size (.keygen, name.members) D) .keygen 0 (tapePoly ω₁ name.members D h) (point c) V
    have h2 := run_eval (H := H) (E := E) hN G (size (.keygen, name.members) D) .keygen 0 (tapePoly ω₂ name.members D h) (point c) V
    simp only [tapePoly_padded hc] at h1
    have h3 := congrArg Prod.fst (h1.symm.trans h2)
    dsimp only at h3
    revert h3
    generalize ((programIn Γ H E _ 0 (tapePoly ω₁ name.members D h) Task.keygen).run V).1 = a
    generalize ((programIn Γ H E _ 0 (tapePoly ω₂ name.members D h) Task.keygen).run V).1 = b
    intro h3
    cases a <;> cases b <;> simp only [Plan.map, reduceCtorEq, Plan.store.injEq] at h3 <;> try rfl
    exact congrFun h3.2.2 i
/-- The programs on the two sharings have the same image at each padded point. -/
theorem sharing_padded (hN : Natural) (G : Γ.Good) {ω₁ ω₂ : Coins p} {c : Party p}
    (hc : ∀ m t, (ω₁.of m t).at c = (ω₂.of m t).at c) (sid : Sid p) (V : View p) :
    (sharing Γ H E ω₁ sid V).1.map (eval (point c)) = (sharing Γ H E ω₂ sid V).1.map (eval (point c)) := by
  unfold sharing
  split
  · rename_i D h V
    have h1 := run_eval (H := H) (E := E) hN G (size sid D) sid.1 (sid.1.keyPoly Γ H E ω₁) (tapePoly ω₁ sid.2 D h) (point c) V
    have h2 := run_eval (H := H) (E := E) hN G (size sid D) sid.1 (sid.1.keyPoly Γ H E ω₂) (tapePoly ω₂ sid.2 D h) (point c) V
    have hk : (fun i => (sid.1.keyPoly Γ H E ω₁ i).eval (point c)) = fun i => (sid.1.keyPoly Γ H E ω₂ i).eval (point c) := by
      funext i
      cases sid.1 with
      | keygen => rfl
      | sign name w B => exact keyPoly_padded hN G hc name i
    simp only [tapePoly_padded hc, hk] at h1
    exact congrArg Prod.fst (h1.symm.trans h2)
  · rfl
end Gyre.Engine
