import Reshare.Statement.Shift

/-! The change of variables behind the claim on secrecy, and interpolation for correctness. -/

namespace Reshare.Shift

open Polynomial

variable {F P : Type} [Field F] [DecidableEq P] (p : Plan F P)

theorem poly_add {d : ℕ} (c c' : Fin d → F) (y : F) : poly (c + c') y = poly c y + poly c' y := by
  simp [poly, add_mul, Finset.sum_add_distrib]

theorem poly_smul {d : ℕ} (a : F) (c : Fin d → F) (y : F) : poly (a • c) y = a * poly c y := by
  simp [poly, Finset.mul_sum, mul_assoc]

/-- The higher coefficients of a polynomial. -/
def higher (d : ℕ) (L : F[X]) : Fin d → F := fun m => L.coeff (m.val + 1)

theorem poly_higher {d : ℕ} {L : F[X]} (h : L.natDegree ≤ d) (y : F) :
    poly (higher d L) y = L.eval y - L.eval 0 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h) y, Finset.sum_range_succ', ← coeff_zero_eq_eval_zero]
  simp only [poly, higher, pow_zero, mul_one, add_sub_cancel_right]
  exact Fin.sum_univ_eq_sum_range (fun m => L.coeff (m + 1) * y ^ (m + 1)) d

/-- The polynomial with the given higher coefficients. -/
noncomputable def asPoly {d : ℕ} (c : Fin d → F) : F[X] := ∑ m, C (c m) * X ^ (m.val + 1)

theorem eval_asPoly {d : ℕ} (c : Fin d → F) (y : F) : (asPoly c).eval y = poly c y := by
  simp [asPoly, poly, eval_finsetSum]

theorem natDegree_asPoly {d : ℕ} (c : Fin d → F) : (asPoly c).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.succ_le_of_lt m.isLt)

theorem poly_zero {d : ℕ} (c : Fin d → F) : poly c 0 = 0 := by simp [poly]

theorem interpolate_zero {S : Finset P} {L : F[X]} (h : L.natDegree < S.card) :
    ∑ j ∈ S, weight p S j * L.eval (p.x j) = L.eval 0 := by
  have hd : L.degree < S.card := lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h)
  conv_rhs => rw [Lagrange.eq_interpolate p.x_injective.injOn hd]
  simp [weight, Lagrange.interpolate_apply, eval_finsetSum, mul_comm]

/-- Each sharing lies on a polynomial of its degree whose value at 0 is the secret. -/
theorem share_on_poly (s : F) (ω : Coins p) (k : ℕ) (hk : k ≤ p.runs) :
    ∃ Q : F[X], Q.natDegree ≤ p.degree k ∧ Q.eval 0 = s ∧ ∀ i, share p s ω k i = Q.eval (p.x i) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      refine ⟨C s + asPoly ω.1, ?_, by simp [eval_asPoly, poly_zero], fun i => ?_⟩
      · exact (natDegree_add_le _ _).trans (by simpa using natDegree_asPoly ω.1)
      · rw [share]; simp [eval_asPoly]
    | succ r =>
      have h : r < p.runs := hk
      obtain ⟨Q, hQ, h0, hs⟩ :=
        ih (p.source r) (Nat.lt_succ_of_le (p.source_le r)) ((p.source_le r).trans h.le)
      have sum : ∑ j ∈ p.dealers r, weight p (p.dealers r) j * share p s ω (p.source r) j = s := by
        simp only [hs]
        rw [interpolate_zero p (lt_of_le_of_lt hQ (p.enough r h)), h0]
      refine ⟨C s + ∑ j ∈ p.dealers r, asPoly (ω.2 ⟨r, h⟩ j), ?_, ?_, fun i => ?_⟩
      · refine (natDegree_add_le _ _).trans ?_
        simpa using natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_asPoly (ω.2 ⟨r, h⟩ j)
      · simp [eval_finsetSum, eval_asPoly, poly_zero]
      · rw [share, dif_pos h, Finset.sum_add_distrib, sum]
        simp [eval_finsetSum, eval_asPoly]

theorem keeps : Keeps := by
  intro F P _ _ p s ω k S hk hS
  obtain ⟨Q, hQ, h0, hs⟩ := share_on_poly p s ω k hk
  simp only [hs]
  rw [interpolate_zero p (lt_of_le_of_lt hQ hS), h0]

/-- The polynomial that is 1 at 0 and vanishes on the points of E. -/
noncomputable def vanish (E : Finset P) : F[X] := ∏ i ∈ E, (1 - C (p.x i)⁻¹ * X)

omit [DecidableEq P] in
theorem vanish_zero (E : Finset P) : (vanish p E).eval 0 = 1 := by simp [vanish, eval_prod]

omit [DecidableEq P] in
theorem vanish_mem {E : Finset P} {i : P} (h : i ∈ E) : (vanish p E).eval (p.x i) = 0 := by
  rw [vanish, eval_prod]
  exact Finset.prod_eq_zero h (by simp [p.x_ne_zero i])

omit [DecidableEq P] in
theorem natDegree_vanish (E : Finset P) : (vanish p E).natDegree ≤ E.card := by
  refine (natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  refine (natDegree_sub_le _ _).trans ?_
  simpa using (natDegree_C_mul_le _ _).trans natDegree_X_le

/-- The translation of the coins for exposed sets E and a change δ of the secret. -/
noncomputable def offset (E : ℕ → Finset P) (δ : F) : Coins p :=
  (δ • higher _ (vanish p (E 0)),
    fun r j => (weight p (p.dealers r) j * (δ * (vanish p (E (p.source r))).eval (p.x j))) •
      higher _ (vanish p (E (r.val + 1))))

variable {p} {E : ℕ → Finset P}

omit [DecidableEq P] in
theorem poly_vanish (hE : ∀ k, (E k).card ≤ p.degree k) (k : ℕ) (y : F) :
    poly (higher (p.degree k) (vanish p (E k))) y = (vanish p (E k)).eval y - 1 := by
  rw [poly_higher ((natDegree_vanish p _).trans (hE k)), vanish_zero]

theorem share_offset (hE : ∀ k, (E k).card ≤ p.degree k) (s δ : F) (ω : Coins p) (k : ℕ)
    (hk : k ≤ p.runs) (i : P) :
    share p (s + δ) (ω + offset p E δ) k i
      = share p s ω k i + δ * (vanish p (E k)).eval (p.x i) := by
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    cases k with
    | zero =>
      rw [share, share]
      simp only [offset, Prod.fst_add, poly_add, poly_smul, poly_vanish hE]
      ring
    | succ r =>
      have h : r < p.runs := hk
      have hs := ih (p.source r) (Nat.lt_succ_of_le (p.source_le r)) ((p.source_le r).trans h.le)
      have one := interpolate_zero p (S := p.dealers r) (L := vanish p (E (p.source r)))
        (lt_of_le_of_lt ((natDegree_vanish p _).trans (hE _)) (p.enough r h))
      rw [vanish_zero] at one
      rw [share, share, dif_pos h, dif_pos h]
      have : δ * (vanish p (E (r + 1))).eval (p.x i) = ∑ j ∈ p.dealers r,
          weight p (p.dealers r) j * (vanish p (E (p.source r))).eval (p.x j) *
            (δ * (vanish p (E (r + 1))).eval (p.x i)) := by
        rw [← Finset.sum_mul, one, one_mul]
      rw [this, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hs]
      simp only [offset, Prod.snd_add, Pi.add_apply, poly_add, poly_smul, poly_vanish hE]
      ring

theorem view_offset (hE : ∀ k, (E k).card ≤ p.degree k) (s δ : F) (ω : Coins p) (a : Place p)
    (ha : a.2 ∈ E a.1.val) : view p (s + δ) (ω + offset p E δ) a = view p s ω a := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [view]
    rw [share_offset hE s δ ω _ (Nat.lt_succ_iff.mp a.1.isLt), vanish_mem p ha, mul_zero, add_zero]
  · funext r j
    simp only [view]
    split
    · next c =>
      have hz : (vanish p (E (r.val + 1))).eval (p.x a.2) = 0 := vanish_mem p (c.1 ▸ ha)
      rw [point, point, share_offset hE s δ ω _ ((p.source_le r).trans r.isLt.le)]
      simp only [offset, Prod.snd_add, Pi.add_apply, poly_add, poly_smul, poly_vanish hE, hz]
      ring
    · rfl
  · funext r
    simp only [view]
    split
    · next c =>
      have hz : (vanish p (E (p.source r))).eval (p.x a.2) = 0 := vanish_mem p (c.1 ▸ ha)
      simp [offset, hz]
    · rfl

theorem transcript_congr {A V : Type} (next : List (A × V) → A) (see see' : A → V) (n : ℕ) :
    ∀ τ, (∀ e ∈ τ, see' e.1 = see e.1) → transcript next see n = τ → transcript next see' n = τ := by
  induction n with
  | zero => intro τ _ h; exact h
  | succ n ih =>
    intro τ hτ h
    subst h
    have tail := ih _ (fun e he => hτ e (List.mem_cons_of_mem _ he)) rfl
    have head := hτ _ List.mem_cons_self
    simp only [transcript, tail] at head ⊢
    rw [head]

theorem mem_exposed {τ : List (Place p × View p)} {e : Place p × View p} (he : e ∈ τ) :
    e.1.2 ∈ exposed p τ e.1.1.val := by
  simp only [exposed, List.mem_toFinset, List.mem_map, List.mem_filter]
  exact ⟨e, ⟨he, by simp⟩, rfl⟩

theorem hides : Hides := by
  intro F P _ _ _ _ p next n τ hE s s'
  obtain ⟨δ, rfl⟩ : ∃ δ, s' = s + δ := ⟨s' - s, by ring⟩
  have same : ∀ ω, ∀ e ∈ τ,
      view p (s + δ) (ω + offset p (exposed p τ) δ) e.1 = view p s ω e.1 :=
    fun ω e he => view_offset hE s δ ω e.1 (mem_exposed he)
  classical
  unfold count
  refine Finset.card_equiv (Equiv.addRight (offset p (exposed p τ) δ)) fun ω => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_addRight]
  exact ⟨transcript_congr next _ _ n τ (same ω),
    transcript_congr next _ _ n τ fun e he => (same ω e he).symm⟩

end Reshare.Shift
