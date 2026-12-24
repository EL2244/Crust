import Seed.Statement.PhaseMember
import Seed.Proof.UniqueAlg
import Seed.Proof.Dealing.Basic
/-! # Polynomial functions of low degree, and the two rounds of an opening -/
noncomputable section
namespace Seed.Phase
open Classical Finset
variable {F : Type} [Field F] {M : Type} [AddCommGroup M] [Module F M] {d : ℕ}

theorem Low.poly {W : F → M} (h : Low d W) : Uq.Poly (d + 1) W := h
theorem low_const (c : M) : Low d fun _ : F => c :=
  ⟨fun k => if k = 0 then c else 0, fun x => by simp⟩
theorem low_through {J : Finset F} (h : #J ≤ d + 1) (y : F → M) : Low d (through J y) := (Uq.poly_through J y).mono h
/-- Two functions of degree at most d that agree on d + 1 points are equal. -/
theorem Low.ext {W W' : F → M} (h : Low d W) (h' : Low d W') {J : Finset F} (hJ : d < #J) (e : ∀ j ∈ J, W j = W' j) :
    W = W' := funext fun x => by
  rw [← Uq.through_poly h.poly hJ x, ← Uq.through_poly h'.poly hJ x, Uq.through_congr e]
theorem low_pi {ι : Type} {W : F → ι → F} (h : ∀ i, Low d (W · i)) : Low d W := by
  choose c hc using h
  exact ⟨fun k i => c i k, fun x => funext fun i => (hc i x).trans (by rw [Finset.sum_apply]; rfl)⟩
theorem Low.apply {ι : Type} {W : F → ι → F} (h : Low d W) (i : ι) : Low d (W · i) :=
  Uq.Poly.map (LinearMap.proj i : (ι → F) →ₗ[F] F) h
theorem low_eval {P : Polynomial F} (h : P.natDegree ≤ d) : Low d fun x => P.eval x :=
  ⟨P.coeff, fun x => by
    refine (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le h) x).trans ?_
    exact sum_congr rfl fun k _ => mul_comm _ _⟩
theorem Low.exists_poly {W : F → F} (h : Low d W) : ∃ P : Polynomial F, P.natDegree ≤ d ∧ ∀ x, W x = P.eval x := by
  obtain ⟨c, hc⟩ := h
  refine ⟨∑ k ∈ range (d + 1), Polynomial.monomial k (c k), ?_, fun x => ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.1 hk))
  · rw [hc, Polynomial.eval_finsetSum]
    exact sum_congr rfl fun k _ => by rw [Polynomial.eval_monomial, smul_eq_mul, mul_comm]
theorem Low.mul {d' : ℕ} {W W' : F → F} (h : Low d W) (h' : Low d' W') : Low (d + d') fun x => W x * W' x := by
  obtain ⟨P, hP, e⟩ := h.exists_poly
  obtain ⟨P', hP', e'⟩ := h'.exists_poly
  simp only [e, e', ← Polynomial.eval_mul]
  exact low_eval (Polynomial.natDegree_mul_le.trans (add_le_add hP hP'))
theorem Low.sq {W : F → F} (h : Low d W) : Low (2 * d) fun x => W x ^ 2 := by
  simpa only [two_mul, pow_two] using h.mul h
/-- Points that lie on no polynomial of degree at most d hold d + 2 points that lie on none. -/
theorem exists_loose {S : Finset F} {y : F → F} (h : ¬ ∃ W, Low d W ∧ ∀ j ∈ S, W j = y j) :
    ∃ G ⊆ S, #G = d + 2 ∧ ¬ ∃ W, Low d W ∧ ∀ j ∈ G, W j = y j := by
  have hc : d + 1 ≤ #S := by
    by_contra hc
    exact h ⟨_, low_through (J := S) (by omega) y, fun j hj => Uq.through_node hj y⟩
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hc
  obtain ⟨j, hj, hne⟩ : ∃ j ∈ S, through T y j ≠ y j := by
    by_contra hn
    exact h ⟨_, low_through hTc.le y, fun j hj => by_contra fun e => hn ⟨j, hj, e⟩⟩
  have hjT : j ∉ T := fun e => hne (Uq.through_node e y)
  refine ⟨insert j T, insert_subset hj hT, by rw [card_insert_of_notMem hjT, hTc], fun ⟨W, hW, e⟩ => hne ?_⟩
  rw [← e j (mem_insert_self _ _), hW.ext (low_through hTc.le y) (J := T) (by omega) fun i hi => by
    rw [e i (mem_insert_of_mem hi), Uq.through_node hi]]

variable {τ : Types}
/-- The columns of the list y at the point h. -/
def colAt (y : Slot τ → F) (h : F) : Slice F τ := fun c => ∑ l, (Dealing.basis τ.f l).eval h * y (l, c)
theorem basis_natDegree (f : ℕ) (l : Fin (f + 1)) : (Dealing.basis (F := F) f l).natDegree ≤ f := by
  refine (Polynomial.natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun m _ => ?_).trans (by simp))
  exact (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_X_add_C _).le
theorem low_colAt (y : Slot τ → F) : Low τ.f (colAt y) := low_pi fun c => Uq.Poly.sum univ fun l _ => by
  simpa only [Nat.add_zero] using ((low_eval (basis_natDegree τ.f l)).mul (low_const (d := 0) (y (l, c)))).poly
theorem Low.colAt {Y : F → Slot τ → F} (hY : Low d Y) (h : F) : Low d fun i => colAt (Y i) h :=
  low_pi fun c => Uq.Poly.sum univ fun l _ => (hY.apply (l, c)).poly.smul _
/-- Results that are true on f + 1 points give the list. -/
theorem listOf_eq (hs : ∀ l l' : Fin (τ.f + 1), (l.val : F) = l'.val → l = l') {W : F → Slice F τ} (hW : Low τ.f W)
    {y : Slot τ → F} {J : Finset F} (hJ : τ.f < #J) (e : ∀ h ∈ J, W h = colAt y h) : listOf W = y := by
  rw [hW.ext (low_colAt y) hJ e]
  funext ⟨l, c⟩
  simp only [listOf, colAt, Dealing.basis_eval τ.f hs]
  simp
/-- Interpolation through more than d points of a function of degree at most d gives it back. -/
theorem Low.through_eq {W : F → M} (h : Low d W) {J K : Finset F} (hK : K ⊆ J) (hd : d < #K) {y : F → M}
    (e : ∀ j ∈ J, y j = W j) : through J y = W := funext fun x => by
  rw [Uq.through_congr e, Uq.through_poly h.poly (hd.trans_le (card_le_card hK))]
theorem result_eq {A : Finset F} {u : F → Option (Slice F τ)} {W : F → Slice F τ} (hA : 2 * τ.f < #A)
    (hW : Low (2 * τ.f) W) (h : ∀ j ∈ A, u j = some (W j)) : result A u = some (W 0) := by
  rw [result, if_pos ⟨W, hW, h⟩, hW.through_eq Subset.rfl hA fun j hj => by rw [h j hj]; rfl]
theorem result_same {A : Finset F} {u u' : F → Option (Slice F τ)} (h : ∀ i ∈ A, u i = u' i) :
    result A u = result A u' := by
  have : (∃ W : F → Slice F τ, Low (2 * τ.f) W ∧ ∀ j ∈ A, u j = some (W j)) ↔
      ∃ W : F → Slice F τ, Low (2 * τ.f) W ∧ ∀ j ∈ A, u' j = some (W j) :=
    exists_congr fun W => and_congr_right' (forall₂_congr fun j hj => by rw [h j hj])
  unfold result
  rw [Uq.through_congr (y' := fun j => (u' j).getD 0) fun j hj => by rw [h j hj]]
  exact if_congr this rfl rfl
end Seed.Phase
