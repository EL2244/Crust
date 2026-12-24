import KeyMoves.Proof.Poly

/-! # Interpolation at points with unit differences -/
namespace KeyMoves
open Finset
variable {T : Sorts} {M N : Type} [AddCommGroup M] [Module T.A M] [AddCommGroup N] [Module T.A N] {R : Rings T} {e₁ e₂ e₃ : ℝ}

/-- `φ_U` at any point, and its coefficients. -/
def Rings.offAt (R : Rings T) (U : Finset ℕ) (x : T.A) : T.A := ∏ u ∈ U, (x - R.pt u) * R.inv (0 - R.pt u)
/-- The set lies among the lines that have points. -/
def Rings.Lines (R : Rings T) (U : Finset ℕ) : Prop := ∀ u ∈ U, 1 ≤ u ∧ u ≤ R.room
/-- The set lies among 0 and the lines that have points. -/
def Rings.Points (R : Rings T) (U : Finset ℕ) : Prop := ∀ u ∈ U, u ≤ R.room
theorem Rings.Lines.points {U : Finset ℕ} (h : R.Lines U) : R.Points U := fun u hu => (h u hu).2
theorem Rings.Lines.insert_zero {U : Finset ℕ} (h : R.Lines U) : R.Points (insert 0 U) := fun u hu => by
  rcases mem_insert.1 hu with rfl | hu
  exacts [Nat.zero_le _, (h u hu).2]
theorem Rings.Lines.zero {U : Finset ℕ} (h : R.Lines U) : 0 ∉ U := fun hu => by simpa using (h 0 hu).1
theorem Rings.Lines.mono {U U' : Finset ℕ} (h : R.Lines U) (s : U' ⊆ U) : R.Lines U' := fun u hu => h u (s hu)
theorem Rings.Points.mono {U U' : Finset ℕ} (h : R.Points U) (s : U' ⊆ U) : R.Points U' := fun u hu => h u (s hu)

theorem Rings.off_eq (R : Rings T) (U : Finset ℕ) (j : ℕ) : R.off U j = R.offAt U (R.pt j) := rfl
theorem Rings.deg_offAt (R : Rings T) (U : Finset ℕ) : Deg #U (R.offAt U) := Deg.prod U _ _
theorem Rings.off_mem (R : Rings T) {U : Finset ℕ} {j : ℕ} (h : j ∈ U) : R.off U j = 0 := prod_eq_zero h (by rw [sub_self, zero_mul])
theorem Rings.Ok.offAt_zero (h : R.Ok e₁ e₂ e₃) {U : Finset ℕ} (hU : R.Lines U) : R.offAt U 0 = 1 :=
  prod_eq_one fun u hu => by
    have := h.units 0 (Nat.zero_le _) u (hU u hu).2 (by have := (hU u hu).1; omega)
    rwa [h.zero, mul_comm] at this
/-- The coefficients of `φ_U`. -/
noncomputable def Rings.offCoef (R : Rings T) (U : Finset ℕ) : ℕ → T.A := fun h => (R.deg_offAt U).choose.getD h 0
theorem Rings.offAt_eq (R : Rings T) (U : Finset ℕ) (x : T.A) : R.offAt U x = ∑ h ∈ range (#U + 1), x ^ h * R.offCoef U h := by
  obtain ⟨hc, h⟩ := (R.deg_offAt U).choose_spec
  rw [h, poly_eq_sum, hc]; rfl
theorem Rings.Ok.offCoef_zero (h : R.Ok e₁ e₂ e₃) {U : Finset ℕ} (hU : R.Lines U) : R.offCoef U 0 = 1 := by
  rw [← h.offAt_zero hU, R.offAt_eq, sum_range_succ']; simp

theorem Rings.deg_weight (R : Rings T) {Q : Finset ℕ} {i : ℕ} (hi : i ∈ Q) : Deg (#Q - 1) (R.weight Q i) :=
  card_erase_of_mem hi ▸ Deg.prod (Q.erase i) _ _
theorem Rings.deg_through (R : Rings T) (Q : Finset ℕ) (y : ℕ → M) : Deg (#Q - 1) (R.through Q y) :=
  Deg.sum Q fun i hi => (R.deg_weight hi).smul (Deg.const 0 (y i))
theorem Rings.through_congr (R : Rings T) {Q : Finset ℕ} {y y' : ℕ → M} (h : ∀ i ∈ Q, y i = y' i) (x : T.A) : R.through Q y x = R.through Q y' x :=
  sum_congr rfl fun i hi => by rw [h i hi]
theorem Rings.through_add (R : Rings T) (Q : Finset ℕ) (y y' : ℕ → M) (x : T.A) :
    R.through Q (fun i => y i + y' i) x = R.through Q y x + R.through Q y' x := by simp only [Rings.through, smul_add, sum_add_distrib]
theorem Rings.through_sub (R : Rings T) (Q : Finset ℕ) (y y' : ℕ → M) (x : T.A) :
    R.through Q (fun i => y i - y' i) x = R.through Q y x - R.through Q y' x := by simp only [Rings.through, smul_sub, sum_sub_distrib]
theorem Rings.through_map (R : Rings T) (f : M →ₗ[T.A] N) (Q : Finset ℕ) (y : ℕ → M) (x : T.A) : R.through Q (fun i => f (y i)) x = f (R.through Q y x) := by
  simp only [Rings.through, map_sum, map_smul]
theorem Rings.Ok.weight_at (h : R.Ok e₁ e₂ e₃) {Q : Finset ℕ} (hQ : R.Points Q) {i j : ℕ} (hi : i ∈ Q) (hj : j ∈ Q) :
    R.weight Q i (R.pt j) = if i = j then 1 else 0 := by
  split_ifs with e
  · subst e
    exact prod_eq_one fun u hu => by rw [mul_comm, h.units i (hQ i hi) u (hQ u (mem_of_mem_erase hu)) (ne_of_mem_erase hu).symm]
  · exact prod_eq_zero (mem_erase.2 ⟨Ne.symm e, hj⟩) (by rw [sub_self, zero_mul])
theorem Rings.Ok.through_at (h : R.Ok e₁ e₂ e₃) {Q : Finset ℕ} (hQ : R.Points Q) (y : ℕ → M) {i : ℕ} (hi : i ∈ Q) : R.through Q y (R.pt i) = y i := by
  rw [Rings.through, sum_congr rfl fun j hj => by rw [h.weight_at hQ hj hi]]
  simp [hi]
/-- A polynomial with more zeros than its degree has no coefficient but zero. -/
theorem Rings.Ok.poly_zeros (h : R.Ok e₁ e₂ e₃) {Q : Finset ℕ} (hQ : R.Points Q) {c : List M} (hd : c.length ≤ #Q)
    (e : ∀ i ∈ Q, poly c (R.pt i) = 0) : ∀ a ∈ c, a = 0 := by
  induction Q using Finset.cons_induction generalizing c with
  | empty => simp_all
  | cons i Q hi ih =>
    rcases c with _ | ⟨a, c⟩
    · simp
    refine zeros_of_quo (p := R.pt i) fun b hb => ?_
    rcases List.mem_cons.1 hb with rfl | hb
    · exact e i (by simp)
    refine ih (hQ.mono (subset_cons _)) (by rw [length_quo]; rw [card_cons] at hd; exact Nat.le_of_succ_le_succ hd) (fun j hj => ?_) b hb
    have := e j (by simp [hj])
    rw [poly_quo (R.pt i), e i (by simp), zero_add] at this
    rw [← one_smul T.A (poly _ _), ← h.units j (hQ j (by simp [hj])) i (hQ i (by simp)) (by rintro rfl; exact hi hj), mul_smul, this, smul_zero]
/-- More points than the degree fix a polynomial, also its coefficients. -/
theorem Rings.Ok.poly_unique (h : R.Ok e₁ e₂ e₃) {Q : Finset ℕ} (hQ : R.Points Q) {c c' : List M} (hc : c.length = c'.length) (hd : c.length ≤ #Q)
    (e : ∀ i ∈ Q, poly c (R.pt i) = poly c' (R.pt i)) : c = c' := by
  have := h.poly_zeros hQ (c := List.zipWith (· - ·) c c') (by simpa [← hc] using hd) fun i hi => by rw [poly_zipWith_sub hc, e i hi, sub_self]
  refine List.ext_getElem hc fun i h1 h2 => sub_eq_zero.1 (this _ ?_)
  exact List.mem_iff_getElem.2 ⟨i, by simp [h1, h2], by simp⟩
theorem Rings.Ok.deg_unique (h : R.Ok e₁ e₂ e₃) {Q : Finset ℕ} (hQ : R.Points Q) {d : ℕ} (hd : d < #Q) {F G : T.A → M} (hF : Deg d F) (hG : Deg d G)
    (e : ∀ i ∈ Q, F (R.pt i) = G (R.pt i)) (x : T.A) : F x = G x := by
  obtain ⟨c, hc, hF⟩ := hF; obtain ⟨c', hc', hG⟩ := hG
  rw [hF, hG, h.poly_unique hQ (hc.trans hc'.symm) (by omega) fun i hi => by rw [← hF, ← hG, e i hi]]
theorem Rings.Ok.through_deg (h : R.Ok e₁ e₂ e₃) {Q : Finset ℕ} (hQ : R.Points Q) {d : ℕ} (hd : d < #Q) {F : T.A → M} (hF : Deg d F) (x : T.A) :
    R.through Q (fun i => F (R.pt i)) x = F x :=
  h.deg_unique hQ (d := #Q - 1) (by omega) (R.deg_through Q _) (hF.mono (by omega)) (fun _ hi => h.through_at hQ _ hi) x
/-- The weighted terms of the members outside `X` sum to the value at 0, if the polynomial vanishes on `X`. -/
theorem Rings.Ok.terms_sum (h : R.Ok e₁ e₂ e₃) {Q : Finset ℕ} (hQ : R.Points Q) {d : ℕ} (hd : d < #Q) {F : T.A → M} (hF : Deg d F) (X : Finset ℕ)
    (hX : ∀ i ∈ Q ∩ X, F (R.pt i) = 0) : ∑ i ∈ Q \ X, R.weight Q i 0 • F (R.pt i) = F 0 := by
  rw [← h.through_deg hQ hd hF 0]
  exact sum_subset sdiff_subset fun i hi hn => by rw [hX i (by simpa [hi] using hn), smul_zero]
/-- Rows that agree in pairs are rows of one symmetric polynomial. -/
theorem Rings.Ok.grid (h : R.Ok e₁ e₂ e₃) {J J₀ : Finset ℕ} (hJ : R.Points J) (h₀ : J₀ ⊆ J) {d : ℕ} (hd : #J₀ = d + 1) {row : ℕ → T.A → M}
    (hr : ∀ j ∈ J, Deg d (row j)) (hs : ∀ j ∈ J, ∀ u ∈ J, row j (R.pt u) = row u (R.pt j)) :
    (∀ x y, R.through J₀ (row · y) x = R.through J₀ (row · x) y) ∧ ∀ j ∈ J, ∀ y, R.through J₀ (row · y) (R.pt j) = row j y := by
  have back : ∀ j ∈ J, ∀ y, R.through J₀ (fun u => row j (R.pt u)) y = row j y := fun j hj =>
    h.through_deg (hJ.mono h₀) (by omega) (hr j hj)
  have symm (x y) : R.through J₀ (row · y) x = R.through J₀ (row · x) y := by
    rw [R.through_congr fun j hj => (back j (h₀ hj) y).symm, R.through_congr (x := y) fun j hj => (back j (h₀ hj) x).symm]
    simp only [Rings.through, smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [smul_comm, hs j (h₀ hj) i (h₀ hi)]
  exact ⟨symm, fun j hj y => by rw [symm, R.through_congr fun u hu => hs u (h₀ hu) j hj, back j hj]⟩

end KeyMoves
