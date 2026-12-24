import Glaze.Game.Quantum.Databases.Proof.Steady
/-! # Two databases, one inside the other

The inner database holds the digests and the outer one the challenges. An operation on one of them is block diagonal in
the other, so each bound on one database passes to the pair, row by row or column by column. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Glaze.Game.Quantum.Databases.Proof
open Classical Common Matrix Function _root_.Quantum _root_.Quantum.Extract Induct
variable {C C' T T' Q Q' Y W ι : Type} {R : Q → Type} {R' : Q' → Type} {S : Regs}
variable [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] [Fintype C'] [LinearOrder C'] [Fintype W] [Inhabited W]

/-- The registers with both databases. -/
abbrev Nested (S : Regs) (C Y C' W : Type) [Fintype C] [LinearOrder C] [Fintype Y] [Fintype C'] [LinearOrder C'] [Fintype W] :=
  regs (regs S C Y) C' W
/-- The part of a vector on the pairs of databases that meet `Z`. -/
def pk (Z : DB C Y → DB C' W → Prop) (φ : (Nested S C Y C' W).Basis → ℂ) : (Nested S C Y C' W).Basis → ℂ :=
  fun z => if Z (db (own z)) (db z) then φ z else 0
/-- The vector at one outer database. -/
def row (D : DB C' W) (φ : (Nested S C Y C' W).Basis → ℂ) : (regs S C Y).Basis → ℂ := fun b => φ (mk b D)
/-- The part of a vector at one inner database. -/
def col (D : DB C Y) (φ : (Nested S C Y C' W).Basis → ℂ) : (Nested S C Y C' W).Basis → ℂ := fun z => if db (own z) = D then φ z else 0
variable (Z : DB C Y → DB C' W → Prop) (φ : (Nested S C Y C' W).Basis → ℂ)
theorem mass_row : mass φ = ∑ D, mass (row D φ) := by rw [mass_eq, Finset.sum_comm]; rfl
theorem row_pk (D) : row D (pk Z φ) = pj (Z · D) (row D φ) := funext fun b => by rw [pj_apply]; rfl
theorem row_onOwn (D) (M) : row D (onOwn M *ᵥ φ) = M *ᵥ row D φ := funext fun b => onOwn_vec M φ (mk b D)
theorem mass_col : mass φ = ∑ D, mass (col D φ) := by
  unfold mass col; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single (db (own z))] <;> simp +contextual [eq_comm]
theorem col_pk (D) : col D (pk Z φ) = pj (Z D) (col D φ) := funext fun z => by
  rw [pj_apply, col, col, pk]
  by_cases e : db (own z) = D
  · simp [e]
  · simp [e]
theorem col_onDB (D) (M) : col D (onDB M *ᵥ φ) = onDB M *ᵥ col D φ := funext fun z => by
  rw [onDB_mulVec, col]
  split_ifs with h
  · rw [onDB_mulVec]; exact Finset.sum_congr rfl fun E _ => congrArg _ (if_pos h).symm
  · exact (Finset.sum_eq_zero fun E _ => (congrArg _ (if_neg h)).trans (mul_zero _)).symm
theorem col_query (D L l) (f : S.X → Code C' T' W R' S.V) :
    col D (query (S := regs S C Y) L l f *ᵥ φ) = query (S := regs S C Y) L l f *ᵥ col D φ := by
  rw [query_mulVec, query_mulVec, col_onDB, ← col_onDB φ D (turn L), adds_mulVec, adds_mulVec]; rfl
theorem col_look (D L c v) : col D (look L c v *ᵥ φ) = look L c v *ᵥ col D φ := col_onDB φ D _
theorem mass_pk_shift (l v) : mass (pk Z (shift (S := Nested S C Y C' W) l v φ)) = mass (pk Z φ) :=
  mass_shift (S := Nested S C Y C' W) l v (pk Z φ)
variable {Z φ}
theorem rows_gain [Fintype ι] {Z' : ι → DB C Y → DB C' W → Prop} {op : ι → Matrix _ _ ℂ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ D, √(∑ i, mass (pj (Z' i · D) (op i *ᵥ row D φ))) ≤ √(mass (pj (Z · D) (row D φ))) + K * √(mass (row D φ))) :
    √(∑ i, mass (pk (Z' i) (onOwn (op i) *ᵥ φ))) ≤ √(mass (pk Z φ)) + K * √(mass φ) := by
  simp only [mass_row (pk _ _), mass_row φ, row_pk, row_onOwn]
  rw [Finset.sum_comm]
  exact roots_sum _ _ _ _ hK (fun _ => mass_nonneg _) (fun _ => mass_nonneg _) fun D _ => h D
theorem cols_gain [Fintype ι] {Z' : DB C Y → DB C' W → Prop} {F : ι → ((Nested S C Y C' W).Basis → ℂ) → (Nested S C Y C' W).Basis → ℂ}
    {K : ℝ} (hK : 0 ≤ K) (hF : ∀ i D, col D (F i φ) = F i (col D φ))
    (h : ∀ D, √(∑ i, mass (pj (Z' D) (F i (col D φ)))) ≤ √(mass (pj (Z D) (col D φ))) + K * √(mass (col D φ))) :
    √(∑ i, mass (pk Z' (F i φ))) ≤ √(mass (pk Z φ)) + K * √(mass φ) := by
  simp only [mass_col (pk _ _), mass_col φ, col_pk, hF]
  rw [Finset.sum_comm]
  exact roots_sum _ _ _ _ hK (fun _ => mass_nonneg _) (fun _ => mass_nonneg _) fun D _ => h D

/-- The inner databases are small, and they hold the classical queries. -/
def Kept (m : ℕ) (L : Finset C) (H : List (C × Y)) (φ : (Nested S C Y C' W).Basis → ℂ) : Prop :=
  ∀ D, Within m (row D φ) ∧ Holds L H (row D φ)
variable {m : ℕ} {L : Finset C} {H : List (C × Y)} {φ' : (Nested S C Y C' W).Basis → ℂ}
theorem Kept.of (h : Kept m L H φ) (k : ∀ z, φ' z ≠ 0 → ∃ z', φ z' ≠ 0 ∧ db (own z') = db (own z)) : Kept m L H φ' := fun D =>
  ⟨fun b hb => by obtain ⟨z, a, e⟩ := k _ hb; exact (congrArg Extract.size e).ge.trans ((h (db z)).1 (own z) a),
    fun v hv => ⟨((h D).2 v hv).1, fun b hb => by
      obtain ⟨z, a, e⟩ := k _ hb; exact (congrFun e v.1).symm.trans (((h (db z)).2 v hv).2 (own z) a)⟩⟩
theorem Kept.onDB (h : Kept m L H φ) (M) : Kept m L H (onDB M *ᵥ φ) := h.of fun z hz => by
  rw [onDB_mulVec] at hz
  obtain ⟨D, -, hD⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  exact ⟨_, right_ne_zero_of_mul hD, rfl⟩
theorem Kept.query (h : Kept m L H φ) (L' l) (f : S.X → Code C' T' W R' S.V) : Kept m L H (query (S := regs S C Y) L' l f *ᵥ φ) := by
  rw [query_mulVec]
  exact Kept.onDB ((h.onDB (turn L')).of fun z hz => by rw [adds_mulVec] at hz; exact ⟨_, hz, rfl⟩) _
theorem Kept.shift (h : Kept m L H φ) (l v) : Kept m L H (shift (S := Nested S C Y C' W) l v φ) := h.of fun z hz => ⟨_, hz, rfl⟩
theorem Kept.onOwn {m' L' H'} {M} (h : Kept m L H φ)
    (k : ∀ χ, Within m χ → Holds L H χ → Within m' (M *ᵥ χ) ∧ Holds L' H' (M *ᵥ χ)) : Kept m' L' H' (onOwn M *ᵥ φ) :=
  fun D => by rw [row_onOwn]; exact k _ (h D).1 (h D).2
theorem row_zero {n} (u : Within n φ) {D : DB C' W} (h : ¬ Extract.size D ≤ n) : row D φ = 0 :=
  funext fun b => by_contra fun x => h (u (mk b D) x)
theorem within_card (χ : (regs S C Y).Basis → ℂ) : Within (Fintype.card C) χ := fun _ _ => Finset.card_le_univ _
end Glaze.Game.Quantum.Databases.Proof
