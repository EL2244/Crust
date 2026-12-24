import Quantum.Extract.Proof.CellsBase
/-! # A layer of queries, slot by slot and input by input, and the bound on the size of databases -/
noncomputable section
namespace Quantum.Extract
open Classical Common Matrix Function
variable {C T Q Y ι : Type} {R : Q → Type} {S : Regs} [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
set_option linter.unusedSectionVars false
variable (L : Finset C) (l : Finset (Fin S.K)) (f : S.X → Code C T Y R S.V) (φ : (regs S C Y).Basis → ℂ)

theorem turn_turn : onDB (turn L) *ᵥ (onDB (turn L) *ᵥ φ) = φ := by rw [mulVec_mulVec, onDB_mul, turn_mul, onDB_one, one_mulVec]
theorem query_mulVec : query L l f *ᵥ φ = onDB (turn L) *ᵥ (adds l f *ᵥ (onDB (turn L) *ᵥ φ)) := by
  simp only [query, mulVec_mulVec, Matrix.mul_assoc]
theorem query_empty : query L ∅ f *ᵥ φ = φ := by
  rw [query_mulVec, adds_mulVec]; exact turn_turn L φ
theorem query_insert {i : Fin S.K} (h : i ∉ l) : query L (insert i l) f *ᵥ φ = query L {i} f *ᵥ (query L l f *ᵥ φ) := by
  simp only [query_mulVec, turn_turn, adds_mulVec]
  congr 1; funext z; congr 1
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
  by_cases e : j = i
  · subst e; simp [back, h]
  · simp [back, e, db]

/-- The part of a vector on the inputs x. -/
def at_ (x : Fin S.K → S.X) (φ : (regs S C Y).Basis → ℂ) : (regs S C Y).Basis → ℂ := fun z => if z.1 = x then φ z else 0
variable (x : Fin S.K → S.X)
theorem mass_at : mass φ = ∑ x, mass (at_ x φ) := by
  unfold mass at_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single z.1] <;> simp +contextual [eq_comm]
theorem at_onDB (M : Matrix (DB C Y) (DB C Y) ℂ) : at_ x (onDB M *ᵥ φ) = onDB M *ᵥ at_ x φ := funext fun z => by
  simp only [at_, onDB_mulVec]
  by_cases h : z.1 = x
  · simp [h, mk, own]
  · simp [h, mk, own]
theorem at_adds : at_ x (adds l f *ᵥ φ) = adds l f *ᵥ at_ x φ := by simp only [adds_mulVec]; rfl
theorem at_query : at_ x (query L l f *ᵥ φ) = query L l f *ᵥ at_ x φ := by simp only [query_mulVec, at_onDB, at_adds]
theorem at_sub (ψ : (regs S C Y).Basis → ℂ) : at_ x (φ - ψ) = at_ x φ - at_ x ψ := funext fun z => by
  simp only [at_, Pi.sub_apply]; split_ifs <;> simp
theorem adds_at (i : Fin S.K) : adds {i} f *ᵥ at_ x φ = adds {i} (fun _ => f (x i)) *ᵥ at_ x φ := by
  simp only [adds_mulVec]; funext z
  by_cases h : z.1 = x
  · congr 1
    refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
    by_cases e : j = i <;> simp [back, e, h]
  · simp [at_, back, h]
theorem hashed_cases (g : Code C T Y R S.V) :
    (∀ D, hashed g D = 0) ∨ ∃ c, ∀ D D' : DB C Y, D c = D' c → hashed g D = hashed g D' := by
  cases g with
  | ret a => exact .inl fun _ => rfl
  | draw p k => exact .inl fun _ => rfl
  | ask y k => cases y with
    | hash c => exact .inr ⟨c, fun D D' h => by simp only [hashed, h]⟩
    | extract t => exact .inl fun _ => rfl
    | other y => exact .inl fun _ => rfl
/-- The gate of turn L on the cell c. -/
abbrev G (S : Regs) (Y : Type) [Fintype Y] [Inhabited Y] (L : Finset C) (c : C) : Matrix (regs S C Y).Basis (regs S C Y).Basis ℂ :=
  onDB (cell c (gate L c))
theorem const_query (g : Code C T Y R S.V) (c : C) (h : ∀ D D' : DB C Y, D c = D' c → hashed g D = hashed g D') :
    query L l (fun _ => g) = G S Y L c * adds l (fun _ => g) * G S Y L c := by
  let r : Matrix (DB C Y) (DB C Y) ℂ := tensor (update (gate L) c 1)
  have e1 : turn L = cell c (gate L c) * r := by
    rw [turn_eq, cell, tensor_mul]; congr 1; funext y; by_cases e : y = c <;> simp [e, update_of_ne]
  have e2 : turn L = r * cell c (gate L c) := by
    rw [turn_eq, cell, tensor_mul]; congr 1; funext y; by_cases e : y = c <;> simp [e, update_of_ne]
  have e3 : r * r = 1 := by
    rw [tensor_mul, ← tensor_one]; congr 1; funext y; by_cases e : y = c <;> simp [e, update_of_ne, gate_mul]
  have e4 : adds l (fun _ => g) * onDB r = onDB r * adds l fun _ => g := ext_mulVec fun φ => funext fun z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, adds_mulVec, adds_mulVec]
    simp only [onDB_mulVec, db_back]
    refine Finset.sum_congr rfl fun D _ => ?_
    by_cases e : db z c = D c
    · congr 2
      refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
      simp [back, mk, own, db, h _ _ e.symm]
    · have : r (db z) D = 0 := Finset.prod_eq_zero (Finset.mem_univ c) (by rw [update_self, one_apply_ne e])
      simp [this]
  unfold query
  conv_lhs => arg 1; arg 1; rw [e1, ← onDB_mul]
  conv_lhs => arg 2; rw [e2, ← onDB_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (adds l _), e4, ← Matrix.mul_assoc (onDB r), ← Matrix.mul_assoc (onDB r), onDB_mul, e3, onDB_one,
    Matrix.one_mul]
/-- On the inputs x, one slot does nothing or acts on one cell as gate, addition, gate. -/
theorem slot_cases (i : Fin S.K) : (∀ φ, query L {i} f *ᵥ at_ x φ = at_ x φ) ∨ ∃ (c : C) (g : Code C T Y R S.V), ∀ φ,
    query L {i} f *ᵥ at_ x φ = G S Y L c *ᵥ (adds {i} (fun _ => g) *ᵥ (G S Y L c *ᵥ at_ x φ)) := by
  have e (φ) : query L {i} f *ᵥ at_ x φ = query L {i} (fun _ => f (x i)) *ᵥ at_ x φ := by
    simp only [query_mulVec, ← at_onDB]; rw [adds_at]
  rcases hashed_cases (f (x i)) with h | ⟨c, h⟩
  · refine .inl fun φ => ?_
    rw [e, query_mulVec, adds_mulVec]
    conv_rhs => rw [← turn_turn L (at_ x φ)]
    congr 1; funext z; congr 1
    exact Prod.ext rfl (Prod.ext (funext fun j => by simp [back, h]) rfl)
  · exact .inr ⟨c, f (x i), fun φ => by rw [e, const_query L {i} _ c h]; simp only [mulVec_mulVec, Matrix.mul_assoc]⟩

/-! ## What the rest of the database satisfies -/
/-- Apart from the cell c, each database in the vector meets P. -/
def Rest (c : C) (P : DB C Y → Prop) (φ : (regs S C Y).Basis → ℂ) : Prop := ∀ z, φ z ≠ 0 → P (update (db z) c none)
variable {φ} {c : C} {P : DB C Y → Prop} {n : ℕ}
theorem Rest.cell (h : Rest c P φ) (F : Matrix (Option Y) (Option Y) ℂ) : Rest c P (onDB (cell c F) *ᵥ φ) := fun z hz => by
  rw [cell_mulVec] at hz
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  simpa using h _ (right_ne_zero_of_mul hu)
theorem Rest.adds (h : Rest c P φ) : Rest c P (adds l f *ᵥ φ) := fun z hz => by
  rw [adds_mulVec] at hz; exact h (back l f z) hz
theorem size_drop (D : DB C Y) (c : C) : size (update D c none) ≤ size D ∧ size D ≤ size (update D c none) + 1 := by
  unfold size
  constructor
  · refine Finset.card_le_card fun y hy => ?_
    by_cases e : y = c <;> simp_all [update_of_ne]
  · refine le_trans (Finset.card_le_card fun y hy => ?_) (Finset.card_insert_le c _)
    by_cases e : y = c <;> simp_all [update_of_ne]
theorem Within.rest (h : Within n φ) (c : C) : Rest c (size · ≤ n) φ := fun z hz => (size_drop _ c).1.trans (h z hz)
theorem Rest.within (h : Rest c (size · ≤ n) φ) : Within (n + 1) φ := fun z hz =>
  (size_drop _ c).2.trans (Nat.succ_le_succ (h z hz))
theorem Within.mono (h : Within n φ) {m : ℕ} (hm : n ≤ m) : Within m φ := fun z hz => (h z hz).trans hm
theorem Within.at (h : Within n φ) : Within n (at_ x φ) := fun z hz => h z fun e => hz (by simp [at_, e])
theorem Within.part (h : Within n φ) (P : DB C Y → Prop) : Within n (onDB (part P) *ᵥ φ) := fun z hz =>
  h z fun e => hz (by rw [part_mulVec, e, ite_self])
theorem Within.slot (h : Within n φ) (i : Fin S.K) : Within (n + 1) (query L {i} f *ᵥ φ) := fun z hz => by
  have e : (query L {i} f *ᵥ φ) z = (query L {i} f *ᵥ at_ (S := S) z.1 φ) z := by rw [← at_query]; simp [at_]
  rw [e] at hz
  obtain ⟨x, hx⟩ : ∃ x : Fin S.K → S.X, x = z.1 := ⟨_, rfl⟩
  rw [← hx] at hz
  rcases slot_cases L f x i with k | ⟨c, g, k⟩ <;> rw [k] at hz
  · exact ((h.at x) z hz).trans n.le_succ
  · exact (((((h.at x).rest c).cell _).adds _ _).cell _).within z hz
theorem Within.query (h : Within n φ) : Within (n + l.card) (query L l f *ᵥ φ) := by
  induction l using Finset.induction_on with
  | empty => rw [query_empty]; exact h
  | insert i l hi ih => rw [query_insert L l f φ hi, Finset.card_insert_of_notMem hi]; exact ih.slot L f i
theorem Within.look (h : Within n φ) (c : C) (v : Y ⊕ Y) : Within (n + 1) (look L c v *ᵥ φ) := by
  rw [look_eq, ← mulVec_mulVec]; exact (((h.rest c).cell _).cell _).within
theorem sparse : Sparse := by
  intro C T Q Y R S _ _ _ _ φ n L
  refine ⟨fun ψ z hz => ?_, fun h => ⟨fun l f => h.query L l f, fun c v => h.look L c v, h.part, fun M z hz => ?_,
    fun l v z hz => h (shiftPerm (S := regs S C Y) l v z) hz⟩⟩
  · have : db z = fun _ => none := by_contra fun e => hz (if_neg e)
    simp [this]
  · rw [onOwn_mulVec] at hz
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact h (mk b (db z)) (right_ne_zero_of_mul hb)
end Quantum.Extract
