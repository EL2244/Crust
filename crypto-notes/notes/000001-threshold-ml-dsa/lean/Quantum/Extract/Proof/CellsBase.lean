import Quantum.Extract.Proof.Plan
import Quantum.Proof.BaseForm
/-! # The algebra of operators on the database and on the player's own registers -/
noncomputable section
namespace Quantum.Extract
open Classical Common Matrix Function
variable {C T Q Y ι : Type} {R : Q → Type} {S : Regs} [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
set_option linter.unusedSectionVars false

/-! ## Basis states -/
def mk (b : S.Basis) (D : DB C Y) : (regs S C Y).Basis := (b.1, b.2.1, b.2.2, D)
@[simp] theorem own_mk (b : S.Basis) (D : DB C Y) : own (mk b D) = b := rfl
@[simp] theorem db_mk (b : S.Basis) (D : DB C Y) : db (mk b D) = D := rfl
@[simp] theorem mk_own_db (z : (regs S C Y).Basis) : mk (own z) (db z) = z := rfl
def split : (regs S C Y).Basis ≃ S.Basis × DB C Y := ⟨fun z => (own z, db z), fun p => mk p.1 p.2, fun _ => rfl, fun _ => rfl⟩
theorem sum_basis {M : Type} [AddCommMonoid M] (f : (regs S C Y).Basis → M) : ∑ z, f z = ∑ b, ∑ D, f (mk b D) := by
  rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv split _ _ fun _ => rfl
theorem basis_ext {z z' : (regs S C Y).Basis} (h : own z = own z') (h' : db z = db z') : z = z' :=
  split.injective (Prod.ext h h')
theorem mass_eq (φ : (regs S C Y).Basis → ℂ) : mass φ = ∑ b, ∑ D, ‖φ (mk b D)‖ ^ 2 := by
  unfold mass; exact sum_basis fun z => ‖φ z‖ ^ 2

/-! ## onDB, onOwn and part -/
variable (M N : Matrix (DB C Y) (DB C Y) ℂ) (A B : Matrix S.Basis S.Basis ℂ) (φ : (regs S C Y).Basis → ℂ)
theorem onDB_mulVec (z : (regs S C Y).Basis) : (onDB M *ᵥ φ) z = ∑ D, M (db z) D * φ (mk (own z) D) := by
  simp only [mulVec, dotProduct, onDB]
  rw [sum_basis, Finset.sum_eq_single (own z)]
  · simp
  · intro b _ hb; simp [hb.symm]
  · simp
theorem onOwn_mulVec (z : (regs S C Y).Basis) : (onOwn A *ᵥ φ) z = ∑ b, A (own z) b * φ (mk b (db z)) := by
  simp only [mulVec, dotProduct, onOwn]
  rw [sum_basis]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (db z)]
  · simp
  · intro D _ hD; simp [hD.symm]
  · simp
theorem ext_mulVec {M N : Matrix ι ι ℂ} [Fintype ι] (h : ∀ φ, M *ᵥ φ = N *ᵥ φ) : M = N := by
  ext i j; simpa using congrFun (h (Pi.single j 1)) i
theorem onDB_mul : onDB (S := S) M * onDB N = onDB (M * N) := ext_mulVec fun φ => funext fun z => by
  rw [← mulVec_mulVec, onDB_mulVec, onDB_mulVec]
  simp only [onDB_mulVec, db_mk, own_mk, mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem onOwn_mul : onOwn (C := C) (Y := Y) A * onOwn B = onOwn (A * B) := ext_mulVec fun φ => funext fun z => by
  rw [← mulVec_mulVec, onOwn_mulVec, onOwn_mulVec]
  simp only [onOwn_mulVec, db_mk, own_mk, mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem onDB_onOwn : onDB M * onOwn A = onOwn A * onDB M := ext_mulVec fun φ => funext fun z => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, onDB_mulVec, onOwn_mulVec]
  simp only [onOwn_mulVec, onDB_mulVec, db_mk, own_mk, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
@[simp] theorem onDB_one : onDB (S := S) (1 : Matrix (DB C Y) (DB C Y) ℂ) = 1 := ext_mulVec fun φ => funext fun z => by
  rw [onDB_mulVec, one_mulVec]; simp [one_apply]
@[simp] theorem onOwn_one : onOwn (C := C) (Y := Y) (1 : Matrix S.Basis S.Basis ℂ) = 1 := ext_mulVec fun φ => funext fun z => by
  rw [onOwn_mulVec, one_mulVec]; simp [one_apply]
theorem onDB_conj : (onDB (S := S) M)ᴴ = onDB Mᴴ := by
  ext z z'; simp only [conjTranspose_apply, onDB, eq_comm (a := own z')]; split_ifs <;> simp
theorem onOwn_conj : (onOwn (C := C) (Y := Y) A)ᴴ = onOwn Aᴴ := by
  ext z z'; simp only [conjTranspose_apply, onOwn, eq_comm (a := db z')]; split_ifs <;> simp
theorem onDB_sum (s : Finset ι) (M : ι → Matrix (DB C Y) (DB C Y) ℂ) : onDB (S := S) (∑ i ∈ s, M i) = ∑ i ∈ s, onDB (M i) := by
  ext z z'; simp only [onDB, Matrix.sum_apply]; split_ifs <;> simp
theorem onOwn_sum (s : Finset ι) (A : ι → Matrix S.Basis S.Basis ℂ) :
    onOwn (C := C) (Y := Y) (∑ i ∈ s, A i) = ∑ i ∈ s, onOwn (A i) := by
  ext z z'; simp only [onOwn, Matrix.sum_apply]; split_ifs <;> simp
theorem onDB_sub : onDB (S := S) (M - N) = onDB M - onDB N := by
  ext z z'; simp only [onDB, Matrix.sub_apply]; split_ifs <;> simp
theorem onDB_keeps [Fintype ι] {M : ι → Matrix (DB C Y) (DB C Y) ℂ} (h : ∑ i, (M i)ᴴ * M i = 1) :
    ∑ i, (onDB (S := S) (M i))ᴴ * onDB (M i) = 1 := by
  simp only [onDB_conj, onDB_mul]; rw [← onDB_sum, h, onDB_one]
theorem onOwn_keeps [Fintype ι] {A : ι → Matrix S.Basis S.Basis ℂ} (h : ∑ i, (A i)ᴴ * A i = 1) :
    ∑ i, (onOwn (C := C) (Y := Y) (A i))ᴴ * onOwn (A i) = 1 := by
  simp only [onOwn_conj, onOwn_mul]; rw [← onOwn_sum, h, onOwn_one]
variable (P P' : DB C Y → Prop)
theorem part_mulVec (z : (regs S C Y).Basis) : (onDB (part P) *ᵥ φ) z = if P (db z) then φ z else 0 := by
  rw [onDB_mulVec, Finset.sum_eq_single (db z)]
  · simp [part]
  · intro D _ hD; simp [part, diagonal_apply_ne _ hD.symm]
  · simp
theorem part_conj : (part P)ᴴ = part P := by
  unfold part; rw [diagonal_conjTranspose]; congr 1; funext D; simp only [Pi.star_apply]; split_ifs <;> simp
theorem part_mul : part P * part P' = part fun D => P D ∧ P' D := by
  unfold part; rw [diagonal_mul_diagonal]; congr 1; funext D; by_cases h : P D <;> by_cases h' : P' D <;> simp [h, h']
theorem part_keeps [Fintype ι] (lab : DB C Y → ι) : ∑ i, (part (lab · = i))ᴴ * part (lab · = i) = 1 := by
  simp only [part_conj, part_mul, and_self]
  ext D D'; simp only [part, Matrix.sum_apply, diagonal_apply, one_apply]; split_ifs <;> simp
/-- The projections on the values of a label keep the norm. -/
theorem find_keeps [Fintype ι] (lab : DB C Y → ι) :
    ∑ i, (onDB (S := S) (part (lab · = i)))ᴴ * onDB (part (lab · = i)) = 1 := onDB_keeps (part_keeps lab)
theorem mass_part_le : mass (onDB (part P) *ᵥ φ) ≤ mass φ := Finset.sum_le_sum fun z _ => by
  rw [part_mulVec]; split_ifs <;> simp
theorem shift_onDB (l : Finset (Fin S.K)) (v : S.X → S.V) :
    shift (S := regs S C Y) l v (onDB M *ᵥ φ) = onDB M *ᵥ shift (S := regs S C Y) l v φ := funext fun z => by
  rw [onDB_mulVec]; unfold shift; rw [onDB_mulVec]; rfl
theorem mass_empty (ψ : S.Basis → ℂ) : mass (empty (C := C) (Y := Y) ψ) = mass ψ := by
  rw [mass_eq]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single fun _ => none]
  · simp [empty]
  · intro D _ hD; simp [empty, hD]
  · simp

/-! ## adds -/
variable (l : Finset (Fin S.K)) (f : S.X → Code C T Y R S.V)
/-- Takes the values off the listed slots again. -/
def back : Equiv.Perm (regs S C Y).Basis where
  toFun z := (z.1, fun i => if i ∈ l then z.2.1 i - hashed (f (z.1 i)) (db z) else z.2.1 i, z.2.2)
  invFun z := (z.1, fun i => if i ∈ l then z.2.1 i + hashed (f (z.1 i)) (db z) else z.2.1 i, z.2.2)
  left_inv z := Prod.ext rfl (Prod.ext (funext fun i => by by_cases h : i ∈ l <;> simp [h, db]) rfl)
  right_inv z := Prod.ext rfl (Prod.ext (funext fun i => by by_cases h : i ∈ l <;> simp [h, db]) rfl)
theorem adds_mulVec : adds l f *ᵥ φ = fun z => φ (back l f z) := funext fun z => by
  simp only [mulVec, dotProduct, adds]
  rw [Finset.sum_eq_single (back l f z)]
  · rw [if_pos, one_mul]; exact ((back l f).symm_apply_apply z).symm
  · intro z' _ h; rw [if_neg, zero_mul]; intro e; exact h (by rw [e]; exact ((back l f).apply_symm_apply z').symm)
  · simp
@[simp] theorem db_back (z : (regs S C Y).Basis) : db (back l f z) = db z := rfl
theorem mass_adds : mass (adds l f *ᵥ φ) = mass φ := by
  rw [adds_mulVec]; unfold mass; exact Equiv.sum_comp (back l f) fun z => ‖φ z‖ ^ 2
theorem adds_keeps : (adds l f)ᴴ * adds l f = 1 := by
  ext z z'
  have e (y z : (regs S C Y).Basis) : adds l f y z = if y = (back l f).symm z then 1 else 0 := rfl
  simp only [mul_apply, conjTranspose_apply, e, one_apply]
  rw [Finset.sum_eq_single ((back l f).symm z)]
  · simp
  · intro y _ h; simp [h]
  · simp
theorem adds_part : adds l f * onDB (part P) = onDB (part P) * adds l f := ext_mulVec fun φ => funext fun z => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, part_mulVec, adds_mulVec, adds_mulVec]; simp only [part_mulVec]
  by_cases h : P (db z) <;> simp [h]

/-! ## One matrix for each cell -/
def tensor (F : C → Matrix (Option Y) (Option Y) ℂ) : Matrix (DB C Y) (DB C Y) ℂ := fun D D' => ∏ c, F c (D c) (D' c)
theorem tensor_mul (F F' : C → Matrix (Option Y) (Option Y) ℂ) : tensor F * tensor F' = tensor fun c => F c * F' c := by
  ext D D'
  simp only [tensor, mul_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]; simp
theorem tensor_one : tensor (fun _ : C => (1 : Matrix (Option Y) (Option Y) ℂ)) = 1 := by
  ext D D'
  simp only [tensor, one_apply]
  by_cases h : D = D'
  · simp [h]
  · obtain ⟨c, hc⟩ := Function.ne_iff.1 h
    rw [if_neg h]; exact Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)
theorem tensor_conj (F : C → Matrix (Option Y) (Option Y) ℂ) : (tensor F)ᴴ = tensor fun c => (F c)ᴴ := by
  ext D D'; simp [tensor]
theorem card_ne : (Fintype.card Y : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
theorem root_mul : ((√(Fintype.card Y) : ℝ) : ℂ) * (√(Fintype.card Y) : ℝ) = Fintype.card Y := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
theorem root_ne : ((√(Fintype.card Y) : ℝ) : ℂ) ≠ 0 := fun h => card_ne (Y := Y) (by rw [← root_mul, h, zero_mul])
theorem swap_conj : (swap (Y := Y))ᴴ = swap := by
  ext a b; cases a <;> cases b <;> simp [swap, eq_comm]
theorem swap_mul : swap (Y := Y) * swap = 1 := by
  have hN := card_ne (Y := Y); have hr := root_mul (Y := Y); have hn := root_ne (Y := Y)
  ext a b
  cases a <;> cases b <;> simp only [mul_apply, Fintype.sum_option, swap, one_apply, zero_mul, mul_zero, zero_add]
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, if_true]; field_simp; rw [← hr]; ring
  · simp [mul_sub, Finset.sum_sub_distrib]; field_simp; ring
  · simp [sub_mul, Finset.sum_sub_distrib]
  · rename_i u v
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Option.some.injEq]
    have : (1 : ℂ) / (√(Fintype.card Y) : ℝ) * (1 / (√(Fintype.card Y) : ℝ)) = 1 / Fintype.card Y := by
      rw [div_mul_div_comm, hr, one_mul]
    rw [this]; field_simp; ring
/-- The matrix that turn L applies to the cell c. -/
def gate (L : Finset C) (c : C) : Matrix (Option Y) (Option Y) ℂ := if c ∈ L then 1 else swap
theorem gate_mul (L : Finset C) (c : C) : gate (Y := Y) L c * gate L c = 1 := by unfold gate; split_ifs <;> simp [swap_mul]
theorem gate_conj (L : Finset C) (c : C) : (gate (Y := Y) L c)ᴴ = gate L c := by unfold gate; split_ifs <;> simp [swap_conj]
theorem turn_eq (L : Finset C) : turn (Y := Y) L = tensor (gate L) := by
  ext D D'; refine Finset.prod_congr rfl fun c _ => ?_
  unfold gate; split_ifs with h <;> simp [one_apply, *]
theorem turn_mul (L : Finset C) : turn (Y := Y) L * turn L = 1 := by
  rw [turn_eq, tensor_mul]; simp only [gate_mul]; exact tensor_one
theorem turn_conj (L : Finset C) : (turn (Y := Y) L)ᴴ = turn L := by rw [turn_eq, tensor_conj]; simp only [gate_conj]
theorem query_keeps (L : Finset C) : (query L l f)ᴴ * query L l f = 1 := by
  have t : onDB (S := S) (turn (Y := Y) L) * onDB (turn L) = 1 := by rw [onDB_mul, turn_mul, onDB_one]
  simp only [query, conjTranspose_mul, onDB_conj, turn_conj, mul_assoc]
  rw [← mul_assoc (onDB (turn L)) (onDB (turn L)), t, Matrix.one_mul, ← mul_assoc (adds l f)ᴴ, adds_keeps, Matrix.one_mul, t]
theorem mass_keeps {U : Matrix S.Basis S.Basis ℂ} (h : Uᴴ * U = 1) (ψ : S.Basis → ℂ) : mass (U *ᵥ ψ) = mass ψ := by
  simpa using sum_mass_op (op := fun _ : Unit => U) (by simpa using h) ψ
theorem mass_query (L : Finset C) : mass (query L l f *ᵥ φ) = mass φ :=
  mass_keeps (S := regs S C Y) (by convert query_keeps l f L) φ

/-- The identity matrix does not depend on how equality is decided. The form on the left is that of Tree.Caps. -/
theorem keeps_caps {m : ℕ} {S : Regs} {i : DecidableEq S.Basis} {op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ}
    (h : ∑ o, (op o)ᴴ * op o = @OfNat.ofNat _ 1 (@One.toOfNat1 _ (@Matrix.one _ _ i _ _))) : ∑ o, (op o)ᴴ * op o = 1 := by
  convert h

/-! ## One cell -/
def cell (c : C) (F : Matrix (Option Y) (Option Y) ℂ) : Matrix (DB C Y) (DB C Y) ℂ := tensor (update (fun _ => 1) c F)
def put (z : (regs S C Y).Basis) (c : C) (u : Option Y) : (regs S C Y).Basis := mk (own z) (update (db z) c u)
@[simp] theorem db_put (z : (regs S C Y).Basis) (c u) : db (put z c u) = update (db z) c u := rfl
@[simp] theorem own_put (z : (regs S C Y).Basis) (c u) : own (put z c u) = own z := rfl
@[simp] theorem put_put (z : (regs S C Y).Basis) (c u u') : put (put z c u) c u' = put z c u' := by simp [put]
@[simp] theorem put_self (z : (regs S C Y).Basis) (c) : put z c (db z c) = z := by simp [put]
theorem cell_apply (c : C) (F : Matrix (Option Y) (Option Y) ℂ) (D D' : DB C Y) :
    cell c F D D' = if D' = update D c (D' c) then F (D c) (D' c) else 0 := by
  unfold cell tensor
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c), update_self]
  split_ifs with h
  · rw [Finset.prod_eq_one, mul_one]
    intro x hx; have e := Finset.ne_of_mem_erase hx
    rw [update_of_ne e, congrFun h x, update_of_ne e, one_apply_eq]
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    have e : x ≠ c := fun e => hx (by rw [e, update_self])
    rw [update_of_ne e] at hx
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨e, Finset.mem_univ x⟩), mul_zero]
    rw [update_of_ne e, one_apply_ne hx.symm]
theorem cell_mulVec (c : C) (F : Matrix (Option Y) (Option Y) ℂ) (z : (regs S C Y).Basis) :
    (onDB (cell c F) *ᵥ φ) z = ∑ u, F (db z c) u * φ (put z c u) := by
  rw [onDB_mulVec]
  simp only [cell_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := fun D : DB C Y => D c) fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (update (db z) c u)]
  · simp [put]
  · intro D hD h; rw [if_neg, zero_mul]; rw [(Finset.mem_filter.1 hD).2]; exact h
  · intro h; exact (h (by simp)).elim
theorem cell_mul (c : C) (F F' : Matrix (Option Y) (Option Y) ℂ) : cell c F * cell c F' = cell c (F * F') := by
  unfold cell; rw [tensor_mul]; congr 1; funext x; by_cases h : x = c <;> simp [h, update_of_ne]
theorem cell_one (c : C) : cell c (1 : Matrix (Option Y) (Option Y) ℂ) = 1 := by unfold cell; rw [update_eq_self]; exact tensor_one
theorem cell_conj (c : C) (F : Matrix (Option Y) (Option Y) ℂ) : (cell c F)ᴴ = cell c Fᴴ := by
  unfold cell; rw [tensor_conj]; congr 1; funext x; by_cases h : x = c <;> simp [h, update_of_ne]
theorem cell_sum (c : C) (s : Finset ι) (F : ι → Matrix (Option Y) (Option Y) ℂ) : cell c (∑ i ∈ s, F i) = ∑ i ∈ s, cell c (F i) := by
  ext D D'; simp only [cell_apply, Matrix.sum_apply]; split_ifs <;> simp
/-- settle on one cell. -/
def settled : Y ⊕ Y → Matrix (Option Y) (Option Y) ℂ
  | .inl y => fun a b => if a = some y ∧ b = some y then 1 else 0
  | .inr y => fun a b => if a = some y ∧ b = none then 1 / (√(Fintype.card Y) : ℝ) else 0
theorem settle_eq (c : C) (v : Y ⊕ Y) : settle c v = cell c (settled v) := by
  ext D D'; rw [cell_apply]
  cases v with
  | inl y =>
    simp only [settle, part, diagonal_apply, settled]
    by_cases h : D = D'
    · subst h; simp
    · rw [if_neg h]; split_ifs with h1 h2
      · exact (h (by rw [h1, h2.2, ← h2.1, update_eq_self])).elim
      all_goals rfl
  | inr y =>
    simp only [settle, settled]
    by_cases h : D' c = none ∧ D = update D' c (some y)
    · rw [if_pos h, if_pos, if_pos]
      · exact ⟨by rw [h.2, update_self], h.1⟩
      · rw [h.2, update_idem, update_eq_self]
    · rw [if_neg h]; split_ifs with h1 h2
      · exact (h ⟨h2.2, by rw [h1, update_idem, ← h2.1, update_eq_self]⟩).elim
      all_goals rfl
theorem settled_keeps : ∑ v : Y ⊕ Y, (settled v)ᴴ * settled v = 1 := by
  have hN := card_ne (Y := Y); have hr := root_mul (Y := Y)
  have e : (1 : ℂ) / (√(Fintype.card Y) : ℝ) * (1 / (√(Fintype.card Y) : ℝ)) = 1 / Fintype.card Y := by
    rw [div_mul_div_comm, hr, one_mul]
  ext a b
  simp only [Matrix.sum_apply, Fintype.sum_sum_type, mul_apply, conjTranspose_apply, settled, Fintype.sum_option, one_apply]
  cases a <;> cases b <;> simp [ite_and, apply_ite star, eq_comm]
  rw [← mul_inv, hr, mul_inv_cancel₀ hN]
/-- A classical query acts on its cell alone. -/
theorem look_eq (L : Finset C) (c : C) (v : Y ⊕ Y) : look (S := S) L c v = onDB (cell c (settled v)) * onDB (cell c (gate L c)) := by
  rw [onDB_mul, cell_mul, look, settle_eq, turn_eq, turn_eq, cell, cell, tensor_mul, tensor_mul]
  congr 2; funext x
  by_cases h : x = c
  · subst h; simp [gate]
  · have : gate (Y := Y) (insert c L) x = gate L x := by simp [gate, h]
    simp [update_of_ne h, this, gate_mul]
theorem gate_keeps (L : Finset C) (c : C) : (onDB (S := S) (cell c (gate (Y := Y) L c)))ᴴ * onDB (cell c (gate L c)) = 1 := by
  rw [onDB_conj, onDB_mul, cell_conj, cell_mul, gate_conj, gate_mul, cell_one, onDB_one]
theorem settle_keeps (c : C) : ∑ v : Y ⊕ Y, (onDB (S := S) (cell c (settled v)))ᴴ * onDB (cell c (settled v)) = 1 :=
  onDB_keeps (by simp only [cell_conj, cell_mul]; rw [← cell_sum, settled_keeps, cell_one])
theorem look_keeps (L : Finset C) (c : C) : ∑ v : Y ⊕ Y, (look (S := S) L c v)ᴴ * look L c v = 1 := by
  simp only [look_eq, conjTranspose_mul, mul_assoc]
  simp only [← mul_assoc (onDB (cell c (settled _)))ᴴ]
  rw [← Finset.mul_sum, ← Finset.sum_mul, settle_keeps, Matrix.one_mul, gate_keeps]
end Quantum.Extract
