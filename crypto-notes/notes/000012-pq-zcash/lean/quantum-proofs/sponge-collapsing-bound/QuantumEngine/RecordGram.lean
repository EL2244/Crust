import QuantumEngine.CutFunctionCollisions
import QuantumEngine.SymmetricFunction
/-! Records and their Gram bound. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine.IdealPermModel

open Classical
variable {X : Type} [Fintype X] [DecidableEq X]
abbrev Rc (X : Type) := Finset (X × X)
abbrev H (X : Type) := Reg (Rc X) ℂ
def rows (D : Rc X) : Finset X := D.image Prod.fst
def cols (D : Rc X) : Finset X := D.image Prod.snd
/-- D is a record on the rows R and the columns Q; a full one is a bijection from R to Q. -/
def Mt (R Q : Finset X) (D : Rc X) : Prop :=
  (∀ e ∈ D, e.1 ∈ R ∧ e.2 ∈ Q) ∧ ∀ e ∈ D, ∀ e' ∈ D, e.1 = e'.1 ∨ e.2 = e'.2 → e = e'
def Full (R Q : Finset X) (π : Rc X) : Prop := Mt R Q π ∧ π.card = R.card
/-- ψ lives on records whose size has s. -/
def On (R Q : Finset X) (s : ℕ → Prop) (ψ : H X) : Prop := ∀ D, ψ D ≠ 0 → Mt R Q D ∧ s D.card
/-- C ↦ ψ(C + e). -/
def an (e : X × X) : H X →ₗ[ℂ] H X where
  toFun ψ := WithLp.toLp 2 fun C => if e ∈ C then 0 else ψ (insert e C)
  map_add' _ _ := by ext C; by_cases c : e ∈ C <;> simp [c]
  map_smul' _ _ := by ext C; by_cases c : e ∈ C <;> simp [c]
/-- All row sums and column sums vanish. -/
def Nul (ψ : H X) : Prop := (∀ x, ∑ y, an (x, y) ψ = 0) ∧ ∀ y, ∑ x, an (x, y) ψ = 0
def wt (m : ℕ) : ℝ := (√m.factorial)⁻¹
/-- V|D⟩ is the unit sum of all π ⊇ D. -/
def V (R Q : Finset X) : H X →ₗ[ℂ] H X where
  toFun ψ := WithLp.toLp 2 fun π => ∑ D, if Full R Q π ∧ D ⊆ π then (wt (R.card - D.card) : ℂ) * ψ D else 0
  map_add' _ _ := by ext π; simp only [PiLp.add_apply, mul_add, ← sum_add_distrib, ite_add_ite, add_zero]
  map_smul' _ _ := by ext π; simp [mul_sum, mul_left_comm]
theorem an_ap (e : X × X) (ψ : H X) (C) : an e ψ C = if e ∈ C then 0 else ψ (insert e C) := rfl
theorem V_ap (R Q : Finset X) (ψ : H X) (π) :
    V R Q ψ π = ∑ D, if Full R Q π ∧ D ⊆ π then (wt (R.card - D.card) : ℂ) * ψ D else 0 := rfl
theorem sum_ap {ι : Type} (s : Finset ι) (f : ι → H X) (C) : (∑ i ∈ s, f i) C = ∑ i ∈ s, f i C := by simp
theorem mem_rows {D : Rc X} {x : X} : x ∈ rows D ↔ ∃ y, (x, y) ∈ D := by simp [rows]
theorem mem_cols {D : Rc X} {y : X} : y ∈ cols D ↔ ∃ x, (x, y) ∈ D := by simp [cols]
theorem sum_ins {M : Type} [AddCommMonoid M] (e : X × X) (g : Rc X → M) :
    ∑ D, (if e ∈ D then g D else 0) = ∑ C, if e ∈ C then 0 else g (insert e C) := by
  simp only [← ite_not (e ∈ _) (x := g (insert e _)), ← sum_filter]
  exact sum_nbij' (·.erase e) (insert e) (by simp) (by simp) (fun D h => insert_erase (by simpa using h))
    (fun C h => erase_insert (by simpa using h)) fun D h => by rw [insert_erase (by simpa using h)]
theorem an_comm (e e' : X × X) (ψ : H X) : an e (an e' ψ) = an e' (an e ψ) := by
  ext C; simp only [an_ap, mem_insert, Finset.insert_comm e e']
  by_cases a : e ∈ C <;> by_cases b : e' ∈ C <;> simp [a, b, eq_comm]
theorem Nul.an {ψ : H X} (h : Nul ψ) (e : X × X) : Nul (an e ψ) :=
  ⟨fun x => by simp only [an_comm _ e, ← map_sum, h.1, map_zero], fun y => by simp only [an_comm _ e, ← map_sum, h.2, map_zero]⟩
theorem Nul.sum {ι : Type} (s : Finset ι) {f : ι → H X} (h : ∀ i ∈ s, Nul (f i)) : Nul (∑ i ∈ s, f i) := by
  constructor <;> intro x <;> simp only [map_sum] <;> rw [sum_comm]
  exacts [sum_eq_zero fun i hi => (h i hi).1 x, sum_eq_zero fun i hi => (h i hi).2 x]
variable {R Q : Finset X} {D π : Rc X} {ψ χ : H X} {j : ℕ}
theorem Mt.sub (h : Mt R Q π) (s : D ⊆ π) : Mt R Q D := ⟨fun e a => h.1 e (s a), fun e a e' b => h.2 e (s a) e' (s b)⟩
theorem Mt.card (h : Mt R Q D) : (rows D).card = D.card ∧ (cols D).card = D.card :=
  ⟨card_image_of_injOn fun e a e' b c => h.2 e a e' b (Or.inl c), card_image_of_injOn fun e a e' b c => h.2 e a e' b (Or.inr c)⟩
theorem Mt.lines (h : Mt R Q D) : rows D ⊆ R ∧ cols D ⊆ Q :=
  ⟨fun _ a => (h.1 _ (mem_rows.1 a).choose_spec).1, fun _ a => (h.1 _ (mem_cols.1 a).choose_spec).2⟩
theorem mt_ins {x y : X} (n : (x, y) ∉ D) : Mt R Q (insert (x, y) D) ↔ Mt R Q D ∧ (x ∈ R ∧ x ∉ rows D) ∧ y ∈ Q ∧ y ∉ cols D := by
  simp only [Mt, mem_rows, mem_cols, mem_insert, Prod.forall, Prod.mk.injEq]
  grind
theorem Full.one (h : Full R Q π) {x : X} (hx : x ∈ R) : ∃ y, (x, y) ∈ π ∧ ∀ y', (x, y') ∈ π → y' = y := by
  obtain ⟨y, a⟩ := mem_rows.1 (eq_of_subset_of_card_le h.1.lines.1 (h.1.card.1.trans h.2).ge ▸ hx)
  exact ⟨y, a, fun y' b => congrArg Prod.snd (h.1.2 _ b _ a (Or.inl rfl))⟩
theorem cnt (e : R.card = Q.card) (m : ℕ) : ∀ D, Mt R Q D → R.card - D.card = m →
    ∑ π, (if Full R Q π ∧ D ⊆ π then 1 else 0) = m.factorial := by
  induction m with
  | zero =>
    intro D h k
    have := h.card.1.ge.trans (card_le_card h.lines.1)
    rw [sum_eq_single D (fun π _ n => if_neg fun c => n (eq_of_subset_of_card_le c.2 (by have := c.1.2; omega)).symm) (by simp),
      if_pos ⟨⟨h, by omega⟩, Subset.rfl⟩]; rfl
  | succ m ih =>
    intro D h k
    obtain ⟨x, x1, x2⟩ := exists_mem_notMem_of_card_lt_card (s := rows D) (t := R) (by rw [h.card.1]; omega)
    have nx : ∀ y, (x, y) ∉ D := fun y c => x2 (mem_rows.2 ⟨y, c⟩)
    rw [Nat.factorial_succ, ← k, e, ← h.card.2, ← card_sdiff_of_subset h.lines.2, ← smul_eq_mul, ← sum_const,
      sum_congr rfl fun y hy => (ih (insert (x, y) D) ((mt_ins (nx y)).2 ⟨h, ⟨x1, x2⟩, mem_sdiff.1 hy⟩)
        (by rw [card_insert_of_notMem (nx y)]; omega)).symm, sum_comm]
    refine sum_congr rfl fun π _ => ?_
    split_ifs with c
    · obtain ⟨y, a, b⟩ := c.1.one x1
      rw [sum_eq_single_of_mem y (mem_sdiff.2 ((mt_ins (nx y)).1 (c.1.1.sub (insert_subset a c.2))).2.2)
        fun y' _ n => if_neg fun d => n (b _ (d.2 (mem_insert_self _ _))), if_pos ⟨c.1, insert_subset a c.2⟩]
    · exact (sum_eq_zero fun y _ => if_neg fun d => c ⟨d.1, (subset_insert _ _).trans d.2⟩).symm
def sT (T : Rc X) (ψ : H X) (C : Rc X) : ℂ := ∑ D, if C ⊆ D ∧ D \ C ⊆ T then ψ D else 0
theorem sT_rec (T C : Rc X) (h : ∀ D, ψ D ≠ 0 → D.card = j) : sT T (∑ e ∈ T, an e ψ) C = (j - C.card : ℕ) * sT T ψ C := by
  have a : ∀ e ∈ T, (∑ B, if C ⊆ B ∧ B \ C ⊆ T then an e ψ B else 0)
      = ∑ D, if e ∈ D then (if e ∉ C ∧ C ⊆ D ∧ D \ C ⊆ T then ψ D else 0) else 0 := fun e he => by
    rw [sum_ins]
    refine sum_congr rfl fun B _ => ?_
    rw [an_ap]
    by_cases c : e ∈ B
    · simp [c]
    · simp only [c, if_false]
      refine if_congr ?_ rfl rfl
      simp only [subset_iff, mem_sdiff, mem_insert]; grind
  rw [sT, sum_congr rfl (g := fun B => ∑ e ∈ T, if C ⊆ B ∧ B \ C ⊆ T then an e ψ B else 0) fun B _ => by
    split_ifs <;> simp, sum_comm, sum_congr rfl a, sum_comm, sT, mul_sum]
  refine sum_congr rfl fun D _ => ?_
  by_cases z : ψ D = 0
  · simp [z]
  split_ifs with c
  · simp only [c, and_true, ← ite_and, ← mem_sdiff, ← sum_filter, sum_const, nsmul_eq_mul]
    rw [filter_mem_eq_inter, inter_eq_right.2 c.2, card_sdiff_of_subset c.1, h D z]
  · simp only [c, and_false, if_false, ite_self, sum_const_zero, mul_zero]
theorem sT_flip (R Q : Finset X) (C : Rc X) (j : ℕ) : ∀ ψ : H X, (∀ D, ψ D ≠ 0 → D.card = j) → Nul ψ →
    sT (Rᶜ ×ˢ Qᶜ) ψ C = sT (R ×ˢ Q) ψ C := by
  have top : ∀ j (ψ : H X), (∀ D, ψ D ≠ 0 → D.card = j) → j ≤ C.card → ∀ T, sT T ψ C = ψ C := fun j ψ h l T => by
    rw [sT, sum_eq_single C (fun D _ n => ite_eq_right_iff.2 fun c => by_contra fun z =>
      n (eq_of_subset_of_card_le c.1 (h D z ▸ l)).symm) (by simp)]; simp
  induction j with
  | zero => intro ψ h _; rw [top 0 ψ h (Nat.zero_le _), top 0 ψ h (Nat.zero_le _)]
  | succ j ih =>
    intro ψ h n
    rcases le_or_gt (j + 1) C.card with l | l
    · rw [top _ ψ h l, top _ ψ h l]
    have e : ∑ e ∈ Rᶜ ×ˢ Qᶜ, an e ψ = ∑ e ∈ R ×ˢ Q, an e ψ := by
      have a : ∀ x, ∑ y ∈ Qᶜ, an (x, y) ψ = -∑ y ∈ Q, an (x, y) ψ := fun x =>
        eq_neg_of_add_eq_zero_right ((sum_add_sum_compl _ _).trans (n.1 x))
      have b : ∀ y, ∑ x ∈ Rᶜ, an (x, y) ψ = -∑ x ∈ R, an (x, y) ψ := fun y =>
        eq_neg_of_add_eq_zero_right ((sum_add_sum_compl _ _).trans (n.2 y))
      simp only [sum_product, a, sum_neg_distrib]
      rw [sum_comm]; simp only [b, sum_neg_distrib, neg_neg]; exact sum_comm
    refine mul_left_cancel₀ (a := ((j + 1 - C.card : ℕ) : ℂ)) (Nat.cast_ne_zero.2 (by omega)) ?_
    rw [← sT_rec _ _ h, ← sT_rec _ _ h, e]
    refine ih _ (fun D z => ?_) (Nul.sum _ fun e _ => n.an e)
    obtain ⟨e, -, k⟩ := exists_ne_zero_of_sum_ne_zero (sum_ap _ _ D ▸ z)
    rw [an_ap] at k; split_ifs at k with c
    exacts [absurd rfl k, by have := h _ k; rw [card_insert_of_notMem c] at this; omega]
variable (e : R.card = Q.card) (o : On R Q (· = j) ψ) (n : Nul ψ)
include e o n
theorem gram (s : ∀ D, χ D ≠ 0 → Mt R Q D) : ⟪V R Q χ, V R Q ψ⟫_ℂ = ∑ D, starRingEnd ℂ (χ D) * (wt (R.card - D.card) *
    wt (R.card - j) * ∑ C ∈ D.powerset, ((R.card - (D.card + j - C.card)).factorial : ℂ) * sT (rows D ×ˢ cols D) ψ C) := by
  simp only [PiLp.inner_apply, V_ap, RCLike.inner_apply', map_sum, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  by_cases z : χ D = 0
  · simp [z]
  have m := s D z
  simp only [fun C => (sT_flip (rows D) (cols D) C j ψ (fun D z => (o D z).2) n).symm]
  simp only [sT, mul_sum]
  rw [sum_comm, sum_comm (s := D.powerset)]
  refine sum_congr rfl fun B _ => ?_
  by_cases y : ψ B = 0
  · simp [y]
  obtain ⟨b, rfl⟩ := o B y
  rw [sum_eq_single_of_mem (D ∩ B) (mem_powerset.2 inter_subset_left) fun C hC ne => by
    rw [if_neg fun c => ne ?_]; · simp
    have := mem_powerset.1 hC
    ext ⟨x, y⟩
    have := @c.2 (x, y)
    simp only [subset_iff, mem_sdiff, mem_inter, mem_product, mem_compl, mem_rows] at *; grind,
    sum_congr rfl (g := fun π => starRingEnd ℂ (χ D) * (wt (R.card - D.card) * wt (R.card - B.card) *
      ((if Full R Q π ∧ D ∪ B ⊆ π then 1 else 0 : ℕ) * ψ B))) fun π _ => by
      by_cases a : Full R Q π <;> by_cases c : D ⊆ π <;> by_cases d : B ⊆ π <;> simp [a, c, d, union_subset_iff]; ring]
  simp only [← mul_sum, ← sum_mul, ← Nat.cast_sum]
  congr 2
  have k : D ∩ B ⊆ B ∧ B \ (D ∩ B) ⊆ (rows D)ᶜ ×ˢ (cols D)ᶜ ↔ Mt R Q (D ∪ B) := by
    simp only [Mt, subset_iff, mem_sdiff, mem_inter, mem_product, mem_compl, mem_rows, mem_cols, mem_union, Prod.forall,
      Prod.mk.injEq] at *
    grind
  split_ifs with c
  · rw [cnt e _ _ (k.1 c) rfl, card_union]
  · rw [sum_eq_zero fun π _ => if_neg fun d => c (k.2 (d.1.1.sub d.2))]; simp
omit e n in
theorem sT_in (m : Mt R Q D) (l : D.card ≤ j) {C : Rc X} (hC : C ⊆ D) : sT (rows D ×ˢ cols D) ψ C
    = ∑ B, if D.card = j ∧ C ⊆ B ∧ (rows B, cols B) = (rows D, cols D) then ψ B else 0 := sum_congr rfl fun B _ => by
  by_cases y : ψ B = 0
  · simp [y]
  obtain ⟨b, rfl⟩ := o B y
  refine if_congr ⟨fun c => ?_, fun c => ⟨c.2.1, fun x hx => ?_⟩⟩ rfl rfl
  · have a : rows B ⊆ rows D ∧ cols B ⊆ cols D := by
      simp only [subset_iff, mem_sdiff, mem_product, mem_rows, mem_cols, Prod.forall] at *; grind
    exact ⟨l.antisymm (b.card.1.ge.trans ((card_le_card a.1).trans m.card.1.le)), c.1, Prod.ext
      (eq_of_subset_of_card_le a.1 (by rwa [m.card.1, b.card.1])) (eq_of_subset_of_card_le a.2 (by rwa [m.card.2, b.card.2]))⟩
  · obtain ⟨a1, a2⟩ := Prod.ext_iff.1 c.2.2
    exact mem_product.2 ⟨a1.subset (mem_image_of_mem _ (mem_sdiff.1 hx).1), a2.subset (mem_image_of_mem _ (mem_sdiff.1 hx).1)⟩
/-- Smaller records are orthogonal. -/
theorem orth (s : On R Q (· < j) χ) : ⟪V R Q χ, V R Q ψ⟫_ℂ = 0 := by
  rw [gram e o n fun D z => (s D z).1]
  refine sum_eq_zero fun D _ => ?_
  by_cases z : χ D = 0
  · simp [z]
  rw [sum_eq_zero fun C hC => by simp [sT_in o (s D z).1 (s D z).2.le (mem_powerset.1 hC), (s D z).2.ne]]; simp
omit e o n in
theorem tail {n j : ℕ} (h : 2 * j < n) : ∑ c ∈ range (j + 1), (j.choose c * ((n - (j + j - c)).factorial * (j - c).factorial) : ℝ)
    ≤ (1 + j / (n - 2 * j)) * (n - j).factorial := by
  have a : (2 * j : ℝ) < n := by exact_mod_cast h
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have b : ∀ i ≤ j, (j.descFactorial i * (n - j - i).factorial : ℝ) ≤ (j / (n - j)) ^ i * (n - j).factorial := fun i hi => by
    induction i with
    | zero => simp
    | succ i ih =>
      have k := mul_le_mul_of_nonneg_left (ih (by omega)) (show (0 : ℝ) ≤ j / (n - j) from div_nonneg j0 (by linarith))
      rw [show n - j - i = n - j - (i + 1) + 1 by omega, Nat.factorial_succ] at k
      rw [pow_succ', mul_assoc, Nat.descFactorial_succ]
      refine le_trans ?_ k
      rw [show n - j - (i + 1) + 1 = n - (j + i) by omega, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
        Nat.cast_sub (by omega), mul_left_comm (j.descFactorial i : ℝ), ← mul_assoc (_ / _), mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      push_cast; nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  rw [← sum_flip]
  refine (sum_le_sum (g := fun i => (j / (n - j) : ℝ) ^ i * (n - j).factorial) fun i hi => le_trans (le_of_eq ?_)
    (b i (mem_range_succ_iff.1 hi))).trans ?_
  · have := mem_range_succ_iff.1 hi
    rw [Nat.choose_symm this, Nat.sub_sub_self this, show n - (j + j - (j - i)) = n - j - i by omega,
      Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
  rw [← sum_mul, range_eq_Ico]
  refine mul_le_mul_of_nonneg_right ((geom_sum_Ico_le_of_lt_one (div_nonneg j0 (by linarith))
    ((div_lt_one (by linarith)).2 (by linarith))).trans_eq ?_) (by positivity)
  have : (n : ℝ) - j ≠ 0 := by linarith
  have : (n : ℝ) - 2 * j ≠ 0 := by linarith
  rw [pow_zero, one_sub_div ‹_›, one_div_div, show (n : ℝ) - j - j = n - 2 * j by ring, one_add_div this]; congr 1; ring
/-- 1 ≼ G ≼ 1 + j/(n − 2j), and G keeps the rows and columns used. -/
theorem gform (h : 2 * j < R.card) (p : Finset X × Finset X → Prop) :
    ‖pj (fun D => p (rows D, cols D)) ψ‖ ^ 2 ≤ (⟪V R Q (pj (fun D => p (rows D, cols D)) ψ), V R Q ψ⟫_ℂ).re ∧
    (⟪V R Q (pj (fun D => p (rows D, cols D)) ψ), V R Q ψ⟫_ℂ).re
      ≤ (1 + j / (R.card - 2 * j)) * ‖pj (fun D => p (rows D, cols D)) ψ‖ ^ 2 := by
  have s : ∀ D, pj (fun D => p (rows D, cols D)) ψ D ≠ 0 → p (rows D, cols D) ∧ ψ D ≠ 0 := fun D z => by
    rw [pj_ap] at z; split_ifs at z with c; exacts [⟨c, z⟩, absurd rfl z]
  have s2 : ∀ D, p (rows D, cols D) → pj (fun D => p (rows D, cols D)) ψ D = ψ D := fun D c => by rw [pj_ap, if_pos c]
  generalize pj (fun D => p (rows D, cols D)) ψ = χ at *
  have f0 : (0 : ℝ) < (R.card - j).factorial := by positivity
  have k : (⟪V R Q χ, V R Q ψ⟫_ℂ).re = (∑ C : Rc X, ((R.card - (j + j - C.card)).factorial : ℝ) *
      ∑ k, ‖∑ D, if C ⊆ D ∧ (rows D, cols D) = k then χ D else 0‖ ^ 2) / (R.card - j).factorial := by
    rw [gram e o n fun D z => (o D (s D z).2).1, ← Complex.ofReal_re (_ / _)]
    congr 1
    push_cast
    simp only [← Complex.conj_mul', map_sum, sum_mul (s := univ) (f := fun D => starRingEnd ℂ _), sum_comm (γ := Finset X × Finset X),
      fun (m : ℕ) (f : Rc X → ℂ) => mul_sum univ f (m.factorial : ℂ)]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun D _ => ?_
    by_cases z : χ D = 0
    · simp [z]
    obtain ⟨m, c⟩ := o D (s D z).2
    rw [c, ← Complex.ofReal_mul, wt, ← sq, inv_sqrt_sq' f0.le, mul_left_comm, div_eq_inv_mul, mul_sum,
      ← sum_subset (subset_univ D.powerset) fun C _ a => by simp [mt mem_powerset.2 a]]
    push_cast; congr 1
    refine sum_congr rfl fun C hC => ?_
    rw [sT_in o m c.le (mem_powerset.1 hC), sum_eq_single (rows D, cols D) (fun k _ ne => by simp [ne.symm]) (by simp),
      if_pos ⟨mem_powerset.1 hC, rfl⟩, mul_left_comm]
    congr 2
    exact sum_congr rfl fun B _ => if_ctx_congr (and_iff_right c) (fun a => (s2 B (a.2 ▸ (s D z).1)).symm) fun _ => rfl
  rw [k, le_div_iff₀ f0, div_le_iff₀ f0, reg_norm, sum_mul]
  constructor
  · refine sum_le_sum fun C _ => ?_
    by_cases z : χ C = 0
    · rw [z, norm_zero, zero_pow two_ne_zero, zero_mul]; positivity
    have c := (o C (s C z).2).2
    rw [c, Nat.add_sub_cancel, mul_comm]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ (rows C, cols C)))) f0.le
    rw [sum_eq_single C (fun D _ n => ite_eq_right_iff.2 fun a => by_contra fun y =>
      n (eq_of_subset_of_card_le a.1 ((o D (s D y).2).2.trans c.symm).le).symm) (by simp)]; simp
  have cs : ∀ (C : Rc X) k, ‖∑ D, if C ⊆ D ∧ (rows D, cols D) = k then χ D else 0‖ ^ 2
      ≤ (j - C.card).factorial * ∑ D, if C ⊆ D ∧ (rows D, cols D) = k then ‖χ D‖ ^ 2 else 0 := fun C k => by
    rw [← sum_filter, ← sum_filter, ← sum_filter_ne_zero]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (sq_sum_le_card_mul_sum_sq.trans (mul_le_mul
      (Nat.cast_le.2 ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _) (by positivity) (by positivity)))
    have g : ∀ D ∈ (univ.filter fun D => C ⊆ D ∧ (rows D, cols D) = k).filter fun D => χ D ≠ 0,
        (Full k.1 k.2 D ∧ C ⊆ D) ∧ k.1.card = j ∧ k.2.card = j := fun D hD => by
      simp only [mem_filter, mem_univ, true_and] at hD
      obtain ⟨⟨a, rfl⟩, z⟩ := hD
      obtain ⟨m, c⟩ := o D (s D z).2
      exact ⟨⟨⟨⟨fun e he => ⟨mem_image_of_mem _ he, mem_image_of_mem _ he⟩, m.2⟩, m.card.1.symm⟩, a⟩, m.card.1.trans c, m.card.2.trans c⟩
    rcases eq_empty_or_nonempty ((univ.filter fun D => C ⊆ D ∧ (rows D, cols D) = k).filter fun D => χ D ≠ 0) with z | ⟨D, hD⟩
    · rw [z]; exact Nat.zero_le _
    obtain ⟨⟨a, b⟩, c, d⟩ := g D hD
    rw [← cnt (c.trans d.symm) _ C (a.1.sub b) (by rw [c]), ← card_filter]
    exact card_le_card fun B hB => mem_filter.2 ⟨mem_univ _, (g B hB).1⟩
  refine (sum_le_sum fun C _ => mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => cs C k) (by positivity)).trans ?_
  simp only [← mul_sum, sum_comm (γ := Finset X × Finset X), ite_and, sum_ite_irrel, sum_ite_eq, mem_univ, if_true, sum_const_zero]
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun D _ => ?_
  by_cases z : χ D = 0
  · simp [z]
  have c := (o D (s D z).2).2
  simp only [mul_ite, mul_zero, ← mem_powerset, ← sum_filter, filter_univ_mem, ← mul_assoc, ← sum_mul]
  rw [mul_right_comm, sum_powerset_apply_card fun c => ((R.card - (j + j - c)).factorial * (j - c).factorial : ℝ), c]
  simpa only [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (by simpa only [nsmul_eq_mul] using tail h) (sq_nonneg ‖χ D‖)

end QueryEngine.IdealPermModel
