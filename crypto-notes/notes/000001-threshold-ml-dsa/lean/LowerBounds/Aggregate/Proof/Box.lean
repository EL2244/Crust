import LowerBounds.Aggregate.Proof.Tools
import LowerBounds.Aggregate.Proof.Correct
import Common.Regularity.Main
import Common.Regularity.Proof.CellsPieces
/-! # Boxes: the chance that a nonce and its image lie in given sets

For a matrix `A` of irregularity `fine A`, the chance that each coefficient of `y` and of `A y` lies in a given piece is the
product of the pieces' shares, up to `(523777 / q)^1536 · fine A`. -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Finset Common Common.Regularity
set_option linter.constructorNameAsVariable false

/-- The range of a coefficient of the nonce. -/
abbrev range20 : Finset Fq := span (-524287) 1048576
/-- The largest share of a cell, to the power 1,536. -/
def cellShare : ℝ := (523777 / q) ^ 1536

theorem pow_eq_prod (c : ℝ) : c ^ 1536 = ∏ _k : Fin (6 * 256), c := by
  rw [prod_const, card_univ, Fintype.card_fin]

theorem Pr_image {Y V : Type} [Fintype Y] {val : Y → V} (hinj : Injective val) (S : Finset V) (E : Y → Prop)
    (h : ∀ y, E y ↔ val y ∈ S) (honto : ∀ v ∈ S, ∃ y, val y = v) : Pr E = #S / Fintype.card Y := by
  unfold Pr
  congr 2
  refine card_bij (fun y _ => val y) (fun y hy => (h y).1 (mem_filter.1 hy).2) (fun _ _ _ _ e => hinj e) fun v hv => ?_
  obtain ⟨y, rfl⟩ := honto v hv
  exact ⟨y, mem_filter.2 ⟨mem_univ _, (h y).2 hv⟩, rfl⟩

theorem prod_mul_div {ι : Type} [Fintype ι] (c d : ℝ) (f : ι → ℝ) : (∏ _i : ι, c / d) * ∏ i, f i = ∏ i, c * f i / d := by
  rw [← prod_mul_distrib]; exact prod_congr rfl fun k _ => by ring

theorem val_mem (y : Nonce) (i) : y.val i ∈ range20 :=
  mem_span.2 ⟨-524287 + (y i).val, by omega, by have := (y i).isLt; push_cast; omega, rfl⟩

theorem val_injective : Injective Nonce.val := fun y y' h => funext fun i => by
  have h1 : (((-524287 : ℤ) + ((y i).val : ℕ) : ℤ) : Fq) = ((-524287 + ((y' i).val : ℕ) : ℤ) : Fq) := congrFun h i
  have := dvd_of_cast h1
  have := (y i).isLt; have := (y' i).isLt
  apply Fin.ext; omega

theorem val_onto {v : Vec 5 Fq} (h : ∀ i, v i ∈ range20) : ∃ y : Nonce, y.val = v := by
  choose j h0 h1 h2 using fun i => mem_span.1 (h i)
  refine ⟨fun i => ⟨(j i + 524287).toNat, by have := h0 i; have := h1 i; push_cast at *; omega⟩, funext fun i => ?_⟩
  rw [h2 i]; simp only [Nonce.val, modq]
  congr 1; have := h0 i; omega

/-- The values of `S` whose mark has the property `P`. -/
def marked {β : Type} (S : Finset Fq) (mark : Fq → β) (P : β → Prop) : Finset Fq := {s ∈ S | P (mark s)}
theorem mem_marked {β : Type} {S : Finset Fq} {mark : Fq → β} {P : β → Prop} {s : Fq} :
    s ∈ marked S mark P ↔ s ∈ S ∧ P (mark s) := by rw [marked, mem_filter]
theorem marked_true {β : Type} (S : Finset Fq) (mark : Fq → β) : marked S mark (fun _ => True) = S :=
  Finset.ext fun s => by rw [mem_marked, and_true]

/-- The union of some pieces of a set has a character sum within the envelope of the set. -/
theorem hat_marks {β : Type} [Fintype β] {psi : Fq → ℝ} {S : Finset Fq} {mark : Fq → β} (h : Envelope psi S mark)
    (P : β → Prop) (x : Fq) : ‖hat (marked S mark P) x‖ ≤ #S * psi x := by
  refine le_trans ?_ (h x)
  unfold marked
  have : hat {s ∈ S | P (mark s)} x = ∑ b ∈ univ.filter P, hat {s ∈ S | mark s = b} x := by
    unfold hat
    rw [← sum_fiberwise_of_maps_to (s := {s ∈ S | P (mark s)}) (t := univ.filter P) (g := mark) (by simp)]
    refine sum_congr rfl fun b hb => sum_congr ?_ fun _ _ => rfl
    ext s; simp only [mem_filter, mem_univ, true_and] at hb ⊢
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hb⟩, h.2⟩⟩
  rw [this]
  exact (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _)

theorem box (A : Mat) (Ys : Vec 5 (Finset Fq)) (Ws : Vec 6 (Finset Fq)) (hne : ∀ i, (Ys i).Nonempty)
    (hsub : ∀ i, Ys i ⊆ range20) (hY : ∀ i x, ‖hat (Ys i) x‖ ≤ 1048576 * psiY x)
    (hW : ∀ k x, ‖hat (Ws k) x‖ ≤ 523777 * psiF x) :
    |(Pr fun y : Nonce => (∀ i, y.val i ∈ Ys i) ∧ ∀ k, A.app y.val k ∈ Ws k) -
      (∏ i, (#(Ys i) / 1048576 : ℝ)) * ∏ k, (#(Ws k) / q : ℝ)| ≤ cellShare * fine A := by
  have h := Main.oneMatrix A Ys Ws hne
  have hpos : ∀ i, (0 : ℝ) < #(Ys i) := fun i => by exact_mod_cast (hne i).card_pos
  have hP : (0 : ℝ) < ∏ i, (#(Ys i) / 1048576 : ℝ) := prod_pos fun i _ => div_pos (hpos i) (by norm_num)
  have e : (Pr fun y : Nonce => (∀ i, y.val i ∈ Ys i) ∧ ∀ k, A.app y.val k ∈ Ws k) =
      (∏ i, (#(Ys i) / 1048576 : ℝ)) *
        ((#{y ∈ Fintype.piFinset Ys | ∀ k, A.app y k ∈ Ws k} : ℝ) / ∏ i, (#(Ys i) : ℝ)) := by
    have hp : (∏ i, (#(Ys i) : ℝ)) ≠ 0 := (prod_pos fun i _ => hpos i).ne'
    have hN : (Fintype.card Nonce : ℝ) = ∏ _i : Fin (5 * 256), (1048576 : ℝ) := by
      rw [Fintype.card_pi, Nat.cast_prod]; simp only [Fintype.card_fin, Nat.cast_ofNat]
    have alg : ∀ a b c : ℝ, b ≠ 0 → a / c = b / c * (a / b) := fun a b c hb => by field_simp
    rw [prod_div_distrib, ← hN]
    refine Eq.trans (Pr_image val_injective _ _ (fun y => ?_) fun v hv => ?_) (alg _ _ _ hp)
    · rw [mem_filter, Fintype.mem_piFinset]
    · rw [mem_filter, Fintype.mem_piFinset] at hv
      exact val_onto fun i => hsub i (hv.1 i)
  rw [e, ← mul_sub, abs_mul, abs_of_pos hP]
  refine (mul_le_mul_of_nonneg_left h hP.le).trans ?_
  rw [fine, bound, mul_sum, mul_sum]
  refine sum_le_sum fun v _ => ?_
  have e1 : (∏ i, (#(Ys i) / 1048576 : ℝ)) * ∏ i, ‖hat (Ys i) (adj A v i)‖ / #(Ys i) =
      ∏ i, ‖hat (Ys i) (adj A v i)‖ / 1048576 := by
    rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ => by have := (hpos i).ne'; field_simp
  have e2 : cellShare * ∏ k, psiF (v k) = ∏ k, 523777 * psiF (v k) / q := by
    rw [cellShare, pow_eq_prod, prod_mul_div]
  rw [mul_left_comm, e1, ← mul_assoc, e2]
  have n0 : ∀ (z : ℂ) (n : ℕ), 0 ≤ ‖z‖ / (n : ℝ) := fun z n => div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  have n1 : ∀ z : ℂ, 0 ≤ ‖z‖ / (1048576 : ℝ) := fun z => div_nonneg (norm_nonneg _) (by norm_num)
  have p1 : ∏ k, ‖hat (Ws k) (v k)‖ / q ≤ ∏ k, 523777 * psiF (v k) / q :=
    prod_le_prod₀ (fun k _ => n0 _ _) fun k _ => div_le_div_of_nonneg_right (hW k _) (Nat.cast_nonneg _)
  exact mul_le_mul p1 (prod_le_prod₀ (fun i _ => n1 _) fun i _ => by
    rw [div_le_iff₀ (by norm_num), mul_comm]; exact hY i _) (prod_nonneg fun i _ => n1 _)
    ((prod_nonneg fun k _ => n0 _ _).trans p1)

/-- The cell with the digit `a`. -/
def cell (a : ZMod 16) : Finset Fq := {s | hi s = a}
theorem mem_cell' {a : ZMod 16} {s : Fq} : s ∈ cell a ↔ hi s = a := by simp [cell]
theorem card_cell (a : ZMod 16) : 0 < #(cell a) ∧ #(cell a) ≤ 523777 := by
  have hl := least_cases a
  rw [show cell a = span (523776 * a.val + least a) (261889 - least a).toNat from
    Finset.ext fun s => mem_cell'.trans (cell_iff a s), card_span _ (by unfold q; omega)]
  omega

/-- Each union of pieces of a cell meets the envelope that `box` asks for. -/
theorem hat_cell {a : ZMod 16} {e e' : Fq} (he : Small e 196) (he' : Small e' 200704) (P : Option Bool → Prop) (x : Fq) :
    ‖hat (marked (cell a) (lowMark e e') P) x‖ ≤ 523777 * psiF x := by
  have h := hat_marks (low_envelope Main.envF (fun _ => mem_cell' (a := a)) he he') P x
  have h0 : (0 : ℝ) < #(cell a) := by exact_mod_cast (card_cell a).1
  have h1 : (#(cell a) : ℝ) ≤ 523777 := by exact_mod_cast (card_cell a).2
  exact h.trans (mul_le_mul_of_nonneg_right h1 (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h) h0))

theorem hat_range {e : Fq} (he : Small e 196) (P : Bool → Prop) (x : Fq) :
    ‖hat (marked range20 (zMark e) P) x‖ ≤ 1048576 * psiY x := by
  have h := hat_marks (z_envelope Main.envY he) P x
  rwa [card_span _ (by norm_num [q]), Nat.cast_ofNat] at h

/-- **Spread.** Each value `w₁` has probability at most `(523777 / q)^1536 (1 + fine A)`. -/
theorem mass_le (k : Key) (x : W1) : (Pr fun y => commit k y = x) ≤ cellShare * (1 + fine k.A) := by
  have z : Small 0 200704 := ⟨0, by simp, by simp⟩
  have h := (abs_le.1 (box k.A (fun _ => range20) (fun i => cell (x i))
    (fun _ => card_pos.1 (by rw [card_span _ (by norm_num [q])]; norm_num)) (fun _ => Subset.rfl)
    (fun _ v => by simpa only [marked_true] using hat_range small_zero (fun _ => True) v)
    fun i v => by simpa only [marked_true] using hat_cell (a := x i) small_zero z (fun _ => True) v)).2
  have e : (Pr fun y => commit k y = x) =
      Pr fun y : Nonce => (∀ i, y.val i ∈ range20) ∧ ∀ i, k.A.app y.val i ∈ cell (x i) :=
    Pr_congr fun y => by simp only [val_mem, implies_true, true_and, mem_cell', commit, funext_iff, highBits_apply]
  have p : ∏ i, (#(cell (x i)) / q : ℝ) ≤ cellShare := by
    rw [cellShare, pow_eq_prod]
    exact prod_le_prod₀ (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) fun i _ =>
      div_le_div_of_nonneg_right (by exact_mod_cast (card_cell _).2) (Nat.cast_nonneg _)
  rw [card_span _ (by norm_num [q]), Nat.cast_ofNat, div_self (by norm_num), prod_const_one, one_mul] at h
  rw [e]; linarith
end LowerBounds.Aggregate.MLDSA
