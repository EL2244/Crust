import OracleKit.OneCell
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
/-! K4a, (U), (L), (C), and the step from classes to a whole block. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y Dg : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem cellU_one : cellU (1 : AddChar Y ℂ) = 1 := by
  rw [cellU, show (fun v : Option Y => v.elim (1 : ℂ) (1 : AddChar Y ℂ)) = fun _ => 1 from funext fun v => by cases v <;> simp,
    diagonal_one, Matrix.mul_one]
  convert swap_sq (Y := Y)
theorem char_sum {χ : AddChar Y ℂ} (h : χ ≠ 1) : ∑ y, χ y = 0 := AddChar.sum_eq_zero_iff_ne_zero.2 h
theorem lk_one {B : Type} [Fintype B] {P Q : B → Prop} {c : ℝ} (c0 : 0 ≤ c) (h : ∀ b, Q b → ¬ P b) :
    Lk P (1 : Matrix B B ℂ) Q c :=
  (lk_zero fun b b' t q => by
    obtain rfl : b = b' := by_contra fun n => t (one_apply_ne n)
    exact h b q).le c0
theorem good_cellU (χ : AddChar Y ℂ) : Good (cellU χ) := by
  by_cases h : χ = 1
  · rw [h, cellU_one]
    refine ⟨by convert con_one (B := Option Y), fun J q _ => ?_, fun J q _ => ?_, fun J J' q t _ d => ?_⟩
    · convert lk_one (P := In J) (Real.sqrt_nonneg (6 * q)) fun _ a => a
    · convert lk_one (P := fun v => ¬ In J v) (Q := In J) (Real.sqrt_nonneg (6 * q)) fun _ a n => n a
    · have := t.nonneg
      convert lk_one (P := In J) (Q := In J') (show 0 ≤ 3 * q by positivity) ?_
      rintro _ ⟨y, rfl, a⟩ ⟨y', e, b⟩
      exact d y' b (Option.some.inj e ▸ a)
  · exact good_cU (fun y => by simp) (char_sum h)
theorem cellU_off (χ : AddChar Y ℂ) {L : Y → Prop} {q : ℝ} (t : Thin L q) :
    Lk (In L) (sch (· ≠ ·) (cellU χ)) (In L) (3 * q) := lk_small t t fun y y' _ _ => by
  unfold sch; split_ifs with ne
  · by_cases h : χ = 1
    · rw [h, cellU_one, one_apply_ne ne, norm_zero]; positivity
    · exact cU_entry (fun y => by simp) (char_sum h) ne
  · rw [norm_zero]; positivity
theorem k4a (χ : AddChar Y ℂ) {L : Y → Prop} {q : ℝ} (t : Thin L q) :
    Lk (In L) (cellU χ) (¬ In L ·) √(6 * q) ∧ Lk (¬ In L ·) (cellU χ) (In L) √(6 * q) ∧
    Lk (In L) (cellU χ)ᴴ (¬ In L ·) √(6 * q) ∧ Lk (¬ In L ·) (cellU χ)ᴴ (In L) √(6 * q) ∧
    Lk (In L) swap (¬ In L ·) √(2 * q) ∧
    Lk (In L) (Matrix.of fun v w => if v = w then 0 else cellU χ v w) (In L) (6 * q) :=
  have g := good_cellU χ
  ⟨g.enter L q t, g.leave L q t, g.adj.enter L q t, g.adj.leave L q t, swap_enter t,
    lk_congr (fun v w _ _ => by simp [sch]) ((cellU_off χ t).le (by linarith [t.nonneg]))⟩

variable {A : Finset X} (χ : X → AddChar Y ℂ) {Γ₀ : DB X Y} {p q : ℝ}
theorem block_con (A : Finset X) : Con (block A χ) := con_bat fun x _ => (good_cellU (χ x)).con
theorem one_cell {x : X} (hx : x ∈ A) {L : Y → Prop} (t : Thin L q) :
    Lk (fun Γ => In L (Γ x)) (block A χ) (fun Γ => ¬ In L (Γ x)) √(6 * q) :=
  lk_bat_one (fun x _ => (good_cellU (χ x)).con) hx (Real.sqrt_nonneg _) ((good_cellU (χ x)).enter L q t)
omit [Fintype X] [Fintype Y] [AddCommGroup Y] in
theorem off_trans {A' : Finset X} (s : A' ⊆ A) {Γ Γ' : DB X Y} (a : Off A' Γ' Γ) (b : Off A Γ₀ Γ') : Off A Γ₀ Γ :=
  fun x hx => (a x fun k => hx (s k)).trans (b x hx)
/-- A block applied part by part: the leaks add. -/
theorem lk_parts {κ : Type} (part : X → κ) {E K : DB X Y → Prop} (hK : ∀ Γ Γ', Off A Γ' Γ → K Γ' → K Γ) (c : κ → ℝ)
    (c0 : ∀ j, 0 ≤ c j) (h : ∀ j, Lk E (block {x ∈ A | part x = j} χ) (fun Γ => ¬ E Γ ∧ K Γ) (c j)) (s : Finset κ) :
    Lk E (block {x ∈ A | part x ∈ s} χ) (fun Γ => ¬ E Γ ∧ K Γ) (∑ j ∈ s, c j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [notMem_empty, filter_false, sum_empty, block, bat_empty]
    convert lk_one (P := E) (Q := fun Γ => ¬ E Γ ∧ K Γ) le_rfl fun _ a => a.1
  | insert j s hj ih =>
    have e : {x ∈ A | part x ∈ insert j s} = {x ∈ A | part x = j} ∪ {x ∈ A | part x ∈ s} := by
      ext x; simp [and_or_left]
    rw [sum_insert hj, e, block, bat_union (disjoint_filter.2 fun x _ (a : part x = j) (b : part x ∈ s) => hj (a ▸ b))]
    exact Lk.mul (M := E) (K := K) (block_con χ _) (block_con χ _) (c0 j)
      (fun Γ Γ' z a => hK Γ Γ' (fun x hx => bat_off z x fun k => hx (mem_filter.1 k).1) a.2) (h j) ih
theorem lk_parts' {κ : Type} (part : X → κ) {E K : DB X Y → Prop} (hK : ∀ Γ Γ', Off A Γ' Γ → K Γ' → K Γ) (c : κ → ℝ)
    (c0 : ∀ j, 0 ≤ c j) (Aj : κ → Finset X) (hA : ∀ j x, x ∈ Aj j ↔ x ∈ A ∧ part x = j)
    (h : ∀ j, Lk E (block (Aj j) χ) (fun Γ => ¬ E Γ ∧ K Γ) (c j)) (s : Finset κ) (hs : ∀ x ∈ A, part x ∈ s) :
    Lk E (block A χ) (fun Γ => ¬ E Γ ∧ K Γ) (∑ j ∈ s, c j) := by
  have := lk_parts χ part hK c c0 (fun j => by
    convert h j; ext x; rw [hA, mem_filter]) s
  rwa [filter_true_of_mem hs] at this
/-- One cell, by its flip density. -/
theorem flip_one {E K : DB X Y → Prop} {x : X} (q0 : 0 ≤ q) (flip : ∀ Γ, K Γ → Thin (Flips E Γ x) q) :
    Lk E (block {x} χ) (fun Γ => ¬ E Γ ∧ K Γ) √(6 * q) := by
  refine lk_off (Real.sqrt_nonneg _) fun Γ1 => ?_
  by_cases z : ∃ Γ2, K Γ2 ∧ Off {x} Γ1 Γ2
  swap
  · exact (lk_zero fun _ Γ _ a _ => z ⟨Γ, a.1.2, a.2⟩).le (Real.sqrt_nonneg _)
  obtain ⟨Γ2, k, o⟩ := z
  have up : ∀ Γ, Off {x} Γ1 Γ → Γ = Function.update Γ2 x (Γ x) := fun Γ a => funext fun x' => by
    by_cases e : x' = x
    · simp [e]
    · rw [Function.update_of_ne e, a x' (by simpa using e), o x' (by simpa using e)]
  have key : ∀ Γ, Off {x} Γ1 Γ → (In (Flips E Γ2 x) (Γ x) ↔ ¬ (E Γ ↔ E (Function.update Γ2 x none))) := fun Γ a => by
    conv_rhs => rw [up Γ a]
    cases Γ x <;> simp [In, Flips]
  have g := good_cellU (χ x)
  have c : ∀ z ∈ ({x} : Finset X), Con (cellU (χ z)) := fun z _ => (good_cellU _).con
  by_cases b : E (Function.update Γ2 x none)
  · exact (lk_bat_one c (mem_singleton_self x) (Real.sqrt_nonneg _) (g.leave _ q (flip Γ2 k))).mono
      (fun Γ Γ' t a e => by rw [key Γ (off_trans Subset.rfl (bat_off t) a.2)]; simp [e, b])
      fun Γ a => by rw [key Γ a.2]; simp [a.1.1, b]
  · exact (lk_bat_one c (mem_singleton_self x) (Real.sqrt_nonneg _) (g.enter _ q (flip Γ2 k))).mono
      (fun Γ Γ' t a e => by rw [key Γ (off_trans Subset.rfl (bat_off t) a.2)]; simp [e, b])
      fun Γ a => by rw [key Γ a.2]; simp [a.1.1, b]
theorem few_cells {E : DB X Y → Prop} {R : Finset X} (sub : R ⊆ A) (q0 : 0 ≤ q)
    (reads : ∀ Γ Γ', Off A Γ₀ Γ → Off A Γ₀ Γ' → (∀ x ∈ R, Γ x = Γ' x) → E Γ → E Γ')
    (flip : ∀ x ∈ R, ∀ Γ, Off A Γ₀ Γ → Thin (Flips E Γ x) q) :
    Lk E (block A χ) (fun Γ => ¬ E Γ ∧ Off A Γ₀ Γ) √(6 * #R ^ 2 * q) := by
  have := lk_parts' χ (A := A) id (E := E) (K := Off A Γ₀) (fun _ _ => off_trans Subset.rfl)
    (fun x => if x ∈ R then √(6 * q) else 0) (fun x => by positivity) (fun x => {z ∈ A | id z = x})
    (fun _ _ => mem_filter) (fun x => by
      split_ifs with k
      · rw [show {z ∈ A | id z = x} = {x} by ext z; simpa using fun e => e ▸ sub k]
        exact flip_one χ q0 (flip x k)
      · exact lk_zero fun Γ Γ' t a e => a.1 (reads Γ Γ' (off_trans (filter_subset _ _) (bat_off t) a.2) a.2
          (fun z hz => bat_off t z fun m => k ((mem_filter.1 m).2 ▸ hz)) e)) A fun _ a => a
  rw [sum_ite_mem, inter_eq_right.2 sub, sum_const, nsmul_eq_mul] at this
  rwa [show 6 * (#R : ℝ) ^ 2 * q = #R ^ 2 * (6 * q) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

theorem thin_union {ι : Type} (s : Finset ι) {J : ι → Y → Prop} (h : ∀ i ∈ s, Thin (J i) p) :
    Thin (fun y => ∃ i ∈ s, J i y) (#s * p) := by
  have : (univ.filter fun y => ∃ i ∈ s, J i y) = s.biUnion fun i => univ.filter (J i) := by ext; simp
  unfold Thin
  refine le_trans (le_of_eq (by congr)) ((Nat.cast_le.2 (this ▸ card_biUnion_le)).trans ?_)
  rw [Nat.cast_sum, mul_assoc, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ h
theorem thin_match {dig : Y → Dg} (flat : Flat dig p) (p0 : 0 ≤ p) (v : Option Y) :
    Thin (fun y => ∃ y', v = some y' ∧ dig y = dig y') p := by
  cases v with
  | none => unfold Thin; simp; positivity
  | some y' => exact (flat (dig y')).mono fun y ⟨_, e, a⟩ => Option.some.inj e ▸ a
theorem collisions {dig : Y → Dg} (flat : Flat dig p) (p0 : 0 ≤ p) (R : X → X → Prop) (T : ℕ) :
    Lk (Collide dig R) (block A χ) (fun Γ => ¬ Collide dig R Γ ∧ Room T A Γ) √(#A * (12 * T * p)) := by
  refine lk_off (Real.sqrt_nonneg _) fun Γ₀ => ?_
  set S : Finset X := {x | x ∉ A ∧ Γ₀ x ≠ none} with hS
  by_cases room : #S + #A ≤ T
  swap
  · refine (lk_zero fun _ Γ _ a _ => room (le_trans (le_of_eq ?_) a.1.2)).le (Real.sqrt_nonneg _)
    congr 2; ext x; simp only [hS, mem_filter, mem_univ, true_and]
    exact and_congr_right fun k => by rw [a.2 x k]
  let J : X → Y → Prop := fun x y => ∃ x' ∈ S, (R x x' ∨ R x' x) ∧ ∃ y', Γ₀ x' = some y' ∧ dig y = dig y'
  let E : X ⊕ Finset X → DB X Y → Prop := Sum.elim (fun x Γ => In (J x) (Γ x))
    fun Z => Collide dig fun x x' => R x x' ∧ x ∈ Z ∧ x' ∈ Z
  have := Lk.union (P := Collide dig R) (T := block A χ)
    (Q := fun Γ => (¬ Collide dig R Γ ∧ Room T A Γ) ∧ Off A Γ₀ Γ) (A.disjSum (A.powersetCard 2)) (Pi := E)
    (a := Sum.elim (fun _ => 6 * (#S * p)) fun _ => 6 * 2 ^ 2 * p) (by rintro (_ | _) _ <;> simp <;> positivity) ?_ ?_
  · refine this.le (Real.sqrt_le_sqrt ?_)
    simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, sum_const, nsmul_eq_mul, card_powersetCard, Nat.cast_choose_two]
    have r : (#S : ℝ) + #A ≤ T := by exact_mod_cast room
    have k0 : (0 : ℝ) ≤ #A * p := by positivity
    nlinarith [mul_le_mul_of_nonneg_left r k0, mul_nonneg k0 (Nat.cast_nonneg (α := ℝ) #S)]
  · rintro Γ Γ' t a ⟨x, x', y, y', ne, r, e, e', d⟩
    have o := off_trans Subset.rfl (bat_off t) a.2
    by_cases k : x ∈ A <;> by_cases k' : x' ∈ A
    · exact ⟨.inr {x, x'}, by simp [mem_powersetCard, insert_subset_iff, k, k', card_pair ne], x, x', y, y', ne,
        ⟨r, by simp, by simp⟩, e, e', d⟩
    · exact ⟨.inl x, by simpa using k, y, e, x', by simp [hS, k', ← o x' k', e'], .inl r, y', o x' k' ▸ e', d⟩
    · exact ⟨.inl x', by simpa using k', y', e', x, by simp [hS, k, ← o x k, e], .inr r, y, o x k ▸ e, d.symm⟩
    · exact absurd ⟨x, x', y, y', ne, r, bat_off t x k ▸ e, bat_off t x' k' ▸ e', d⟩ a.1.1
  · rintro (x | Z) m
    · have hx : x ∈ A := by simpa using m
      refine (one_cell χ hx (L := J x) ((thin_union S fun x' _ => thin_match flat p0 (Γ₀ x')).mono
        fun y ⟨x', s, _, a⟩ => ⟨x', s, a⟩)).mono (fun _ _ _ _ a => a) ?_
      rintro Γ a ⟨y, e, x', s, r, y', e', d⟩
      have n : x' ∉ A := (mem_filter.1 s).2.1
      have ne : x ≠ x' := fun k => n (k ▸ hx)
      rw [← a.2 x' n] at e'
      exact a.1.1 (r.elim (fun r => ⟨x, x', y, y', ne, r, e, e', d⟩) fun r => ⟨x', x, y', y, ne.symm, r, e', e, d.symm⟩)
    · obtain ⟨sub, two⟩ : Z ⊆ A ∧ #Z = 2 := by simpa [mem_powersetCard] using m
      have := few_cells χ (Γ₀ := Γ₀) (E := E (.inr Z)) sub p0
        (fun Γ Γ' _ _ k ⟨x, x', y, y', ne, r, e, e', d⟩ => ⟨x, x', y, y', ne, r, k x r.2.1 ▸ e, k x' r.2.2 ▸ e', d⟩)
        fun x hx Γ _ => ?_
      · rw [two] at this
        exact this.mono (fun _ _ _ _ a => a) fun Γ a => ⟨fun ⟨x, x', y, y', ne, r, k⟩ => a.1.1 ⟨x, x', y, y', ne, r.1, k⟩, a.2⟩
      obtain ⟨x2, ne2, rfl⟩ : ∃ x2, x ≠ x2 ∧ Z = {x, x2} := by
        obtain ⟨a, b, ne, rfl⟩ := card_eq_two.1 two
        rcases mem_insert.1 hx with rfl | k
        · exact ⟨b, ne, rfl⟩
        · obtain rfl := mem_singleton.1 k
          exact ⟨a, ne.symm, pair_comm _ _⟩
      have key : ∀ v, E (.inr {x, x2}) (Function.update Γ x v) →
          ∃ y, v = some y ∧ ∃ y', Γ x2 = some y' ∧ dig y = dig y' := by
        rintro v ⟨a, b, y, y', ne, ⟨-, ha, hb⟩, e, e', d⟩
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl ne
        · exact ⟨y, by simpa using e, y', by simpa [ne2.symm] using e', d⟩
        · exact ⟨y', by simpa using e', y, by simpa [ne2.symm] using e, d.symm⟩
        · exact absurd rfl ne
      refine (thin_match flat p0 (Γ x2)).mono fun y f => ?_
      have n : ¬ E (.inr {x, x2}) (Function.update Γ x none) := fun k => by simpa using key _ k
      obtain ⟨_, e, k⟩ := key (some y) (by_contra fun k => f (iff_of_false k n))
      exact Option.some.inj e ▸ k
omit [Fintype Y] [AddCommGroup Y] in
theorem Room.sub {T : ℕ} {A' : Finset X} (s : A' ⊆ A) {Γ : DB X Y} (h : Room T A Γ) : Room T A' Γ := by
  refine le_trans ?_ h
  have := card_sdiff_add_card_eq_card s
  have : #{x | x ∉ A' ∧ Γ x ≠ none} ≤ #{x | x ∉ A ∧ Γ x ≠ none} + #(A \ A') :=
    (card_le_card fun x => by by_cases k : x ∈ A <;> simp +contextual [k]).trans (card_union_le _ _)
  omega
omit [Fintype Y] [AddCommGroup Y] in
theorem Room.off {T : ℕ} {Γ Γ' : DB X Y} (o : Off A Γ' Γ) (h : Room T A Γ') : Room T A Γ := by
  refine le_trans (le_of_eq ?_) h
  congr 2; ext x; simp only [mem_filter, mem_univ, true_and]
  exact and_congr_right fun k => by rw [o x k]
/-- The first two paragraphs of the proof of K4d. -/
theorem classes {ι : Type} [Fintype ι] {h T : ℕ} (comp : X → ι) (cls : X → Fin h) (B : ι → DB X Y → Prop)
    (reads : ∀ i, Reads (B i) (comp · = i)) (a : ι → Fin h → ℝ) (a0 : ∀ i j, 0 ≤ a i j) {s : ℝ} (s0 : 0 ≤ s)
    (le : ∀ i, ∑ j, a i j ≤ s)
    (blk : ∀ i j (A : Finset X) χ, (∀ x ∈ A, comp x = i ∧ cls x = j) →
      Lk (B i) (block A χ) (fun Γ => ¬ B i Γ ∧ Room T A Γ) √(#A * a i j)) :
    Lk (∃ i, B i ·) (block A χ) (fun Γ => (¬ ∃ i, B i Γ) ∧ Room T A Γ) √(#A * s) := by
  have := Lk.union (P := (∃ i, B i ·)) (T := block A χ) (Q := fun Γ => (¬ ∃ i, B i Γ) ∧ Room T A Γ) univ (Pi := B)
    (a := fun i => #{x ∈ A | comp x = i} * s) (fun _ _ => by positivity) (fun _ _ _ _ ⟨i, k⟩ => ⟨i, mem_univ _, k⟩) fun i _ => ?_
  · rwa [← sum_mul, ← Nat.cast_sum, show ∑ i, #{x ∈ A | comp x = i} = #A by
      convert (card_eq_sum_card_fiberwise (f := comp) (s := A) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)).symm] at this
  let part : X → Option (Fin h) := fun x => if comp x = i then some (cls x) else none
  let Aj : Option (Fin h) → Finset X := fun j =>
    j.elim {x ∈ A | comp x ≠ i} fun j => {x ∈ {x ∈ A | comp x = i} | cls x = j}
  have := lk_parts' χ (A := A) part (E := B i) (K := Room T A) (fun _ _ => Room.off)
    (fun j => j.elim 0 fun j => √(#(Aj (some j))) * √(a i j)) (by rintro (_ | _); exacts [le_rfl, by dsimp; positivity]) Aj
    (by rintro (_ | j) x <;> simp [Aj, part, and_assoc]) (by
      rintro (_ | j)
      · exact lk_zero fun Γ Γ' t b e => b.1 (reads i Γ Γ' (fun x k => bat_off t x (by simp [Aj, k])) e)
      · have := blk i j (Aj (some j)) χ fun x m => ⟨(mem_filter.1 (mem_filter.1 m).1).2, (mem_filter.1 m).2⟩
        rw [Real.sqrt_mul (Nat.cast_nonneg _)] at this
        exact this.mono (fun _ _ _ _ b => b)
          fun _ b => ⟨b.1, b.2.sub ((filter_subset _ _).trans (filter_subset _ _))⟩) univ fun _ _ => mem_univ _
  rw [Fintype.sum_option] at this
  refine (this.mono (fun _ _ _ _ b => b) fun Γ b => ⟨fun k => b.1 ⟨i, k⟩, b.2⟩).le ?_
  simp only [Option.elim, zero_add, Real.sqrt_mul (Nat.cast_nonneg _)]
  refine (Real.sum_sqrt_mul_sqrt_le _ (fun _ => Nat.cast_nonneg _) (a0 i)).trans
    (mul_le_mul (Real.sqrt_le_sqrt (le_of_eq ?_)) (Real.sqrt_le_sqrt (le i)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [← Nat.cast_sum, card_eq_sum_card_fiberwise (f := cls) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
  rfl

end OracleKit
