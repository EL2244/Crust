import Aggregate.Decoder.Proof.Count
import Aggregate.Decoder.Statement.Interpolation
import Aggregate.Outer.Proof.Decoder.KoetterRun
open Aggregate.Iop.RootSearch

/-! # The routine computes Koetter's polynomials, and its count -/

open Finset Polynomial

namespace Aggregate.Interp
open Aggregate.Iop Aggregate.Iop.Decoder Aggregate.Iop.Koetter Aggregate.Counted

/-! ## Values and counts of the building blocks -/

section Blocks
variable {K β : Type} [Mul K]

theorem val_tab [Zero β] (f : ℕ → Run K β) (n i : ℕ) : (tab f n).val i = if i < n then (f i).val else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tab, val_bind, val_pure]
    by_cases h : i = n
    · subst h; simp
    · rw [Function.update_of_ne h, ih]
      by_cases h2 : i < n
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]

theorem cost_tab [Zero β] (f : ℕ → Run K β) (n : ℕ) : (tab f n).cost = ∑ i ∈ range n, (f i).cost := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih, sum_range_succ]

theorem val_foldlM {γ : Type} (f : β → γ → Run K β) : ∀ (l : List γ) (s : β),
    (l.foldlM f s).val = l.foldl (fun s c => (f s c).val) s
  | [], _ => rfl
  | c :: l, s => by rw [List.foldlM_cons, val_bind, val_foldlM f l, List.foldl_cons]

theorem cost_foldlM {γ : Type} (f : β → γ → Run K β) {n : ℕ} (h : ∀ s c, (f s c).cost ≤ n) :
    ∀ (l : List γ) (s : β), (l.foldlM f s).cost ≤ l.length * n
  | [], _ => Nat.zero_le _
  | c :: l, s => by
    rw [List.foldlM_cons, cost_bind, List.length_cons, Nat.succ_mul]
    have := cost_foldlM f h l (f s c).val
    have := h s c
    omega

end Blocks

variable {K : Type} [Field K] {N D m B M : ℕ}

theorem val_dot (f g : ℕ → K) (n : ℕ) : (dot f g n).val = ∑ i ∈ range n, f i * g i := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dot, ih, sum_range_succ]

theorem cost_dot (f g : ℕ → K) (n : ℕ) : (dot f g n).cost = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dot, ih]

theorem cost_weights (x : K) (m n : ℕ) : (weights x m n).cost = n * m := by
  induction n with
  | zero => simp [weights]
  | succ n ih => simp [weights, ih, cost_tab, Nat.succ_mul]

theorem val_weights (x : K) (m n : ℕ) : ∀ i ≤ n, ∀ a < m,
    (weights x m n).val i a = (i.choose a : K) * x ^ (i - a) := by
  have key : ∀ i ≤ n, ∀ a < m, (weights x m n).val i a = ((X + C x) ^ i).coeff a := by
    induction n with
    | zero =>
      intro i hi a _
      obtain rfl : i = 0 := by omega
      simp [weights, coeff_one]
    | succ n ih =>
      intro i hi a ha
      simp only [weights, val_bind, val_pure]
      by_cases h : i = n + 1
      · subst h
        rw [Function.update_self, val_tab, if_pos ha, pow_succ, mul_add, coeff_add, coeff_mul_C]
        simp only [val_bind, val_pure, Counted.val_mul]
        rw [ih n le_rfl a ha]
        cases a with
        | zero => simp [mul_comm]
        | succ a =>
          rw [if_neg (Nat.succ_ne_zero a), Nat.add_sub_cancel, ih n le_rfl a (by omega), coeff_mul_X]
          ring
      · rw [Function.update_of_ne h, ih i (by omega) a ha]
  intro i hi a ha
  rw [key i hi a ha, coeff_X_add_C_pow, mul_comm]

theorem val_grid (f : ℕ → ℕ → Run K K) (b a : ℕ) :
    (grid D B M f).val b a = if b ≤ B ∧ a + D * b < M then (f b a).val else 0 := by
  unfold grid
  rw [val_tab]
  by_cases hb : b < B + 1
  · rw [if_pos hb, val_tab]
    by_cases ha : a < M - D * b
    · rw [if_pos ha, if_pos ⟨by omega, by omega⟩]
    · rw [if_neg ha, if_neg (by omega)]
  · rw [if_neg hb, if_neg (by omega)]
    rfl

theorem cost_grid {f : ℕ → ℕ → Run K K} {c : ℕ} (h : ∀ b a, (f b a).cost = c) :
    (grid D B M f).cost = c * unknowns D B M := by
  simp only [grid, cost_tab, h, sum_const, card_range, smul_eq_mul, unknowns, mul_sum]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem top_le : top D B M ≤ B + 1 := (card_filter_le _ _).trans (card_range _).le

theorem lt_top {j : ℕ} (hj : j ≤ B) (h : D * j < M) : j < top D B M := by
  have : range (j + 1) ⊆ (range (B + 1)).filter fun j => D * j < M := by
    intro i hi
    have hi := mem_range.1 hi
    refine mem_filter.2 ⟨mem_range.2 (by omega), lt_of_le_of_lt (Nat.mul_le_mul_left D (by omega)) h⟩
  simpa [top] using card_le_card this

theorem tables_le : top D B M ≤ unknowns D B M ∧ (M - 1) + (top D B M - 1) ≤ unknowns D B M := by
  have h : ∀ j, (if D * j < M then 1 else 0) ≤ M - D * j := fun j => by split_ifs <;> omega
  have h1 : ∑ j ∈ range B, (if D * (j + 1) < M then 1 else 0) ≤ ∑ j ∈ range B, (M - D * (j + 1)) :=
    sum_le_sum fun j _ => h _
  have h2 := h 0
  unfold top unknowns
  rw [card_filter, sum_range_succ', sum_range_succ']
  simp only [mul_zero, Nat.sub_zero] at h2 ⊢
  split_ifs at h2 ⊢ <;> omega

theorem cost_form (U V : ℕ → ℕ → K) (a b : ℕ) (T : ℕ → ℕ → K) :
    (form D B M U V a b T).cost ≤ unknowns D B M + top D B M := by
  simp only [form, cost_bind, cost_tab, cost_dot]
  exact Nat.add_le_add_right (sum_le_sum_of_subset (range_mono top_le)) _

/-! ## The count -/

section Count
variable [DecidableEq K]

theorem cost_step (x : K) (U V : ℕ → ℕ → K) (st : St K) (c : ℕ × ℕ) :
    (step D B M x U V st c).cost + unknowns D B M ≤ (B + 1) * (3 * unknowns D B M + top D B M) := by
  unfold step
  rw [cost_bind, cost_tab]
  have h1 : ∑ j ∈ range (B + 1), (if st.rank j < M * (B + 1) then form D B M U V c.1 c.2 (st.tbl j)
      else pure 0).cost ≤ (B + 1) * (unknowns D B M + top D B M) := by
    refine (sum_le_card_nsmul _ _ (unknowns D B M + top D B M) fun j _ => ?_).trans (by simp)
    split_ifs
    · exact cost_form ..
    · exact Nat.zero_le _
  generalize Run.val (K := K) (α := ℕ → K) _ = v
  have h3 : (B + 1) * (3 * unknowns D B M + top D B M) =
      (B + 1) * (unknowns D B M + top D B M) + (B * (2 * unknowns D B M) + 2 * unknowns D B M) := by ring
  split
  · rw [cost_pure]
    omega
  · rename_i s hs
    have hsB : s ∈ range (B + 1) := mem_range.2 (List.mem_range.1 (List.mem_filter.1 (List.argmin_mem hs)).1)
    rw [cost_bind, cost_pure, cost_tab]
    have h2 : ∑ j ∈ range (B + 1), (if j = s then timesLinear D B M x (st.tbl s)
        else if v j ≠ 0 then mend D B M (v s) (v j) (st.tbl j) (st.tbl s) else pure (st.tbl j)).cost ≤
        1 * unknowns D B M + B * (2 * unknowns D B M) := by
      rw [← add_sum_erase _ _ hsB, if_pos rfl]
      refine add_le_add (cost_grid (c := 1) fun _ _ => rfl).le ?_
      refine (sum_le_card_nsmul _ _ (2 * unknowns D B M) fun j hj => ?_).trans (by simp [card_erase_of_mem hsB])
      rw [if_neg (ne_of_mem_erase hj)]
      split_ifs
      · exact (cost_grid (c := 2) fun _ _ => rfl).le
      · exact Nat.zero_le _
    omega

theorem length_pairs (m : ℕ) : (pairs m).length = m * (m + 1) / 2 := by
  simp [pairs, List.length_flatMap, Koetter.sum_range_sub]

theorem cost_row (x y : K) (st : St K) :
    (row D m B M x y st).cost ≤ m * (m + 1) / 2 * ((B + 1) * (3 * unknowns D B M + top D B M)) := by
  have hm : m ≤ m * (m + 1) / 2 := by
    rw [Nat.le_div_iff_mul_le two_pos]
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · exact Nat.mul_le_mul_left m (by omega)
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.le_add_left _ _) (cost_step (D := D) (B := B) (M := M)
    x 0 0 st (0, 0)))
  simp only [row, cost_bind, cost_weights]
  have h1 := cost_foldlM (step D B M x (weights x m (M - 1)).val (weights y m (top D B M - 1)).val) (n := c)
    (fun s e => by have := cost_step (D := D) (B := B) (M := M) x (weights x m (M - 1)).val
                     (weights y m (top D B M - 1)).val s e
                   omega) (pairs m) st
  rw [length_pairs] at h1
  have h2 : (M - 1) * m + (top D B M - 1) * m ≤ m * (m + 1) / 2 * unknowns D B M := by
    rw [← add_mul, mul_comm]
    exact Nat.mul_le_mul hm tables_le.2
  rw [hc, mul_add]
  omega

theorem koetter_cost : CostStmt := by
  intro K _ _ N D m B M xs y
  have h : koetterCost xs D m B M y ≤ conditions N m * ((B + 1) * (3 * unknowns D B M + top D B M)) := by
    have := cost_foldlM (fun st x => row D m B M (xs x) (y x) st) (fun st x => cost_row (xs x) (y x) st)
      (List.finRange N) ⟨fun j => D * j * (B + 1) + j, fun j b a => if b = j ∧ a = 0 then 1 else 0⟩
    rw [List.length_finRange, ← mul_assoc] at this
    rw [koetterCost, solve, cost_bind, cost_pure, add_zero]
    exact this
  refine ⟨h, h.trans ?_⟩
  have := (tables_le (D := D) (B := B) (M := M)).1
  calc _ ≤ conditions N m * ((B + 1) * (4 * unknowns D B M)) := by gcongr; omega
    _ = _ := by ring

end Count

/-! ## The routine follows Koetter's steps -/

/-- Polynomial j is nonzero, has degree at most B in Y and leads at Y^j. -/
def Shape (D B : ℕ) (g : Fin (B + 1) → K[X][X]) : Prop :=
  ∀ j, g j ≠ 0 ∧ (g j).natDegree ≤ B ∧ rank D B (g j) % (B + 1) = j

/-- The state holds the ranks of all polynomials and the coefficients of the live ones. -/
def Holds (D B M : ℕ) (st : St K) (g : Fin (B + 1) → K[X][X]) : Prop :=
  ∀ j : Fin (B + 1), st.rank j = rank D B (g j) ∧ (Live D B M (g j) → Reads (st.tbl j) (g j))

open scoped Classical in
theorem kstep_none {g : Fin (B + 1) → K[X][X]} {c : K × (K[X][X] → K)}
    (h : ∀ j, ¬ (Live D B M (g j) ∧ c.2 (g j) ≠ 0)) : Koetter.step D B M g c = g := by
  unfold Koetter.step
  dsimp only
  rw [dif_neg]
  rintro ⟨j, hj⟩
  exact h j (mem_filter.1 hj).2

open scoped Classical in
theorem kstep_some {g : Fin (B + 1) → K[X][X]} (hg : Shape D B g) {c : K × (K[X][X] → K)} {s : Fin (B + 1)}
    (hs : Live D B M (g s) ∧ c.2 (g s) ≠ 0)
    (hmin : ∀ j, Live D B M (g j) ∧ c.2 (g j) ≠ 0 → rank D B (g s) ≤ rank D B (g j)) (j : Fin (B + 1)) :
    Koetter.step D B M g c j = if j = s then C (X - C c.1) * g s
      else if Live D B M (g j) ∧ c.2 (g j) ≠ 0 then C (C (c.2 (g s))) * g j - C (C (c.2 (g j))) * g s else g j := by
  unfold Koetter.step
  dsimp only
  have hJ : (univ.filter fun j => Live D B M (g j) ∧ c.2 (g j) ≠ 0).Nonempty := ⟨s, mem_filter.2 ⟨mem_univ _, hs⟩⟩
  rw [dif_pos hJ]
  obtain ⟨h1, h2⟩ := (Finset.exists_min_image _ (fun j => rank D B (g j)) hJ).choose_spec
  have e : (Finset.exists_min_image _ (fun j => rank D B (g j)) hJ).choose = s := by
    have h3 := le_antisymm (h2 s (mem_filter.2 ⟨mem_univ _, hs⟩)) (hmin _ (mem_filter.1 h1).2)
    apply Fin.ext
    rw [← (hg _).2.2, ← (hg s).2.2, h3]
  rw [e]
  simp only [mem_filter, mem_univ, true_and]

theorem reads_grid {Q : K[X][X]} (h0 : Q ≠ 0) (hd : Q.natDegree ≤ B) (hl : Live D B M Q)
    {f : ℕ → ℕ → Run K K} (h : ∀ b a, (f b a).val = (Q.coeff b).coeff a) : Reads (grid D B M f).val Q := by
  intro b a
  rw [val_grid]
  split_ifs with hba
  · exact h b a
  · by_contra hne
    exact hba ((live_iff h0 hd).1 hl b a (Ne.symm hne))

theorem val_form {x y : K} {U V : ℕ → ℕ → K} {a b : ℕ}
    (hU : ∀ i < M, U i a = (i.choose a : K) * x ^ (i - a))
    (hV : ∀ j < top D B M, V j b = (j.choose b : K) * y ^ (j - b)) {T : ℕ → ℕ → K} {Q : K[X][X]}
    (hQ : ∀ j i, (Q.coeff j).coeff i ≠ 0 → j ≤ B ∧ i + D * j < M) (hT : Reads T Q) :
    (form D B M U V a b T).val = hasse x y a b Q := by
  have hs : Q.support ⊆ range (top D B M) := by
    intro j hj
    obtain ⟨h1, h2⟩ := hQ j _ (leadingCoeff_ne_zero.2 (mem_support_iff.1 hj))
    exact mem_range.2 (lt_top h1 (by omega))
  rw [hasse_sum, Polynomial.sum_eq_of_subset _ (by simp) hs]
  simp only [form, val_bind, val_dot]
  refine sum_congr rfl fun j hj => ?_
  have hs2 : (Q.coeff j).support ⊆ range (M - D * j) := by
    intro i hi
    have := (hQ j i (mem_support_iff.1 hi)).2
    exact mem_range.2 (by omega)
  rw [hV j (mem_range.1 hj), val_tab, if_pos (mem_range.1 hj), val_dot, Polynomial.sum_eq_of_subset _ (by simp) hs2]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [hU i (lt_of_lt_of_le (mem_range.1 hi) (Nat.sub_le _ _)), hT]

theorem coeff_ofPath (l : List K) (a : ℕ) : (ofPath l).coeff a = l.getD a 0 := by
  unfold ofPath
  rw [finsetSum_coeff]
  simp only [coeff_monomial, sum_ite_eq', mem_range]
  split_ifs with h
  · rfl
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 h)]

theorem rows_eq {L : List (List K)} {Q : K[X][X]} (h : Reads (fun b a => (L.getD b []).getD a 0) Q) :
    ∑ b ∈ range L.length, monomial b (ofPath (L.getD b [])) = Q := by
  ext b a
  rw [← h b a, finsetSum_coeff]
  simp only [coeff_monomial, sum_ite_eq', mem_range]
  split_ifs with hb
  · exact coeff_ofPath _ _
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hb)]

theorem lists_rows {T : ℕ → ℕ → K} {Q : K[X][X]} (hT : Reads T Q)
    (hQ : ∀ j i, (Q.coeff j).coeff i ≠ 0 → j ≤ B ∧ i + D * j < M) :
    Lists D B M ((List.range (B + 1)).map fun b => (List.range (M - D * b)).map (T b)) Q := by
  have hr : ∀ b, ((List.range (B + 1)).map fun b => (List.range (M - D * b)).map (T b)).getD b [] =
      if b < B + 1 then (List.range (M - D * b)).map (T b) else [] := fun b => by
    split_ifs with hb <;> simp [List.getD_eq_getElem?_getD, hb]
  refine ⟨rows_eq fun b a => ?_, by simp, fun b => ?_⟩
  · dsimp only
    rw [hr]
    by_cases hba : b < B + 1 ∧ a < M - D * b
    · simp [List.getD_eq_getElem?_getD, hba.1, hba.2, hT b a]
    · have : (Q.coeff b).coeff a = 0 := by
        by_contra hne
        have := hQ b a hne
        omega
      rw [this]
      split_ifs with hb
      · have : ¬ a < M - D * b := fun h => hba ⟨hb, h⟩
        simp [List.getD_eq_getElem?_getD, this]
      · simp
  · rw [hr]
    split_ifs <;> simp

variable [DecidableEq K]

theorem step_follows {x y : K} {U V : ℕ → ℕ → K} {c : ℕ × ℕ}
    (hU : ∀ i < M, U i c.1 = (i.choose c.1 : K) * x ^ (i - c.1))
    (hV : ∀ j < top D B M, V j c.2 = (j.choose c.2 : K) * y ^ (j - c.2)) {st : St K} {g : Fin (B + 1) → K[X][X]}
    (h : Shape D B g ∧ Holds D B M st g) :
    Shape D B (Koetter.step D B M g (x, hasse x y c.1 c.2)) ∧
      Holds D B M (step D B M x U V st c).val (Koetter.step D B M g (x, hasse x y c.1 c.2)) := by
  obtain ⟨hg, hs⟩ := h
  unfold step
  rw [val_bind]
  have hv := val_tab (fun j => if st.rank j < M * (B + 1) then form D B M U V c.1 c.2 (st.tbl j) else pure 0) (B + 1)
  generalize Run.val (K := K) (α := ℕ → K) _ = v at hv ⊢
  have hlive : ∀ j : Fin (B + 1), Live D B M (g j) → v j = hasse x y c.1 c.2 (g j) := fun j hl => by
    rw [hv, if_pos j.2, if_pos (by rw [(hs j).1]; exact hl)]
    exact val_form hU hV ((live_iff (hg j).1 (hg j).2.1).1 hl) ((hs j).2 hl)
  have hJ : ∀ j : Fin (B + 1), v j ≠ 0 ↔ Live D B M (g j) ∧ hasse x y c.1 c.2 (g j) ≠ 0 := fun j => by
    by_cases hl : Live D B M (g j)
    · rw [hlive j hl]; exact ⟨fun h => ⟨hl, h⟩, fun h => h.2⟩
    · rw [hv, if_pos j.2, if_neg (by rw [(hs j).1]; exact hl)]
      simp [hl]
  have hmem : ∀ j : Fin (B + 1), v j ≠ 0 → (j : ℕ) ∈ (List.range (B + 1)).filter fun j => v j ≠ 0 :=
    fun j hj => List.mem_filter.2 ⟨List.mem_range.2 j.2, by simpa using hj⟩
  split
  · rename_i hn
    rw [List.argmin_eq_none] at hn
    rw [kstep_none fun j hj => List.not_mem_nil (hn ▸ hmem j ((hJ j).2 hj))]
    exact ⟨hg, hs⟩
  rename_i s0 hs0
  obtain ⟨hsB, hsv⟩ := List.mem_filter.1 (List.argmin_mem hs0)
  obtain ⟨s, rfl⟩ : ∃ s : Fin (B + 1), (s : ℕ) = s0 := ⟨⟨s0, List.mem_range.1 hsB⟩, rfl⟩
  have hsJ := (hJ s).1 (by simpa using hsv)
  have hmin : ∀ j, Live D B M (g j) ∧ hasse x y c.1 c.2 (g j) ≠ 0 → rank D B (g s) ≤ rank D B (g j) := fun j hj => by
    rw [← (hs s).1, ← (hs j).1]
    exact List.le_of_mem_argmin (hmem j ((hJ j).2 hj)) hs0
  have hk := kstep_some (c := (x, hasse x y c.1 c.2)) hg hsJ hmin
  obtain ⟨s0, sd, sm⟩ := hg s
  refine forall_and.1 fun j => ?_
  obtain ⟨g0, gd, gm⟩ := hg j
  simp only [val_bind, val_pure]
  rw [hk j, val_tab, if_pos j.2]
  by_cases hjs : j = s
  · subst hjs
    have hX : (X - C x : K[X]) ≠ 0 := X_sub_C_ne_zero x
    have hrk : rank D B (C (X - C x) * g j) = rank D B (g j) + (B + 1) := by
      rw [rank_mul hX s0, natDegree_X_sub_C, one_mul]
    have h0 := mul_ne_zero (C_ne_zero.2 hX) s0
    have hd := (natDegree_C_mul_le (X - C x) (g j)).trans sd
    rw [if_pos rfl, if_pos rfl, Function.update_self, hrk, (hs j).1]
    refine ⟨⟨h0, hd, by rw [Nat.add_mod_right, sm]⟩, rfl, fun hl => reads_grid h0 hd hl fun b a => ?_⟩
    simp only [val_bind, val_pure, Counted.val_mul, (hs j).2 hsJ.1 b]
    rw [coeff_C_mul, sub_mul, coeff_sub, coeff_C_mul]
    cases a with
    | zero => simp
    | succ a => simp [coeff_X_mul]
  have hjs' : (j : ℕ) ≠ s := fun e => hjs (Fin.ext e)
  rw [if_neg hjs, if_neg hjs', Function.update_of_ne hjs']
  by_cases hj : v j ≠ 0
  · have hjJ := (hJ j).1 hj
    have hlt : rank D B (g s) < rank D B (g j) := by
      refine lt_of_le_of_ne (hmin j hjJ) fun e => hjs (Fin.ext ?_)
      rw [← gm, ← sm, e]
    obtain ⟨e1, e2⟩ := rank_sub_of_lt (D := D) (B := B) (P := C (C (hasse x y c.1 c.2 (g s))) * g j)
      (Q := C (C (hasse x y c.1 c.2 (g j))) * g s) (by rwa [rank_const hsJ.2 g0, rank_const hjJ.2 s0])
    rw [rank_const hsJ.2 g0] at e1
    have hd := (natDegree_sub_le (C (C (hasse x y c.1 c.2 (g s))) * g j) (C (C (hasse x y c.1 c.2 (g j))) * g s)).trans
      (max_le ((natDegree_C_mul_le _ _).trans gd) ((natDegree_C_mul_le _ _).trans sd))
    rw [if_pos hj, if_pos hjJ, e1, (hs j).1]
    refine ⟨⟨e2, hd, gm⟩, rfl, fun hl => reads_grid e2 hd hl fun b a => ?_⟩
    simp only [val_bind, val_pure, Counted.val_mul, (hs j).2 hjJ.1 b, (hs s).2 hsJ.1 b, hlive j hjJ.1, hlive s hsJ.1,
      coeff_sub, coeff_C_mul]
  · rw [if_neg hj, if_neg fun h => hj ((hJ j).2 h)]
    exact ⟨⟨g0, gd, gm⟩, hs j⟩

theorem row_follows (x y : K) {st : St K} {g : Fin (B + 1) → K[X][X]} (h : Shape D B g ∧ Holds D B M st g) :
    Shape D B (((pairs m).map fun c => (x, hasse x y c.1 c.2)).foldl (Koetter.step D B M) g) ∧
      Holds D B M (row D m B M x y st).val (((pairs m).map fun c => (x, hasse x y c.1 c.2)).foldl (Koetter.step D B M) g) := by
  have hp : ∀ c ∈ pairs m, c.1 < m ∧ c.2 < m := by
    simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_range]
    rintro _ ⟨b, hb, a, ha, rfl⟩
    exact ⟨by omega, hb⟩
  simp only [row, val_bind, val_foldlM]
  generalize pairs m = l at hp
  induction l generalizing st g with
  | nil => exact h
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := hp c List.mem_cons_self
    exact ih (step_follows (fun i hi => val_weights x m _ i (by omega) _ h1)
      (fun j hj => val_weights y m _ j (by omega) _ h2) h) fun e he => hp e (List.mem_cons_of_mem _ he)

theorem run_follows (xs y : Fin N → K) :
    Holds D B M (run xs y D m B M).val (after xs y D m B M (conditions N m)) := by
  have h0 : Shape D B (fun j : Fin (B + 1) => (X : K[X][X]) ^ (j : ℕ)) ∧
      Holds D B M ⟨fun j => D * j * (B + 1) + j, fun j b a => if b = j ∧ a = 0 then 1 else 0⟩
        fun j : Fin (B + 1) => (X : K[X][X]) ^ (j : ℕ) := by
    refine ⟨fun j => ?_, fun j => ⟨?_, fun _ b a => ?_⟩⟩
    · obtain ⟨h1, h2, h3, -⟩ := Inv.start (K := K) (D := D) (B := B) (M := M) j
      exact ⟨h1, h2, h3⟩
    · unfold rank
      rw [support_X_pow, sup_singleton]
      simp
    · by_cases hb : b = j <;> by_cases ha : a = 0 <;> simp [hb, ha, coeff_X_pow, coeff_one]
  have hc : conds xs y m = (List.finRange N).flatMap fun x =>
      (pairs m).map fun c => (xs x, hasse (xs x) (y x) c.1 c.2) := by
    simp [conds, pairs, List.map_flatMap, Function.comp_def]
  unfold after run
  rw [List.take_of_length_le (length_conds xs y).le, hc, List.foldl_flatMap, val_foldlM]
  generalize List.finRange N = l
  revert h0
  generalize (fun j : Fin (B + 1) => (X : K[X][X]) ^ (j : ℕ)) = g
  generalize (⟨fun j => D * j * (B + 1) + j, fun j b a => if b = j ∧ a = 0 then 1 else 0⟩ : St K) = st
  intro h0
  induction l generalizing st g with
  | nil => exact h0.2
  | cons x l ih => exact ih _ _ (row_follows (xs x) (y x) h0)

theorem koetter_runs : RunStmt := by
  intro K _ _ N D m B M xs y
  have hs := run_follows (D := D) (m := m) (B := B) (M := M) xs y
  have hinv := inv_after (D := D) (B := B) (M := M) (m := m) xs y (conditions N m)
  refine ⟨?_, hs⟩
  simp only [solve, val_bind, val_pure, koetter]
  rw [List.find?_congr (p₂ := fun j => @decide (Live D B M (after xs y D m B M (conditions N m) j))
    (Classical.propDecidable _)) fun j _ => by rw [(hs j).1]; exact decide_eq_decide.2 Iff.rfl]
  generalize hj : List.find? _ _ = o
  cases o with
  | none => exact ⟨by simp, by simp, by simp⟩
  | some j =>
    have hl : Live D B M (after xs y D m B M (conditions N m) j) := by simpa using List.find?_some hj
    exact lists_rows ((hs j).2 hl) ((live_iff (hinv j).1 (hinv j).2.1).1 hl)

theorem koetter_control : ControlStmt := by
  unfold ControlStmt
  decide +kernel

end Aggregate.Interp
