import Refine.SeedEngineFirm.Proof.Honest.Rows.Parts
/-! # Rows that are joined one after another -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows)
variable {R : Type} [CommRing R] {r s t u : Rows R} {i : ℕ}

/-- Ends rise up to the last product, and inputs name rows and products. -/
def Ended (r : Rows R) : Prop := r.ends.length = r.lin.length ∧ r.left.length = r.right.length ∧ (r.ends ++ [r.left.length]).Pairwise (· ≤ ·) ∧ r.Closed
def Fine (r : Rows R) : Prop := Ended r ∧ ∀ a ∈ r.inputs, a.1 < r.lin.length ∧ a.2 < r.left.length
/-- The rows of r and then those of t. -/
def cat (r t : Rows R) : Rows R := ⟨r.lin ++ t.lin, r.left ++ t.left, r.right ++ t.right, r.ends ++ t.ends.map (r.left.length + ·),
  r.inputs ++ t.inputs.map fun a => (r.lin.length + a.1, r.left.length + a.2)⟩
def nothing : Rows R := ⟨[], [], [], [], []⟩
omit [CommRing R] in
theorem cat_nothing : cat r nothing = r := by simp [cat, nothing]
omit [CommRing R] in
theorem append_cat (y) : (cat r t).append y = cat r (t.append y) := by
  obtain ⟨l, a⟩ := y
  unfold Rows.append
  dsimp only
  induction l generalizing t with
  | nil => simp [Rows.row, cat]
  | cons p l ih => rw [List.foldl_cons, List.foldl_cons, ← ih]; congr 2; simp [Rows.product, cat]
omit [CommRing R] in
theorem foldl_cat (L : List (List (R × R) × R)) : L.foldl Rows.append (cat r t) = cat r (L.foldl Rows.append t) := by
  induction L generalizing t with
  | nil => rfl
  | cons y L ih => rw [List.foldl_cons, append_cat, ih, List.foldl_cons]
omit [CommRing R] in
theorem start_le (h : Ended r) (hi : i ≤ r.lin.length) : r.start i ≤ r.left.length := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    have lt : i < r.ends.length := by have := h.1; omega
    simpa [Rows.start, lt] using (List.pairwise_append.1 h.2.2.1).2.2 _ (List.getElem_mem lt) _ (List.mem_singleton_self _)
omit [CommRing R] in
theorem start_left (h : Ended r) (hi : i ≤ r.lin.length) : (cat r t).start i = r.start i := by
  simp only [Rows.start, cat, ← List.cons_append, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by have := h.1; simp; omega)]
omit [CommRing R] in
theorem start_right (h : Ended r) (hi : i ≤ t.ends.length) : (cat r t).start (r.lin.length + i) = r.left.length + t.start i := by
  cases i with
  | zero => exact (start_left h le_rfl).trans h.2.2.2
  | succ i => simp [Rows.start, cat, ← h.1, ← Nat.add_assoc, show i < t.ends.length from hi]
theorem value_left (h : Ended r) (hi : i < r.lin.length) : (cat r t).value i = r.value i := by
  unfold Rows.value
  rw [start_left h hi.le, start_left h hi]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have := (Finset.mem_Ico.1 hk).2.trans_le (start_le h hi)
    simp [cat, List.getElem?_append_left, this, h.2.1 ▸ this]
  · simp [cat, List.getElem?_append_left, hi]
theorem value_right (h : Ended r) (hi : i < t.ends.length) : (cat r t).value (r.lin.length + i) = t.value i := by
  unfold Rows.value
  rw [start_right h hi.le, Nat.add_assoc, start_right h hi, Nat.add_comm _ (t.start i), Nat.add_comm _ (t.start _), ← Finset.sum_Ico_add']
  simp [cat, List.getElem?_append_right, h.2.1]
omit [CommRing R] in
theorem Ended.cat (h : Ended r) (h' : Ended t) : Ended (cat r t) := by
  refine ⟨by simp [Rows.cat, h.1, h'.1], by simp [Rows.cat, h.2.1, h'.2.1], ?_, ?_⟩
  · have a := List.pairwise_append.1 h.2.2.1
    have : (Rows.cat r t).ends ++ [(Rows.cat r t).left.length] = r.ends ++ (t.ends ++ [t.left.length]).map (r.left.length + ·) := by simp [Rows.cat]
    rw [this]
    refine List.pairwise_append.2 ⟨a.1, List.pairwise_map.2 (h'.2.2.1.imp (by omega)), fun x hx y hy => ?_⟩
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
    exact (a.2.2 x hx _ (List.mem_singleton_self _)).trans (by omega)
  · have := start_right (t := t) h h'.1.ge
    rw [h'.2.2.2] at this
    simpa [Rows.Closed, Rows.cat] using this
omit [CommRing R] in
theorem Fine.cat (h : Fine r) (h' : Fine t) : Fine (cat r t) := ⟨h.1.cat h'.1, fun a ha => by
  simp only [Rows.cat, List.mem_append, List.mem_map, List.length_append] at ha ⊢
  rcases ha with ha | ⟨b, hb, rfl⟩
  · have := h.2 a ha; omega
  · have := h'.2 b hb; dsimp only; omega⟩
theorem zero_cat (h : Ended r) (h' : Ended t) (a : r.Zero) (b : t.Zero) : (cat r t).Zero := fun i hi => by
  by_cases c : i < r.lin.length
  · rw [value_left h c]; exact a i c
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
    have : j < t.lin.length := by simp [cat] at hi; omega
    rw [value_right h (h'.1 ▸ this)]; exact b j this
theorem inner_cat (h : Fine r) (h' : Fine t) : (cat r t).inner = r.inner ++ t.inner := by
  rw [Rows.inner, show (cat r t).inputs = _ from rfl, cat, List.map_append, List.map_map]
  exact congrArg₂ _ (List.map_congr_left fun a ha => value_left h.1 (h.2 a ha).1)
    (List.map_congr_left fun a ha => value_right h.1 (h'.1.1 ▸ (h'.2 a ha).1))
/-- One input is entered. -/
def ent (e : List R) (r : Rows R) (a : (ℕ × ℕ) × ℕ) : Rows R :=
  { r with lin := r.lin.modify a.1.1 (· - e.getD a.2 0), right := r.right.set a.1.2 (e.getD a.2 0) }
theorem enter_eq (e : List R) : r.enter e = r.inputs.zipIdx.foldl (ent e) r := rfl
theorem ent_keeps (e : List R) (l : List ((ℕ × ℕ) × ℕ)) : let y := l.foldl (ent e) r
    y.lin.length = r.lin.length ∧ y.right.length = r.right.length ∧ y.left = r.left ∧ y.ends = r.ends ∧ y.inputs = r.inputs := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih => simpa [ent] using ih (r := ent e r a)
theorem Ended.enter (h : Ended r) (e) : Ended (r.enter e) := by
  obtain ⟨a, b, c, d, -⟩ := ent_keeps (r := r) e r.inputs.zipIdx
  rw [enter_eq, Ended, Rows.Closed, Rows.start, a, b, c, d]
  exact h
theorem modify_left {α : Type} {a b : List α} (h : i < a.length) (f) : (a ++ b).modify i f = a.modify i f ++ b :=
  List.ext_getElem? fun k => by
    by_cases c : k < a.length
    · rw [List.getElem?_append_left (by simpa using c), List.getElem?_modify, List.getElem?_modify, List.getElem?_append_left c]
    · simp [List.getElem?_append_right, Nat.le_of_not_lt c, show i ≠ k by omega]
theorem modify_right {α : Type} {a b : List α} (f) : (a ++ b).modify (a.length + i) f = a ++ b.modify i f :=
  List.ext_getElem? fun k => by
    by_cases c : k < a.length
    · simp [List.getElem?_append_left, c, show a.length + i ≠ k by omega]
    · simp [List.getElem?_modify, List.getElem?_append_right, Nat.le_of_not_lt c, show a.length + i = k ↔ i = k - a.length by omega]
theorem enter_cat (h : Fine r) {e e' : List R} (he : e.length = r.inputs.length) : (cat r t).enter (e ++ e') = cat (r.enter e) (t.enter e') := by
  have one (l : List ((ℕ × ℕ) × ℕ)) (r : Rows R) (hl : ∀ a ∈ l, a.1.1 < r.lin.length ∧ a.1.2 < r.right.length ∧ a.2 < e.length) :
      l.foldl (ent (e ++ e')) (cat r t) = cat (l.foldl (ent e) r) t := by
    induction l generalizing r with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨a1, a2, a3⟩ := hl a (by simp)
      rw [List.foldl_cons, List.foldl_cons, ← ih _ fun b hb => by simpa [ent] using hl b (by simp [hb])]
      congr 1
      simp [ent, cat, modify_left a1, List.set_append_left _ _ a2, List.getElem?_append_left a3]
  have two (l : List (ℕ × ℕ)) (n : ℕ) (r t : Rows R) (q : r.left.length = r.right.length) :
      ((l.map fun a => (r.lin.length + a.1, r.left.length + a.2)).zipIdx (e.length + n)).foldl (ent (e ++ e')) (cat r t) =
        cat r ((l.zipIdx n).foldl (ent e') t) := by
    induction l generalizing n t with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.zipIdx_cons, List.zipIdx_cons, List.foldl_cons, List.foldl_cons, ← ih, Nat.add_assoc]
      congr 1
      simp [ent, cat, modify_right, q, List.set_append_right, List.getElem?_append_right]
  obtain ⟨a, b, c, -⟩ := ent_keeps (r := r) e r.inputs.zipIdx
  rw [enter_eq, show (cat r t).inputs = _ from rfl, cat, List.zipIdx_append, List.foldl_append, ← cat, one _ _ fun x hx => by
    obtain ⟨q, w⟩ := List.mem_zipIdx' (i := x.2) (x := x.1) hx
    have := h.2 x.1 (w ▸ List.getElem_mem q)
    exact ⟨this.1, h.1.2.1 ▸ this.2, he ▸ q⟩, Nat.zero_add, ← he, ← a, ← c]
  exact two _ 0 _ _ (by rw [c, b, h.1.2.1])
/-- The rows after further terms, each of which joins one row. -/
def bump (r : Rows R) (sp : List (ℕ × R)) : Rows R := { r with lin := sp.foldl (fun l a => l.modify a.1 (· + a.2)) r.lin }
theorem bump_length (sp : List (ℕ × R)) : (bump r sp).lin.length = r.lin.length :=
  List.foldlRecOn (motive := fun l : List R => l.length = r.lin.length) _ _ rfl fun _ h _ _ => by simpa using h
theorem Fine.bump (h : Fine r) (sp) : Fine (bump r sp) := by
  unfold Fine Ended Rows.Closed
  rw [bump_length]; exact h
theorem bump_cat {sp sp' : List (ℕ × R)} (h : ∀ a ∈ sp, a.1 < r.lin.length) :
    bump (cat r t) (sp ++ sp'.map fun a => (r.lin.length + a.1, a.2)) = cat (bump r sp) (bump t sp') := by
  have one (l : List (ℕ × R)) (x y : List R) (hl : ∀ a ∈ l, a.1 < x.length) :
      l.foldl (fun l a => l.modify a.1 (· + a.2)) (x ++ y) = l.foldl (fun l a => l.modify a.1 (· + a.2)) x ++ y := by
    induction l generalizing x with
    | nil => rfl
    | cons a l ih => rw [List.foldl_cons, modify_left (hl a (by simp)), ih _ fun b hb => by simpa using hl b (by simp [hb]), List.foldl_cons]
  have two (l : List (ℕ × R)) (x y : List R) : (l.map fun a => (x.length + a.1, a.2)).foldl (fun l a => l.modify a.1 (· + a.2)) (x ++ y) =
      x ++ l.foldl (fun l a => l.modify a.1 (· + a.2)) y := by
    induction l generalizing y with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.foldl_cons, modify_right, ih, List.foldl_cons]
  have := bump_length (r := r) sp
  unfold bump at this ⊢
  simp only [cat, List.foldl_append, one _ _ _ h, this]
  rw [← this, two]
/-- The rows are zero once the further terms have joined and the inner values are entered. -/
def Nil (r : Rows R) (sp : List (ℕ × R)) : Prop := ((bump r sp).enter r.inner).Zero
/-- Rows of one shape whose sum is zero. -/
structure Good (r s : Rows R) (sp : List (ℕ × R)) : Prop where
  fine : Fine r ∧ Fine s
  same : r.ends = s.ends ∧ r.inputs = s.inputs
  more : ∀ a ∈ sp, a.1 < r.lin.length
  nil : Nil (r.add s) sp
omit [CommRing R] in
theorem same_lengths (h : Fine r) (h' : Fine s) (e : r.ends = s.ends) :
    r.lin.length = s.lin.length ∧ r.left.length = s.left.length ∧ r.right.length = s.right.length := by
  have a : r.lin.length = s.lin.length := by rw [← h.1.1, e, h'.1.1]
  have b : r.left.length = s.left.length := by rw [← h.1.2.2.2, ← h'.1.2.2.2, Rows.start, Rows.start, e, a]
  exact ⟨a, b, by rw [← h.1.2.1, b, h'.1.2.1]⟩
theorem Fine.add (h : Fine r) (h' : Fine s) (e : r.ends = s.ends) : Fine (r.add s) := by
  obtain ⟨a, b, c⟩ := same_lengths h h' e
  simpa only [Fine, Ended, Rows.Closed, Rows.start, Rows.add, List.length_zipWith, ← a, ← b, ← c, min_self] using h
theorem Good.cat {sp sp'} (h : Good r s sp) (h' : Good t u sp') : Good (cat r t) (cat s u) (sp ++ sp'.map fun a => (r.lin.length + a.1, a.2)) := by
  obtain ⟨a, b, c⟩ := same_lengths h.fine.1 h.fine.2 h.same.1
  have F := h.fine.1.add h.fine.2 h.same.1
  have F' := h'.fine.1.add h'.fine.2 h'.same.1
  have l : (r.add s).lin.length = r.lin.length := by simp [Rows.add, a]
  refine ⟨⟨h.fine.1.cat h'.fine.1, h.fine.2.cat h'.fine.2⟩, by simp only [Rows.cat, h.same.1, h.same.2, h'.same.1, h'.same.2, a, b, and_self],
    fun x hx => ?_, ?_⟩
  · simp only [Rows.cat, List.mem_append, List.mem_map, List.length_append] at hx ⊢
    rcases hx with hx | ⟨y, hy, rfl⟩
    · have := h.more x hx; omega
    · have := h'.more y hy; dsimp only; omega
  · have e : (Rows.cat r t).add (Rows.cat s u) = Rows.cat (r.add s) (t.add u) := by
      simp [Rows.cat, Rows.add, List.zipWith_append, a, b, c]
    rw [Nil, e, inner_cat F F', ← l, bump_cat (l ▸ h.more), enter_cat (F.bump _) (by simp [Rows.inner, bump])]
    exact zero_cat ((F.bump _).1.enter _) ((F'.bump _).1.enter _) h.nil h'.nil

/-! ## Blocks of whole rows -/
/-- The rows of a list, with these inputs. -/
def block (L : List (List (R × R) × R)) (J : List (ℕ × ℕ)) : Rows R := { L.foldl Rows.append nothing with inputs := J }
omit [CommRing R] in
theorem append_one (y : List (R × R) × R) : (nothing : Rows R).append y = ⟨[y.2], y.1.map (·.1), y.1.map (·.2), [y.1.length], []⟩ := by
  have (l : List (R × R)) (r : Rows R) : l.foldl (fun r p => r.product p.1 p.2) r = { r with left := r.left ++ l.map (·.1), right := r.right ++ l.map (·.2) } := by
    induction l generalizing r with
    | nil => simp
    | cons a l ih => rw [List.foldl_cons, ih]; simp [Rows.product]
  simp [Rows.append, this, Rows.row, nothing]
omit [CommRing R] in
theorem rows_cons (y) (L : List (List (R × R) × R)) : (y :: L).foldl Rows.append nothing = cat (nothing.append y) (L.foldl Rows.append nothing) := by
  rw [← foldl_cat, cat_nothing, List.foldl_cons]
omit [CommRing R] in
theorem rows_facts (L : List (List (R × R) × R)) : let r := L.foldl Rows.append nothing
    Ended r ∧ r.inputs = [] ∧ r.lin = L.map (·.2) ∧ r.left = L.flatMap (·.1.map (·.1)) ∧ r.right = L.flatMap (·.1.map (·.2)) := by
  induction L with
  | nil => simp [nothing, Ended, Rows.Closed, Rows.start]
  | cons y L ih =>
    obtain ⟨a, b, c, d, e⟩ := ih
    rw [rows_cons, append_one]
    exact ⟨Ended.cat (by simp [Ended, Rows.Closed, Rows.start]) a, by simp [cat, b], by simp [cat, c], by simp [cat, d], by simp [cat, e]⟩
omit [CommRing R] in
theorem rows_ends {L L' : List (List (R × R) × R)} (h : List.Forall₂ (fun y z => y.1.length = z.1.length) L L') :
    (L.foldl Rows.append nothing).ends = (L'.foldl Rows.append nothing).ends := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [rows_cons, rows_cons, append_one, append_one]; simp [cat, a, ih]
omit [CommRing R] in
theorem block_nil (L : List (List (R × R) × R)) : block L [] = L.foldl Rows.append nothing := by
  rw [block, ← (rows_facts L).2.1]
omit [CommRing R] in
theorem foldl_block (L : List (List (R × R) × R)) : L.foldl Rows.append r = cat r (block L []) := by
  rw [block_nil, ← foldl_cat, cat_nothing]
theorem rows_value (L : List (List (R × R) × R)) (hi : i < L.length) :
    (L.foldl Rows.append nothing).value i = (L[i].1.map fun p => p.1 * p.2).sum + L[i].2 := by
  induction L generalizing i with
  | nil => cases hi
  | cons y L ih =>
    have E : Ended ((nothing : Rows R).append y) := by rw [append_one]; simp [Ended, Rows.Closed, Rows.start]
    rw [rows_cons]
    cases i with
    | zero =>
      rw [value_left E (by simp [append_one]), append_one]
      simp only [Rows.value, Rows.start, List.getD_cons_zero, List.getD_cons_succ, ← Finset.range_eq_Ico, Finset.sum_range_list, List.getElem_cons_zero]
      congr 2
      exact List.ext_getElem (by simp) fun k h _ => by simp at h; simp [h]
    | succ i =>
      have := value_right (t := L.foldl Rows.append nothing) (i := i) E (by rw [(rows_facts L).1.1, (rows_facts L).2.2.1]; simpa using hi)
      rw [show ((nothing : Rows R).append y).lin.length = 1 by simp [append_one], Nat.add_comm] at this
      rw [this, ih]; rfl
/-- The sum of two rows. -/
def plus (y z : List (R × R) × R) : List (R × R) × R := (List.zipWith (fun a b => (a.1 + b.1, a.2 + b.2)) y.1 z.1, y.2 + z.2)
theorem rows_add {L L' : List (List (R × R) × R)} (h : List.Forall₂ (fun y z => y.1.length = z.1.length) L L') :
    (L.foldl Rows.append nothing).add (L'.foldl Rows.append nothing) = (List.zipWith plus L L').foldl Rows.append nothing := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    rw [List.zipWith_cons_cons, rows_cons, rows_cons, rows_cons, ← ih, append_one, append_one, append_one]
    simp [cat, Rows.add, plus, List.zipWith_append, a, List.map_zipWith, List.zipWith_map]
theorem bump_value (sp : List (ℕ × R)) (hi : i < r.lin.length) : (bump r sp).value i = r.value i + ((sp.filter (·.1 = i)).map (·.2)).sum := by
  have (l : List R) (hl : i < l.length) : (sp.foldl (fun l a => l.modify a.1 (· + a.2)) l).getD i 0 = l.getD i 0 + ((sp.filter (·.1 = i)).map (·.2)).sum := by
    induction sp generalizing l with
    | nil => simp
    | cons a sp ih =>
      rw [List.foldl_cons, ih _ (by simpa using hl)]
      by_cases c : a.1 = i <;> simp [c, hl, add_assoc]
  simp only [Rows.value, bump, this _ hi, add_assoc]; rfl
/-- Rows with no input, whose sums are zero with their further terms. -/
theorem good_block {L L' : List (List (R × R) × R)} {sp} (h : List.Forall₂ (fun y z => y.1.length = z.1.length) L L') (hs : ∀ a ∈ sp, a.1 < L.length)
    (z : ∀ i (h : i < L.length) (h' : i < L'.length), ((plus L[i] L'[i]).1.map fun p => p.1 * p.2).sum + (L[i].2 + L'[i].2) +
      ((sp.filter (·.1 = i)).map (·.2)).sum = 0) : Good (block L []) (block L' []) sp := by
  rw [block_nil, block_nil]
  have F (L : List (List (R × R) × R)) : Fine (L.foldl Rows.append nothing) := ⟨(rows_facts L).1, by simp [(rows_facts L).2.1]⟩
  refine ⟨⟨F L, F L'⟩, ⟨rows_ends h, by rw [(rows_facts L).2.1, (rows_facts L').2.1]⟩, by simpa [(rows_facts L).2.2.1] using hs, ?_⟩
  rw [Nil, rows_add h, enter_eq, show (bump _ sp).inputs = [] from (rows_facts _).2.1]
  intro i hi
  rw [List.zipIdx_nil, List.foldl_nil, bump_length] at hi
  have lt : i < (List.zipWith plus L L').length := by simpa only [(rows_facts _).2.2.1, List.length_map] using hi
  rw [List.zipIdx_nil, List.foldl_nil, bump_value _ hi, rows_value _ lt, List.getElem_zipWith]
  exact z i _ _
theorem Good.rows {sp} (g : Good r s sp) {L L' : List (List (R × R) × R)} (h : List.Forall₂ (fun y z => y.1.length = z.1.length ∧
    ((plus y z).1.map fun p => p.1 * p.2).sum + (y.2 + z.2) = 0) L L') : Good (L.foldl Rows.append r) (L'.foldl Rows.append s) sp := by
  rw [foldl_block, foldl_block]
  simpa using g.cat (good_block (sp := []) (h.imp fun _ _ c => c.1) nofun fun i a b => by simpa using ((List.forall₂_iff_get.1 h).2 i a b).2)

end Refine.SeedEngineFirm.Honest.Rows
