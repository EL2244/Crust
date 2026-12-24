import Aggregate.Outer.Statement.Streams

open Finset Aggregate.Iop

namespace Refine.Aggregate.Math.Rows

def leastLoop (xs : List ℕ) (floor top : ℕ) : ℕ → ℕ
  | 0 => top
  | q + 1 => if floor ≤ xs.getD q 0 ∧ xs.getD q 0 < leastLoop xs floor top q then xs.getD q 0
      else leastLoop xs floor top q

def leastFrom (xs : List ℕ) (floor top : ℕ) : ℕ := leastLoop xs floor top xs.length

theorem leastLoop_le (xs : List ℕ) (floor top : ℕ) {m q : ℕ} (hq : q < m) (hf : floor ≤ xs.getD q 0) :
    leastLoop xs floor top m ≤ xs.getD q 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [leastLoop]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h | h
    · have := ih h
      split <;> omega
    · subst h
      split <;> omega

theorem leastLoop_mem (xs : List ℕ) (floor top m : ℕ) : leastLoop xs floor top m = top ∨
    floor ≤ leastLoop xs floor top m ∧ ∃ q < m, leastLoop xs floor top m = xs.getD q 0 := by
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih =>
    rw [leastLoop]
    split
    · rename_i h
      exact Or.inr ⟨h.1, m, Nat.lt_succ_self m, rfl⟩
    · rcases ih with h | ⟨h, q, hq, e⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, q, Nat.lt_succ_of_lt hq, e⟩

theorem leastFrom_le {xs : List ℕ} {floor x : ℕ} (top : ℕ) (hx : x ∈ xs) (hf : floor ≤ x) :
    leastFrom xs floor top ≤ x := by
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
  have e : xs.getD q 0 = xs[q] := List.getD_eq_getElem _ _ hq
  rw [← e] at hf ⊢
  exact leastLoop_le xs floor top hq hf

theorem leastFrom_mem {xs : List ℕ} {floor top : ℕ} (h : leastFrom xs floor top < top) :
    floor ≤ leastFrom xs floor top ∧ leastFrom xs floor top ∈ xs := by
  rcases leastLoop_mem xs floor top xs.length with e | ⟨hf, q, hq, e⟩
  · exact absurd e (Nat.ne_of_lt h)
  · refine ⟨hf, ?_⟩
    rw [leastFrom, e, List.getD_eq_getElem _ _ hq]
    exact List.getElem_mem hq

def rowsFrom (xs : List ℕ) (floor : ℕ) : List ℕ := (xs.toFinset.filter (floor ≤ ·)).sort (· ≤ ·)

theorem rowsFrom_zero (xs : List ℕ) : rowsFrom xs 0 = xs.toFinset.sort (· ≤ ·) := by
  simp [rowsFrom]

theorem rowsFrom_step {xs : List ℕ} {floor top : ℕ} (h : leastFrom xs floor top < top) :
    rowsFrom xs floor = leastFrom xs floor top :: rowsFrom xs (leastFrom xs floor top + 1) := by
  obtain ⟨hf, hm⟩ := leastFrom_mem h
  unfold rowsFrom
  rw [← Finset.sort_insert (· ≤ ·) (fun b hb => by have := (mem_filter.mp hb).2; omega)
    (fun hb => by have := (mem_filter.mp hb).2; omega)]
  congr 1
  ext x
  simp only [mem_filter, mem_insert, List.mem_toFinset]
  constructor
  · rintro ⟨hx, hfx⟩
    have := leastFrom_le top hx hfx
    rcases this.eq_or_lt with e | e
    · exact Or.inl e.symm
    · exact Or.inr ⟨hx, e⟩
  · rintro (e | ⟨hx, e⟩)
    · exact e ▸ ⟨hm, hf⟩
    · exact ⟨hx, by omega⟩

theorem rowsFrom_end {xs : List ℕ} {floor top : ℕ} (hxs : ∀ x ∈ xs, x < top)
    (h : ¬ leastFrom xs floor top < top) : rowsFrom xs floor = [] := by
  unfold rowsFrom
  rw [filter_eq_empty_iff.mpr, sort_empty]
  intro x hx hf
  have hx := List.mem_toFinset.mp hx
  have := leastFrom_le top hx hf
  have := hxs x hx
  omega

theorem rowsFrom_length_le (xs : List ℕ) (floor : ℕ) : (rowsFrom xs floor).length ≤ xs.length := by
  rw [rowsFrom, length_sort]
  exact (card_filter_le _ _).trans (List.toFinset_card_le xs)

theorem sorted_rising (xs : List ℕ) : (xs.toFinset.sort (· ≤ ·)).Pairwise (· < ·) :=
  (sortedLT_sort xs.toFinset).pairwise

theorem mem_sorted {xs : List ℕ} {x : ℕ} : x ∈ xs.toFinset.sort (· ≤ ·) ↔ x ∈ xs := by simp

theorem sorted_length_le (xs : List ℕ) : (xs.toFinset.sort (· ≤ ·)).length ≤ xs.length :=
  rowsFrom_zero xs ▸ rowsFrom_length_le xs 0

theorem sorted_ofFn {t n : ℕ} (x : Fin t → Fin n) :
    (List.ofFn fun h => (x h).val).toFinset.sort (· ≤ ·) = (univ.image fun h => (x h).val).sort (· ≤ ·) := by
  congr 1
  ext y
  simp [List.mem_ofFn]

theorem place_of_loop {l : List ℕ} {x j : ℕ} (hl : l.Pairwise (· < ·)) (hx : x ∈ l) (hj : j ≤ l.length)
    (hlow : ∀ i < j, l.getD i 0 < x) (hend : ¬ (j < l.length ∧ l.getD j 0 < x)) :
    j < l.length ∧ l.getD j 0 = x ∧ j = l.idxOf x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hp := List.pairwise_iff_getElem.mp hl
  have e : j = i := by
    rcases lt_trichotomy j i with h | h | h
    · exact absurd ⟨by omega, by rw [List.getD_eq_getElem _ _ (by omega)]; exact hp j i (by omega) hi h⟩ hend
    · exact h
    · have := hlow i h
      rw [List.getD_eq_getElem _ _ hi] at this
      omega
  subst e
  exact ⟨hi, List.getD_eq_getElem _ _ hi, (List.Nodup.idxOf_getElem (hl.imp ne_of_lt) j hi).symm⟩

theorem lookup_idxOf {α : Type} (d : α) (rows : List (ℕ × α)) {x : ℕ} (hx : x ∈ rows.map Prod.fst) :
    rows.lookup x = some (rows.getD ((rows.map Prod.fst).idxOf x) (0, d)).2 := by
  induction rows with
  | nil => simp at hx
  | cons a rows ih =>
    obtain ⟨a, b⟩ := a
    by_cases h : x = a
    · subst h; simp
    · have hx' : x ∈ rows.map Prod.fst := by simpa [h] using hx
      have hb : (x == a) = false := by simpa using h
      rw [List.lookup_cons, hb, ih hx', List.map_cons, List.idxOf_cons_ne _ (Ne.symm h)]
      rfl

def blocks {α : Type} (w : ℕ) : List ℕ → List α → List (ℕ × List α)
  | [], _ => []
  | x :: xs, l => (x, l.take w) :: blocks w xs (l.drop w)

theorem blocks_fst {α : Type} (w : ℕ) (xs : List ℕ) (l : List α) : (blocks w xs l).map Prod.fst = xs := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih => simp [blocks, ih]

theorem blocks_getD {α : Type} (w : ℕ) (xs : List ℕ) (l : List α) {j : ℕ} (hj : j < xs.length) :
    (blocks w xs l).getD j (0, []) = (xs.getD j 0, (l.drop (j * w)).take w) := by
  induction xs generalizing l j with
  | nil => simp at hj
  | cons x xs ih =>
    rcases j with _ | j
    · simp [blocks]
    · have := ih (l.drop w) (j := j) (by simpa using hj)
      rw [blocks, List.getD_cons_succ, this, List.getD_cons_succ, List.drop_drop]
      congr 3
      ring

theorem lookup_blocks {α : Type} (w : ℕ) {xs : List ℕ} (l : List α) {x : ℕ} (hx : x ∈ xs) :
    (blocks w xs l).lookup x = some ((l.drop (xs.idxOf x * w)).take w) := by
  rw [lookup_idxOf [] _ (by rwa [blocks_fst]), blocks_fst, blocks_getD w xs l (List.idxOf_lt_length_of_mem hx)]

def queryRow (index : List ℕ) (depth q : ℕ) : ℕ :=
  index.getD (q % index.length) 0 >>> (32 * (q / index.length)) &&& (2 ^ depth - 1)

theorem queryRow_eq (index : List ℕ) (depth q : ℕ) : queryRow index depth q =
    index.getD (q % index.length) 0 / 2 ^ (32 * (q / index.length)) % 2 ^ depth := by
  rw [queryRow, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem queryRow_lt (index : List ℕ) (depth q : ℕ) : queryRow index depth q < 2 ^ depth := by
  rw [queryRow_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem query_bounds {t q : ℕ} (hq : q < t) :
    0 < (t + 1) / 2 ∧ q % ((t + 1) / 2) < (t + 1) / 2 ∧ q / ((t + 1) / 2) ≤ 1 := by
  have h : 0 < (t + 1) / 2 := by omega
  refine ⟨h, Nat.mod_lt _ h, Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul h).mpr (by omega))⟩

theorem queryRow_dec {t depth : ℕ} (index : List ℕ) (iw : Fin (Decode.rows t depth).w → Word)
    (hlen : index.length = (t + 1) / 2) (hw : ∀ i, index.getD i.val 0 = (iw i).val) (q : Fin t) :
    queryRow index depth q = ((Decode.rows t depth).run iw q).val := by
  rw [queryRow_eq, hlen]
  exact congrArg (fun v => v / 2 ^ (32 * (q.val / ((t + 1) / 2))) % 2 ^ depth)
    (hw ⟨q % ((t + 1) / 2), (query_bounds q.2).2.1⟩)

theorem queryRows_dec {t depth : ℕ} (index : List ℕ) (iw : Fin (Decode.rows t depth).w → Word)
    (hlen : index.length = (t + 1) / 2) (hw : ∀ i, index.getD i.val 0 = (iw i).val) :
    (List.range t).map (queryRow index depth) = List.ofFn fun q => ((Decode.rows t depth).run iw q).val := by
  refine List.ext_getElem (by simp) fun q h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact queryRow_dec index iw hlen hw ⟨q, by simpa using h1⟩

def Differ {α : Type} (z : ℕ → α) (s j : ℕ) : Prop := (∀ a < s, ∀ b < a, z b ≠ z a) ∧ ∀ b < j, z b ≠ z s

theorem differ_start {α : Type} (z : ℕ → α) : Differ z 1 0 :=
  ⟨fun a ha b hb => by omega, fun b hb => by omega⟩

theorem differ_step {α : Type} (z : ℕ → α) (s j : ℕ) : Differ z s (j + 1) ↔ Differ z s j ∧ z j ≠ z s := by
  unfold Differ
  rw [Nat.forall_lt_succ_right, and_assoc]

theorem differ_next {α : Type} (z : ℕ → α) (s : ℕ) : Differ z (s + 1) 0 ↔ Differ z s s := by
  unfold Differ
  rw [Nat.forall_lt_succ_right]
  simp

theorem differ_end {E : Type} [Field E] {nz : ℕ} (z : ℕ → E) (pt : Fin nz → E × E)
    (hz : ∀ s : Fin nz, z s = (pt s).1) : Differ z nz 0 ↔ Distinct pt := by
  unfold Differ Distinct
  constructor
  · rintro ⟨h, -⟩ a b e
    have e' : z a = z b := by rw [hz, hz]; exact e
    rcases lt_trichotomy a.val b.val with c | c | c
    · exact absurd e' (h b b.2 a c)
    · exact Fin.ext c
    · exact absurd e'.symm (h a a.2 b c)
  · refine fun h => ⟨fun a ha b hb e => ?_, fun b hb => by omega⟩
    have : (⟨b, hb.trans ha⟩ : Fin nz) = ⟨a, ha⟩ := h (by
      show (pt _).1 = (pt _).1
      rw [← hz, ← hz]; exact e)
    have := Fin.mk.inj_iff.mp this
    omega

end Refine.Aggregate.Math.Rows
