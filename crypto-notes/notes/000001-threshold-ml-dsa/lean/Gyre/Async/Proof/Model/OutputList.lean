import Gyre.Async.Statement.Model.Outputs

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Output

variable {α β : Type}

theorem getD_append_left (l l' : List α) (d : α) {i : ℕ} (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right (l l' : List α) (d : α) {i : ℕ} (h : l.length ≤ i) :
    (l ++ l').getD i d = l'.getD (i - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem length_flatMap_const (L : List α) (f : α → List β) (w : ℕ) (hw : ∀ a ∈ L, (f a).length = w) :
    (L.flatMap f).length = L.length * w := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append, hw a (by simp), ih fun b hb => hw b (by simp [hb]),
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem getD_flatMap_const (L : List α) (f : α → List β) (w : ℕ) (hw : ∀ a ∈ L, (f a).length = w) (d : β) :
    ∀ (i j : ℕ) (hi : i < L.length), j < w → (L.flatMap f).getD (i * w + j) d = (f L[i]).getD j d := by
  induction L with
  | nil => intro i j hi; simp at hi
  | cons a L ih =>
    intro i j hi hj
    have hl : (f a).length = w := hw a (by simp)
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add, getD_append_left _ _ _ (by omega)]
      rfl
    | succ i =>
      rw [getD_append_right _ _ _ (by rw [hl, Nat.succ_mul]; omega)]
      have e : (i + 1) * w + j - (f a).length = i * w + j := by rw [hl, Nat.succ_mul]; omega
      rw [e, ih (fun b hb => hw b (by simp [hb])) i j (by simp at hi; omega) hj]
      rfl

theorem getD_range_map (n : ℕ) (F : ℕ → α) (d : α) (i : ℕ) :
    ((List.range n).map F).getD i d = if i < n then F i else d := by
  by_cases h : i < n
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [if_neg h, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    rfl

theorem range_add_map (F : ℕ → α) (a : ℕ) : ∀ b, (List.range (a + b)).map F =
    (List.range a).map F ++ (List.range b).map fun g => F (a + g) := by
  intro b
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, List.map_append, ih, List.range_succ, List.map_append,
      List.append_assoc]
    simp

theorem flatten_range_map (F : ℕ → α) (w : ℕ) : ∀ m,
    ((List.range m).map fun k => (List.range w).map fun g => F (k * w + g)).flatten =
      (List.range (m * w)).map F := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih, Nat.succ_mul, range_add_map]
    simp

theorem mem_of_lookup {b : β} {a : ℕ} : ∀ {l : List (ℕ × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by simp [List.lookup] at h
  | (k, v) :: l, h => by
    by_cases e : a = k
    · subst e
      simp [List.lookup] at h
      simp [h]
    · have h' : l.lookup a = some b := by
        rwa [List.lookup, beq_false_of_ne e] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h')

theorem list_eq_of_fst : ∀ {l l' : List (α × β)}, l.map (·.1) = l'.map (·.1) →
    (∀ y ∈ l, ∀ y' ∈ l', y.1 = y'.1 → y.2 = y'.2) → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | y :: l, y' :: l', h, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h
    have e := h2 y (by simp) y' (by simp) h.1
    rw [list_eq_of_fst h.2 fun a ha b hb => h2 a (by simp [ha]) b (by simp [hb])]
    rw [Prod.ext h.1 e]

theorem length_filterMap_of_isSome {f : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, (f a).isSome = true) →
    (l.filterMap f).length = l.length
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a (by simp))
    rw [List.filterMap_cons, hb]
    simp only [List.length_cons]
    rw [length_filterMap_of_isSome fun x hx => h x (by simp [hx])]

end Output

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

namespace Output

theorem padded_getD (f : ℕ) (xs : List A) (i : ℕ) : (padded f xs).getD i 0 = xs.getD i 0 := by
  have e := flatten_range_map (fun i => xs.getD i 0) (f + 1) ((xs.length + f) / (f + 1))
  have e2 : padded f xs = (List.range ((xs.length + f) / (f + 1) * (f + 1))).map fun i => xs.getD i 0 := e
  rw [e2, getD_range_map]
  split_ifs with h
  · rfl
  · have h1 := Nat.div_add_mod' (xs.length + f) (f + 1)
    have h2 := Nat.mod_lt (xs.length + f) (show 0 < f + 1 by omega)
    have h3 : xs.length ≤ i := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h3]
    rfl

theorem flat_length (xs : List (A × A)) : (flat xs).length = 2 * xs.length := by
  unfold flat
  rw [length_flatMap_const xs _ 2 fun _ _ => rfl, Nat.mul_comm]

theorem flat_getD (xs : List (A × A)) {g : ℕ} (hg : g < xs.length) :
    (flat xs).getD (2 * g) 0 = xs[g].1 ∧ (flat xs).getD (2 * g + 1) 0 = xs[g].2 := by
  unfold flat
  constructor
  · rw [show 2 * g = g * 2 + 0 by ring, getD_flatMap_const xs _ 2 (fun _ _ => rfl) 0 g 0 hg (by omega)]
    rfl
  · rw [show 2 * g + 1 = g * 2 + 1 by ring, getD_flatMap_const xs _ 2 (fun _ _ => rfl) 0 g 1 hg (by omega)]
    rfl

theorem pairsAt_length (cs : List A) (k m : ℕ) : (pairsAt cs k m).length = m := by simp [pairsAt]

theorem pairsAt_eq {cs : List A} {k : ℕ} {xs : List (A × A)}
    (h : ∀ i < 2 * xs.length, cs.getD (k + i) 0 = (flat xs).getD i 0) : pairsAt cs k xs.length = xs := by
  apply List.ext_getElem (by simp [pairsAt])
  intro g h1 h2
  simp only [pairsAt, List.getElem_map, List.getElem_range]
  obtain ⟨e1, e2⟩ := flat_getD xs h2
  rw [h (2 * g) (by omega), Nat.add_assoc, h (2 * g + 1) (by omega), e1, e2]

theorem pairsAt_flat (xs : List (A × A)) : pairsAt (flat xs) 0 xs.length = xs :=
  pairsAt_eq fun i _ => by rw [Nat.zero_add]

theorem pairsAt_parts (L : List ℕ) (G : ℕ → List (A × A)) {m : ℕ} (hm : ∀ j ∈ L, (G j).length = m) {i : ℕ}
    (hi : i < L.length) {cs : List A} {k : ℕ}
    (h : ∀ u < L.length * (2 * m), cs.getD (k + u) 0 = (L.flatMap fun j => flat (G j)).getD u 0) :
    pairsAt cs (k + 2 * m * i) m = G L[i] := by
  have hl := hm L[i] (List.getElem_mem hi)
  rw [← hl]
  refine pairsAt_eq fun u hu => ?_
  rw [hl] at hu ⊢
  have hlt : 2 * m * i + u < L.length * (2 * m) := by
    calc 2 * m * i + u < 2 * m * i + 2 * m := by omega
      _ = (i + 1) * (2 * m) := by ring
      _ ≤ L.length * (2 * m) := Nat.mul_le_mul_right _ hi
  rw [Nat.add_assoc, h _ hlt, Nat.mul_comm (2 * m) i,
    getD_flatMap_const L _ (2 * m) (fun a ha => by rw [flat_length, hm a ha]) 0 i u hi hu]

end Output

end Gyre.Async
