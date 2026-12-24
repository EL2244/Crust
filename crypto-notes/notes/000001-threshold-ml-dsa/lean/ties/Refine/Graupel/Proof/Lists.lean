import Refine.Graupel.Proof.Wire
/-! # Lists by party or attempt, and their bytes -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable {β : Type} {n m : ℕ}
/-- The place of j among the members of S, in rising order. -/
abbrev place (S : Finset (Fin n)) (j : Fin n) : ℕ := #{i ∈ S | i < j}
theorem sorted_lt_iff {l : List (Fin n)} (hs : l.Pairwise (· < ·)) {a b : ℕ} (ha : a < l.length) (hb : b < l.length) :
    l[a] < l[b] ↔ a < b := by
  constructor
  · intro h; by_contra hab
    rcases (not_lt.1 hab).lt_or_eq with hab | rfl
    · exact absurd (List.pairwise_iff_getElem.1 hs b a hb ha hab) (not_lt.2 h.le)
    · exact lt_irrefl _ h
  · intro h; exact List.pairwise_iff_getElem.1 hs a b ha hb h
theorem place_eq_idxOf {S : Finset (Fin n)} {l : List (Fin n)} (hs : l.Pairwise (· < ·)) (hl : ∀ x, x ∈ l ↔ x ∈ S)
    {j : Fin n} (h : j ∈ S) : place S j = l.idxOf j := by
  have hm : j ∈ l := (hl j).2 h
  have hk : l.idxOf j < l.length := List.idxOf_lt_length_iff.2 hm
  have hj : l[l.idxOf j] = j := List.getElem_idxOf hk
  have e : ({i ∈ S | i < j} : Finset _) = (l.take (l.idxOf j)).toFinset := by
    ext i
    simp only [Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨hi, hlt⟩
      obtain ⟨m, hm', rfl⟩ := List.getElem_of_mem ((hl i).2 hi)
      have : m < l.idxOf j := (sorted_lt_iff hs hm' hk).1 (by rw [hj]; exact hlt)
      exact List.mem_iff_getElem.2 ⟨m, by simp; omega, by simp⟩
    · intro hi
      obtain ⟨m, hm', rfl⟩ := List.getElem_of_mem hi
      simp only [List.length_take, lt_min_iff] at hm'
      refine ⟨(hl _).1 (by simp), ?_⟩
      simp only [List.getElem_take]
      have := (sorted_lt_iff hs hm'.2 hk).2 hm'.1
      rwa [hj] at this
  rw [place, e, List.toFinset_card_of_nodup (hs.nodup.sublist (List.take_sublist _ _)), List.length_take]
  omega
theorem sort_pairwise (S : Finset (Fin n)) : (S.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
theorem sort_eq_filter (S : Finset (Fin n)) : S.sort = (List.finRange n).filter (· ∈ S) :=
  List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ h h' => absurd h (not_lt.2 h'.le)) (sort_pairwise S)
    ((List.pairwise_lt_finRange n).filter _)
    ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ((List.nodup_finRange n).filter _)).2 (by simp))
theorem filterMap_map_some {α : Type} (l : List α) (L : α → Option β) :
    (l.filterMap L).map some = (l.filter fun k => (L k).isSome).map L := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : L a <;> simp [h, ih]
theorem place_lt {S : Finset (Fin n)} {j : Fin n} (h : j ∈ S) : place S j < #S := by
  exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨j, h, lt_irrefl _⟩)
theorem sort_place {S : Finset (Fin n)} {j : Fin n} (h : j ∈ S) : S.sort[place S j]? = some j := by
  rw [place_eq_idxOf (sort_pairwise S) (fun x => Finset.mem_sort _) h]
  have hk := List.idxOf_lt_length_iff.2 ((Finset.mem_sort (· ≤ ·)).2 h)
  simp [List.getElem?_eq_getElem hk, List.getElem_idxOf hk]
theorem exists_place {S : Finset (Fin n)} {k : ℕ} (h : k < #S) : ∃ j ∈ S, place S j = k := by
  have hk : k < (S.sort (· ≤ ·)).length := by simpa using h
  refine ⟨(S.sort (· ≤ ·))[k], (Finset.mem_sort _).1 (List.getElem_mem _), ?_⟩
  rw [place_eq_idxOf (sort_pairwise S) (fun x => Finset.mem_sort _) ((Finset.mem_sort _).1 (List.getElem_mem _))]
  exact (sort_pairwise S).nodup.idxOf_getElem k hk
theorem place_lt_place {S : Finset (Fin n)} {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) : place S i < place S j ↔ i < j := by
  have a := sort_place hi; have b := sort_place hj
  rw [List.getElem?_eq_some_iff] at a b
  obtain ⟨ha, ea⟩ := a; obtain ⟨hb, eb⟩ := b
  rw [← sorted_lt_iff (sort_pairwise S) ha hb, ea, eb]
theorem place_eq_zero {S : Finset (Fin n)} {j : Fin n} (h : j ∈ S) : place S j = 0 ↔ IsLeast (S : Set (Fin n)) j := by
  simp only [place, Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_lt, IsLeast, mem_lowerBounds, Finset.mem_coe]
  exact ⟨fun hh => ⟨h, hh⟩, fun hh => hh.2⟩
theorem support_of_on {S : Finset (Fin n)} {L : Fin n → Option β} (h : On (· ∈ S) L) : support L = S := by
  ext k; simpa [support] using h k
theorem on_support (L : Fin n → Option β) : On (· ∈ support L) L := by
  intro k; simp [support]
theorem entries_map_some {S : Finset (Fin n)} {L : Fin n → Option β} (h : On (· ∈ S) L) :
    (entries L).map some = S.sort.map L := by
  rw [entries, filterMap_map_some, sort_eq_filter]
  congr 1
  exact List.filter_congr fun k _ => Bool.eq_iff_iff.2 ((h k).trans decide_eq_true_iff.symm)
theorem entries_length {S : Finset (Fin n)} {L : Fin n → Option β} (h : On (· ∈ S) L) : (entries L).length = #S := by
  simpa using congrArg List.length (entries_map_some h)
theorem entries_place {S : Finset (Fin n)} {L : Fin n → Option β} (h : On (· ∈ S) L) {j : Fin n} (hj : j ∈ S) :
    (entries L)[place S j]? = L j := by
  have e := congrArg (·[place S j]?) (entries_map_some h)
  simp only [List.getElem?_map, sort_place hj, Option.map_some] at e
  cases hh : (entries L)[place S j]? with
  | none => rw [hh] at e; exact absurd e (by simp)
  | some v => rw [hh] at e; exact Option.some.inj e
theorem entries_map {γ : Type} (L : Fin n → Option β) (f : β → γ) : entries (fun k => (L k).map f) = (entries L).map f := by
  simp [entries, List.map_filterMap]
theorem entries_inj {S : Finset (Fin n)} {L L' : Fin n → Option β} (h : On (· ∈ S) L) (h' : On (· ∈ S) L')
    (e : entries L = entries L') : L = L' := by
  funext j
  by_cases hj : j ∈ S
  · rw [← entries_place h hj, ← entries_place h' hj, e]
  · have a := (h j).not.2 hj; have b := (h' j).not.2 hj
    simp only [Option.not_isSome_iff_eq_none] at a b
    rw [a, b]
theorem exists_entries (S : Finset (Fin n)) (l : List β) (h : l.length = #S) : ∃ L, On (· ∈ S) L ∧ entries L = l := by
  have on : On (· ∈ S) (fun j => if j ∈ S then l[place S j]? else none) := fun j => by
    by_cases hj : j ∈ S <;> simp [hj, h]
    exact place_lt hj
  refine ⟨_, on, List.ext_getElem? fun k => ?_⟩
  by_cases hk : k < #S
  · obtain ⟨j, hj, rfl⟩ := exists_place hk
    rw [entries_place on hj]; simp [hj]
  · rw [List.getElem?_eq_none (by rw [entries_length on]; omega), List.getElem?_eq_none (by omega)]
theorem row_length (l : List (Fin m → Fin 256)) : (row l).length = m * l.length := by
  induction l with
  | nil => simp [row]
  | cons a l ih => simp [row] at ih ⊢; rw [ih]; ring
theorem row_piece (l : List (Fin m → Fin 256)) (k : ℕ) (v : Fin m → Fin 256) (h : l[k]? = some v) :
    ((row l).drop (m * k)).take m = List.ofFn v := by
  induction l generalizing k with
  | nil => simp at h
  | cons a l ih =>
    have e : row (a :: l) = List.ofFn a ++ row l := by simp [row]
    cases k with
    | zero => simp at h; rw [e, h]; simp
    | succ k =>
      rw [e, show m * (k + 1) = (List.ofFn a).length + m * k by simp; ring, List.drop_length_add_append]
      exact ih k (by simpa using h)
theorem row_inj {l l' : List (Fin m → Fin 256)} (hm : 0 < m) (h : row l = row l') : l = l' := by
  have hl : l.length = l'.length := by
    have := congrArg List.length h
    rw [row_length, row_length] at this
    exact Nat.eq_of_mul_eq_mul_left hm this
  refine List.ext_getElem hl fun k h1 h2 => List.ofFn_injective ?_
  rw [← row_piece l k _ (List.getElem?_eq_getElem h1), ← row_piece l' k _ (List.getElem?_eq_getElem h2), h]
theorem exists_row (x : Bytes) (k : ℕ) (h : x.length = m * k) : ∃ l : List (Fin m → Fin 256), l.length = k ∧ row l = x := by
  induction k generalizing x with
  | zero => exact ⟨[], rfl, (List.length_eq_zero_iff.1 h).symm⟩
  | succ k ih =>
    obtain ⟨l, hl, e⟩ := ih (x.drop m) (by simp [h]; rw [Nat.mul_succ]; omega)
    refine ⟨fix m (x.take m) :: l, by simp [hl], ?_⟩
    have : row (fix m (x.take m) :: l) = List.ofFn (fix m (x.take m)) ++ row l := by simp [row]
    rw [this, e, ofFn_fix m _ (by simp [h, Nat.mul_succ]), List.take_append_drop]
theorem numbers_length (S : Finset Party) : (numbers S).length = #S := by
  simp [numbers]
theorem numbers_place {S : Finset Party} {j : Party} (h : j ∈ S) : ((numbers S)[place S j]!).val = j.val + 1 := by
  have := j.2
  simp [numbers, List.getElem!_eq_getElem?_getD, sort_place h, Fin.ofNat]
  omega
theorem numbers_inj {S S' : Finset Party} (h : numbers S = numbers S') : S = S' := by
  have e : S.sort = S'.sort := (List.map_injective_iff.2 fun (a b : Party) hab => by
    have e := congrArg Fin.val hab; have := a.2; have := b.2
    simp only [Fin.val_ofNat] at e; exact Fin.ext (by omega)) h
  ext j; rw [← Finset.mem_sort (· ≤ ·), e, Finset.mem_sort]
theorem attemptBytes_length (I : Finset Attempt) : (attemptBytes I).length = #I := by
  simp [attemptBytes]
theorem attemptBytes_place {I : Finset Attempt} {a : Attempt} (h : a ∈ I) : ((attemptBytes I)[place I a]!).val = a.val := by
  have := a.2
  simp [attemptBytes, List.getElem!_eq_getElem?_getD, sort_place h, Fin.ofNat]
  omega
theorem attemptBytes_inj {I I' : Finset Attempt} (h : attemptBytes I = attemptBytes I') : I = I' := by
  have e : I.sort = I'.sort := (List.map_injective_iff.2 fun (a b : Attempt) hab => by
    have e := congrArg Fin.val hab; have := a.2; have := b.2
    simp only [Fin.val_ofNat] at e; exact Fin.ext (by omega)) h
  ext j; rw [← Finset.mem_sort (· ≤ ·), e, Finset.mem_sort]
theorem flatMap_length_const {α γ : Type} (l : List α) (f : α → List γ) (c : ℕ) (h : ∀ a ∈ l, (f a).length = c) :
    (l.flatMap f).length = c * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, h a (by simp), ih fun b hb => h b (by simp [hb]), List.length_cons]; ring
theorem flatMap_piece {α γ : Type} (l : List α) (f : α → List γ) (c : ℕ) (h : ∀ a ∈ l, (f a).length = c) (k : ℕ) (a : α)
    (hk : l[k]? = some a) : ((l.flatMap f).drop (c * k)).take c = f a := by
  induction l generalizing k with
  | nil => simp at hk
  | cons b l ih =>
    have hb := h b (by simp)
    cases k with
    | zero => simp at hk; subst hk; rw [List.flatMap_cons, ← hb]; simp
    | succ k =>
      rw [List.flatMap_cons, show c * (k + 1) = (f b).length + c * k by rw [hb]; ring, List.drop_length_add_append]
      exact ih (fun x hx => h x (by simp [hx])) k (by simpa using hk)
theorem flatMap_pieces {α γ : Type} (l : List α) (y : List γ) (c : ℕ) (p : α → ℕ) (h : y.length = c * l.length)
    (hp : ∀ k a, l[k]? = some a → p a = k) : (l.flatMap fun a => (y.drop (c * p a)).take c) = y := by
  induction l using List.reverseRecOn generalizing y with
  | nil => simp at h; simp [h]
  | append_singleton l a ih =>
    have ha : p a = l.length := hp _ _ (by simp)
    simp only [List.length_append, List.length_singleton] at h
    rw [List.flatMap_append, List.flatMap_singleton, ha]
    have := ih (y.take (c * l.length)) (by simp [h, Nat.mul_succ]) fun k b hb => hp k b (by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1]; exact hb)
    rw [List.take_of_length_le (l := y.drop _) (by simp [h, Nat.mul_succ])]
    conv_rhs => rw [← List.take_append_drop (c * l.length) y, ← this]
    congr 1
    refine List.flatMap_congr fun b hb => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have e : p l[k] = k := hp k _ (by rw [List.getElem?_append_left hk]; simp)
    rw [e, List.drop_take, List.take_take]
    congr 1
    have : c * (k + 1) ≤ c * l.length := Nat.mul_le_mul_left _ hk
    rw [Nat.mul_succ] at this; omega
theorem entries_none (L : Fin n → Option β) (h : ∀ k, L k = none) : entries L = [] := by simp [entries, h]
section
variable {I : Finset Attempt} {S : Finset Party} {x : Attempt → ByParty (Fin m → Fin 256)}
theorem on_party (h : ∀ a, On (fun j => j ∈ S ∧ a ∈ I) (x a)) {j : Party} (hj : j ∈ S) : On (· ∈ I) fun a => x a j :=
  fun a => by simpa [hj] using h a j
theorem byParty_eq (h : ∀ a, On (fun j => j ∈ S ∧ a ∈ I) (x a)) :
    byParty x = S.sort.flatMap fun j => row (entries fun a => x a j) := by
  rw [byParty, sort_eq_filter]
  induction List.finRange 128 with
  | nil => rfl
  | cons j l ih =>
    by_cases hj : j ∈ S
    · simp [hj, ih]
    · rw [List.flatMap_cons, entries_none _ fun a => by simpa [hj] using h a j, ih]; simp [hj, row]
theorem party_length (h : ∀ a, On (fun j => j ∈ S ∧ a ∈ I) (x a)) :
    ∀ j ∈ S.sort, (row (entries fun a => x a j)).length = m * #I := fun j hj => by
  rw [row_length, entries_length (on_party h ((Finset.mem_sort _).1 hj))]
theorem byParty_length (h : ∀ a, On (fun j => j ∈ S ∧ a ∈ I) (x a)) : (byParty x).length = m * #I * #S := by
  rw [byParty_eq h, flatMap_length_const _ _ _ (party_length h), Finset.length_sort]
/-- All entries of party j. -/
theorem byParty_party (h : ∀ a, On (fun j => j ∈ S ∧ a ∈ I) (x a)) {j : Party} (hj : j ∈ S) :
    ((byParty x).drop (m * #I * place S j)).take (m * #I) = row (entries fun a => x a j) := by
  rw [byParty_eq h]; exact flatMap_piece _ _ _ (party_length h) _ _ (sort_place hj)
/-- The entry of party j at attempt a. -/
theorem byParty_piece (h : ∀ a, On (fun j => j ∈ S ∧ a ∈ I) (x a)) {a : Attempt} {j : Party} {v : Fin m → Fin 256}
    (hv : x a j = some v) : ((byParty x).drop (m * (#I * place S j + place I a))).take m = List.ofFn v := by
  have ⟨hj, ha⟩ := (h a j).1 (by simp [hv])
  have e := row_piece _ _ v ((entries_place (on_party h hj) ha).trans hv)
  rw [← byParty_party h hj, List.drop_take, List.take_take, List.drop_drop] at e
  have : m * (place I a + 1) ≤ m * #I := Nat.mul_le_mul_left _ (place_lt ha)
  rw [Nat.mul_succ] at this
  rw [← e, show m * (#I * place S j + place I a) = m * #I * place S j + m * place I a by ring]
  congr 1; omega
theorem exists_byParty (I : Finset Attempt) (S : Finset Party) (y : Bytes) (h : y.length = m * #I * #S) :
    ∃ x : Attempt → ByParty (Fin m → Fin 256), (∀ a, On (fun j => j ∈ S ∧ a ∈ I) (x a)) ∧ byParty x = y := by
  have : ∀ j : Party, ∃ L : ByAttempt (Fin m → Fin 256), j ∈ S → On (· ∈ I) L ∧
      row (entries L) = (y.drop (m * #I * place S j)).take (m * #I) := fun j => by
    by_cases hj : j ∈ S
    · have : m * #I * (place S j + 1) ≤ m * #I * #S := Nat.mul_le_mul_left _ (place_lt hj)
      rw [Nat.mul_succ] at this
      obtain ⟨l, hl, e⟩ := exists_row (m := m) ((y.drop (m * #I * place S j)).take (m * #I)) #I (by simp; omega)
      obtain ⟨L, hL, rfl⟩ := exists_entries I l hl
      exact ⟨L, fun _ => ⟨hL, e⟩⟩
    · exact ⟨fun _ => none, fun h => absurd h hj⟩
  choose L hL using this
  have on : ∀ a, On (fun j => j ∈ S ∧ a ∈ I) fun j => if j ∈ S then L j a else none := fun a j => by
    by_cases hj : j ∈ S
    · simpa [hj] using (hL j hj).1 a
    · simp [hj]
  refine ⟨_, on, ?_⟩
  rw [byParty_eq on]
  conv_rhs => rw [← flatMap_pieces S.sort y (m * #I) (place S) (by simpa using h) fun k a hk => by
    have ha : a ∈ S := (Finset.mem_sort _).1 (List.mem_of_getElem? hk)
    have := sort_place ha
    exact (List.getElem?_inj (List.getElem?_eq_some_iff.1 this).1 (Finset.sort_nodup _ _)).1 (this.trans hk.symm)]
  refine List.flatMap_congr fun j hj => ?_
  have hj := (Finset.mem_sort _).1 hj
  simp only [hj, if_true]
  exact (hL j hj).2
end
theorem card_fin_lt (k : ℕ) (h : k ≤ n) : #{a : Fin n | a.val < k} = k := by
  rw [Fin.card_filter_val_lt]; omega
theorem mem_has {t : Task} {a : Attempt} : a ∈ ({a | t.Has a} : Finset Attempt) ↔ t.Has a := by simp
theorem place_has {t : Task} {a : Attempt} (h : t.Has a) : place {a | t.Has a} a = a.val := by
  rw [place, ← card_fin_lt (n := 56) a.val a.2.le]
  congr 1; ext b
  rw [Finset.mem_filter, mem_has, Finset.mem_filter]
  exact ⟨fun h' => ⟨Finset.mem_univ _, h'.2⟩, fun h' => ⟨lt_trans h'.2 h, h'.2⟩⟩
theorem card_has (t : Task) : #{a : Attempt | t.Has a} = 7 * (t.extra + 1) := by
  have := t.extra.2
  convert card_fin_lt (n := 56) (7 * (t.extra + 1)) (by omega) using 2
  ext a; rw [mem_has, Finset.mem_filter]; simp [Task.Has]
theorem filter_has (t : Task) : (List.finRange 56).filter t.Has = Finset.sort {a | t.Has a} := by
  rw [sort_eq_filter]; exact List.filter_congr fun a _ => by simp
theorem vals_length (v : Fin n → ZMod m) : (vals v).length = n := List.length_ofFn
theorem sum_length (v : Rounded) : (pack (2 ^ 14) (vals v)).length = 2688 := by
  rw [pack_length, vals_length]; decide +kernel
theorem shaped_on {t : Task} {x : Bodies} (h : Shaped t x) (a : Attempt) :
    On (fun j => j ∈ t.signers ∧ a ∈ ({a | t.Has a} : Finset Attempt)) (x a).2 := fun j => by simpa using (h a).1 j
theorem exists_vals [NeZero m] (l : List ℕ) (hl : l.length = n) (h : ∀ y ∈ l, y < m) : ∃ v : Fin n → ZMod m, vals v = l :=
  ⟨fun i => l[i.val], List.ext_getElem (by rw [vals_length, hl]) fun i _ _ => by
    simp only [vals, List.getElem_ofFn]; exact ZMod.val_cast_of_lt (h _ (List.getElem_mem _))⟩
theorem vals_inj [NeZero m] {u v : Fin n → ZMod m} (h : vals u = vals v) : u = v :=
  funext fun i => ZMod.val_injective m (congrFun (List.ofFn_injective h) i)
theorem vals_lt [NeZero m] (v : Fin n → ZMod m) : ∀ y ∈ vals v, y < m := by
  intro y hy; obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy; exact ZMod.val_lt _
theorem place_of_sort {S : Finset (Fin n)} {k : ℕ} {a : Fin n} (hk : S.sort[k]? = some a) : place S a = k := by
  have := sort_place ((Finset.mem_sort _).1 (List.mem_of_getElem? hk))
  exact (List.getElem?_inj (List.getElem?_eq_some_iff.1 this).1 (Finset.sort_nodup _ _)).1 (this.trans hk.symm)
theorem bodiesBytes_length {t : Task} {x : Bodies} (h : Shaped t x) :
    (bodiesBytes t x).length = 7 * (t.extra + 1) * (64 * #t.signers + 2688) := by
  rw [bodiesBytes, List.length_append, byParty_length (shaped_on h), filter_has,
    flatMap_length_const _ _ 2688 fun a _ => sum_length _, Finset.length_sort, card_has]
  ring
theorem exists_bodies (t : Task) (y : Bytes) (h : y.length = 7 * (t.extra + 1) * (64 * #t.signers + 2688)) :
    ∃ x, Shaped t x ∧ bodiesBytes t x = y := by
  obtain ⟨c, hc⟩ : ∃ c, c = 64 * #{a : Attempt | t.Has a} * #t.signers := ⟨_, rfl⟩
  have hy : y.length = c + 2688 * #{a : Attempt | t.Has a} := by rw [h, hc, card_has]; ring
  obtain ⟨x, hx, ex⟩ := exists_byParty (m := 64) {a : Attempt | t.Has a} t.signers (y.take c) (by simp only [List.length_take]; omega)
  have : ∀ a : Attempt, ∃ v : Rounded, (¬ t.Has a → v = 0) ∧
      (t.Has a → pack (2 ^ 14) (vals v) = ((y.drop c).drop (2688 * place {a : Attempt | t.Has a} a)).take 2688) := fun a => by
    by_cases ha : t.Has a
    · have : place {a : Attempt | t.Has a} a < #{a : Attempt | t.Has a} := place_lt (mem_has.2 ha)
      have : 2688 * place {a : Attempt | t.Has a} a + 2688 + c ≤ y.length := by omega
      obtain ⟨l, hl, hb, e⟩ := exists_pack (b := 14) (n := 6 * 256)
        (((y.drop c).drop (2688 * place {a : Attempt | t.Has a} a)).take 2688)
        (by rw [List.length_take, List.length_drop, List.length_drop, min_eq_left (by omega)]) (by omega)
      obtain ⟨v, rfl⟩ := exists_vals l hl hb
      exact ⟨v, fun h => absurd ha h, fun _ => e⟩
    · exact ⟨0, fun _ => rfl, fun h => absurd h ha⟩
  choose v hv using this
  refine ⟨fun a => (v a, x a), fun a => ⟨fun j => by simpa using hx a j, (hv a).1⟩, ?_⟩
  rw [bodiesBytes, filter_has]
  conv_rhs => rw [← List.take_append_drop c y, ← ex, ← flatMap_pieces (Finset.sort {a : Attempt | t.Has a}) (y.drop c) 2688
    (place {a : Attempt | t.Has a}) (by simp only [List.length_drop, Finset.length_sort]; omega) fun _ _ => place_of_sort]
  congr 1
  exact List.flatMap_congr fun a ha => (hv a).2 (by simpa using ha)
theorem coinBytes_length (u : Use) (c : u.Coins) : (coinBytes u c).length = match u with
    | .coinOpener | .wOpener => 48 | .unlock => 32 | .wideNoise | .responseNoise => 320 * 1280
    | .narrowNoise => 320 * 1536 | .valueNoise => 320 | .lockNoise => 320 * 16384 := by
  have e {k : ℕ} (c : Fin k → NoiseBytes) : (noiseBytes c).length = 320 * k := by
    rw [noiseBytes, flatMap_length_const _ _ 320 fun u _ => by rw [row_length, List.length_ofFn], List.length_ofFn]
  cases u <;> simp only [coinBytes, e, List.length_ofFn]
end Refine.Graupel
