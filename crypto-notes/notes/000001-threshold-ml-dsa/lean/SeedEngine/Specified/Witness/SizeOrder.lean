import SeedEngine.Specified.Witness.SizeStreams

/-! # The engine as specified at its sizes: the order of reading

The coins that the program uses are the first values of their streams, and the values of seeds that it uses stand before all others. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Size
open Finset Function Classical Common Setting SeedEngine.Witness
open SeedEngine.Witness.Short (pair)
open List (finRange)

section Courses
variable {A V Tail : Type} {rule : A → Rule} {C : Coded (fun a => (rule a).m) V} {n : ℕ} {home : C.ι → Fin n} {u : List C.ι}
  {len : Fin n → ℕ} {cut : Tail ≃ ((k : Fin n) → Fin (len k) → Fin 256)}

theorem prefix_entries (h : u.Nodup) (k) : u.filter (home · = k) <+: entries rule C home u k := (prefix_ahead h).filter _

theorem prefix_rules (h : u.Nodup) (k) {l : List Rule} (e : (u.filter (home · = k)).map (fun i => rule (C.kind i)) = l) :
    l <+: (course rule C home u cut).rules k := e ▸ (prefix_entries h k).map _

/-- Entry number `x` of a part in the list `u` takes value number `x` of this part. -/
theorem read_at (h : u.Nodup) {a : V × Tail} (long : ¬ (course rule C home u cut).Short a.2) {k x i}
    (hi : (u.filter (home · = k))[x]? = some i) :
    C.e.symm ((course rule C home u cut).read (decode rule C home u) a) i =
      ((((course rule C home u cut).values a.2 k).getD []).getD x 0 : ℕ) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
  have e := (prefix_entries (rule := rule) h k).getElem lt
  have hk : home (u.filter (home · = k))[x] = k := by simpa using (List.mem_filter.1 (List.getElem_mem lt)).2
  rw [Course.read, if_neg long, decode, Equiv.symm_apply_apply, hk,
    show (entries rule C home u k).idxOf (u.filter (home · = k))[x] = x from e ▸ (nodup_entries rule C home u k).idxOf_getElem _ _]
end Courses

variable (Z : SeedEngine.Witness.Sizes)

theorem nodup_sums : (sums Z).Nodup := by
  have k (m) : (sumsOf Z m).Nodup := (List.nodup_finRange _).map fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  refine List.nodup_append.2 ⟨k _, k _, fun a x b y e => ?_⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 x
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 y
  cases (Sigma.mk.inj e).1

theorem nodup_link (b) : (linkOrder Z b).Nodup := by
  cases b <;> exact (nodup_sums Z).map fun _ _ h => by cases h; rfl

theorem length_sumsOf' (m : Bool) : (sumsOf Z m).length = (pair.modulus m).sums := by rw [sumsOf, List.length_map, List.length_finRange]
theorem sums_large (s : Fin 9) : (sums Z)[s.val]? = some ⟨true, s⟩ := by fin_cases s <;> rfl
theorem sums_small (s : Fin 20) : (sums Z)[9 + s.val]? = some ⟨false, s⟩ := by fin_cases s <;> rfl

/-- **The exponents.** The second coin starts with 29 exponents. Sum `t` modulo `q` takes number `t`, and sum `t` modulo 1021 takes number `9 + t`. -/
theorem exponents_order : List.replicate 29 Rule.exponent <+: (courses Z (true, true)).rules (0 : Fin 1) ∧
    ∀ a v, (courses Z (true, true)).values a.2 (0 : Fin 1) = some v →
      (∀ s : Fin 9, (expand Z true a).2 ⟨true, s⟩ = (v.getD s 0 : ℕ)) ∧ ∀ s : Fin 20, (expand Z true a).2 ⟨false, s⟩ = (v.getD (9 + s) 0 : ℕ) := by
  have f : (linkOrder Z true).filter (fun i => (0 : (linkCode Z).ι → Fin 1) i = 0) = linkOrder Z true := by simp
  refine ⟨?_, fun a v h => ?_⟩
  · refine prefix_rules (cut := onePart Z) (nodup_link Z true) 0 ?_
    have e : (sums Z).length = 29 := by rw [sums, List.length_append, length_sumsOf', length_sumsOf']; rfl
    rw [f, linkOrder, List.map_map, ← e]
    exact List.map_const'
  · have long : ¬ (courses Z (true, true)).Short a.2 := fun ⟨k, e⟩ => by rw [Subsingleton.elim (α := Fin 1) k 0, h] at e; cases e
    have k (x t) (e : (sums Z)[x]? = some t) : (expand Z true a).2 t = (v.getD x 0 : ℕ) :=
      (read_at (k := 0) (i := .inr ⟨t, ()⟩) (nodup_link Z true) long (by rw [f, linkOrder, List.getElem?_map, e]; rfl)).trans
        (by rw [show (course rule _ _ _ _).values a.2 (0 : Fin 1) = some v from h]; rfl)
    exact ⟨fun s => k _ _ (sums_large Z s), fun s => k _ _ (sums_small Z s)⟩

/-- **The weights of ties.** BelowQ reads nine under the first key, and BelowP reads twenty under the second. -/
theorem weights_order : List.replicate 9 Rule.belowQ <+: (courses Z (true, false)).rules (0 : Fin 2) ∧
    List.replicate 20 Rule.belowP <+: (courses Z (true, false)).rules (1 : Fin 2) ∧
    ∀ a v w, (courses Z (true, false)).values a.2 (0 : Fin 2) = some v → (courses Z (true, false)).values a.2 (1 : Fin 2) = some w →
      (∀ s : Fin 9, (expand Z false a).1 ⟨true, s⟩ () = (v.getD s 0 : ZMod q)) ∧
      ∀ s : Fin 20, (expand Z false a).1 ⟨false, s⟩ () = (w.getD s 0 : ZMod 1021) := by
  have f₀ : (linkOrder Z false).filter (linkHome Z · = 0) = (sumsOf Z true).map fun t => .inl ⟨t, (), ()⟩ := by
    rw [linkOrder, sums, List.map_append, List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil] <;>
      simp [sumsOf, linkHome]
  have f₁ : (linkOrder Z false).filter (linkHome Z · = 1) = (sumsOf Z false).map fun t => .inl ⟨t, (), ()⟩ := by
    rw [linkOrder, sums, List.map_append, List.filter_append, List.filter_eq_nil_iff.2, List.filter_eq_self.2, List.nil_append] <;>
      simp [sumsOf, linkHome]
  have g (m) : ((sumsOf Z m).map fun t => (.inl ⟨t, (), ()⟩ : (linkCode Z).ι)).map (fun i => rule ((linkCode Z).kind i)) =
      List.replicate (pair.modulus m).sums (rule (resItem m)) := by
    rw [sumsOf, List.map_map, List.map_map]
    exact List.map_const'.trans (congrArg (List.replicate · (rule (resItem m))) List.length_finRange)
  refine ⟨prefix_rules (cut := twoParts Z) (nodup_link Z false) 0 (by rw [f₀]; exact g true),
    prefix_rules (cut := twoParts Z) (nodup_link Z false) 1 (by rw [f₁]; exact g false), fun a v w hv hw => ?_⟩
  have long : ¬ (courses Z (true, false)).Short a.2 := fun ⟨k, e⟩ => by
    revert e; refine Fin.forall_fin_two (p := fun k => (courses Z (true, false)).values a.2 k = none → False) |>.2 ⟨?_, ?_⟩ k
    · rw [hv]; nofun
    · rw [hw]; nofun
  refine ⟨fun s => ?_, fun s => ?_⟩
  · exact (read_at (k := 0) (x := s) (i := .inl ⟨⟨true, s⟩, (), ()⟩) (nodup_link Z false) long (by rw [f₀]; fin_cases s <;> rfl)).trans
      (by rw [show (course rule _ _ _ _).values a.2 (0 : Fin 2) = some v from hv]; rfl)
  · exact (read_at (k := 1) (x := s) (i := .inl ⟨⟨false, s⟩, (), ()⟩) (nodup_link Z false) long (by rw [f₁]; fin_cases s <;> rfl)).trans
      (by rw [show (course rule _ _ _ _).values a.2 (1 : Fin 2) = some w from hw]; rfl)

theorem nodup_rows : (rows Z).Nodup := by
  refine List.nodup_append.2 ⟨by simp, List.nodup_flatMap.2 ⟨fun j _ => List.nodup_append.2
    ⟨((List.nodup_finRange _).filter _).map fun _ _ h => by cases h; rfl, by simp, by simp⟩,
    (List.nodup_finRange _).imp fun h => ?_⟩, by simp⟩
  simp [Function.onFun, List.disjoint_left, h]
  exact fun _ _ _ _ _ a _ _ _ _ b => absurd (a.trans b.symm) h

/-- **The coins of the check.** In round 5 row number `x` takes element number `x` of the stream as its weight, and in a later round the first element is
the coin of the level. -/
theorem coins_order (r : ℕ) (a v) (h : (courses Z (false, decide (5 < r))).values a.2 (0 : Fin 1) = some v) :
    (r ≤ 5 → ∀ x b, (rows Z)[x]? = some b → (coins Z r a .two).1.1 b = coords 2 256 (digits (v.getD x 0 : ℕ))) ∧
    (5 < r → (coins Z r a .two).2 = coords 2 256 (digits (v.getD 0 0 : ℕ))) := by
  have long : ¬ (courses Z (false, decide (5 < r))).Short a.2 := fun ⟨k, e⟩ => by rw [Subsingleton.elim (α := Fin 1) k 0, h] at e; cases e
  have f (b) : (coinOrder Z b).filter (fun i => (0 : (coinCode Z).ι → Fin 1) i = 0) = coinOrder Z b := by simp
  have nd (b) : (coinOrder Z b).Nodup := by
    cases b
    exacts [(nodup_rows Z).map fun _ _ h => by cases h; rfl, List.nodup_singleton _]
  have k (x i) (e : (coinOrder Z (decide (5 < r)))[x]? = some i) : (coinCode Z).e.symm (coins Z r a) i = (v.getD x 0 : ℕ) :=
    (read_at (k := 0) (nd _) long (by rw [f, e])).trans (by rw [show (course rule _ _ _ _).values a.2 (0 : Fin 1) = some v from h]; rfl)
  refine ⟨fun c x b e => ?_, fun c => ?_⟩
  · exact (digits.trans (coords 2 256)).symm_apply_eq.1 (k x ⟨.two, .inl (.inl ⟨b, ()⟩)⟩ (by
      rw [decide_eq_false (not_lt.2 c), coinOrder, List.getElem?_map, e]; rfl))
  · exact (digits.trans (coords 2 256)).symm_apply_eq.1 (k 0 ⟨.two, .inr ()⟩ (by rw [decide_eq_true c]; rfl))

variable (pick : Fin Z.N → Bool)

/-- A written list of the entries of a seed that serve the program, its link and its check. No claim ties it to their reads. -/
def Used : (seedCode Z).ι → Prop
  | .inr (.inl (.inl x)) | .inr (.inl (.inr (.inr (.inl x)))) | .inr (.inl (.inr (.inr (.inr (.inl x))))) => x.2.1.1 = pick x.1
  | .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl x))))))) | .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr x))))))) => x.1 = .two
  | .inr (.inr x) => x.2.1 = .two ∧ x.2.2.1 ≠ none ∨ (∃ j, x.2.1 = .odd (pick j)) ∧ x.2.2.1 = none
  | _ => True

theorem mem_sumsOf {m} (t : (G Z).Sums) (h : t.1 = m) : t ∈ sumsOf Z m := by
  subst h
  exact List.mem_map.2 ⟨t.2, List.mem_finRange _, rfl⟩

section Held
variable {ι α : Type} {kind : ι → Lane} {i : ι} {l l' : List (Cell ι)}
theorem Held.left (h : Held kind l i) : Held kind (l ++ l') i := h.mono _ (List.subset_append_left ..)
theorem Held.right (h : Held kind l' i) : Held kind (l ++ l') i := h.mono _ (List.subset_append_right ..)
theorem Held.region (h : Held kind l i) : Held kind (region l) i := h.left
theorem Held.flat {x : List α} {f : α → List (Cell ι)} (a : α) (p : a ∈ x) (h : Held kind (f a) i) : Held kind (x.flatMap f) i :=
  h.mono _ fun _ k => List.mem_flatMap.2 ⟨a, p, k⟩
end Held

/-- **Each entry on this list stands in the regions of the specification,** at the front of its stream. -/
theorem used_first (i) (h : Used Z pick i) :
    cellOf (seedCode Z).kind (front Z pick (home Z i)) i < (front Z pick (home Z i)).length := by
  have fr := @List.mem_finRange
  refine Held.first _ ?_
  rcases i with ⟨j, i⟩ | (⟨j, t, ⟨⟩⟩ | ⟨b, i⟩ | ⟨j, t, i⟩ | ⟨j, t, i⟩ | ⟨j, i, x⟩ | ⟨c, i, m, x⟩ | ⟨c, s, x⟩) | ⟨v, c, i, x⟩
  · exact .left (.left (.flat j (fr j) (.region (held_wire _ rfl (List.mem_map.2 ⟨i, fr i, rfl⟩)))))
  · exact .left (.right (.flat j (fr j) (.region (held_wire _ (congrArg resLane h) (List.mem_map.2 ⟨t, mem_sumsOf Z t h, rfl⟩)))))
  · exact .right (.region (held_wire _ rfl (List.mem_flatMap.2 ⟨b, by cases b <;> simp, List.mem_map.2 ⟨i, fr i, rfl⟩⟩)))
  · exact .left (.flat j (fr j) (.region (.left (.left (held_wire _ rfl
      (List.mem_flatMap.2 ⟨t, mem_sumsOf Z t h, List.mem_map.2 ⟨i, fr i, rfl⟩⟩))))))
  · exact .left (.flat j (fr j) (.region (.left (.right (held_wire _ rfl
      (List.mem_flatMap.2 ⟨t, mem_sumsOf Z t h, List.mem_map.2 ⟨i, fr i, rfl⟩⟩))))))
  · refine .left (.flat j (fr j) (.region (.right (held_wire _ (by cases x <;> rfl)
      (List.mem_flatMap.2 ⟨i, fr i, List.mem_map.2 ⟨x, ?_, rfl⟩⟩)))))
    cases x
    exacts [List.mem_append_left _ (List.mem_map_of_mem (fr _)), List.mem_append_right _ (List.mem_map_of_mem (fr _))]
  · cases h
    exact .right (.region (held_wire _ rfl (List.mem_append_left _
      (List.mem_flatMap.2 ⟨i, fr i, List.mem_flatMap.2 ⟨m, fr m, List.mem_map.2 ⟨x, fr x, rfl⟩⟩⟩))))
  · cases h
    obtain rfl : s = 0 := Subsingleton.elim ..
    exact .right (.region (held_wire _ rfl (List.mem_append_right _ (List.mem_map.2 ⟨x, fr x, rfl⟩))))
  · rcases h with ⟨⟨⟩, h⟩ | ⟨⟨j, ⟨⟩⟩, ⟨⟩⟩
    · refine .left (.region (held_wire _ rfl (List.mem_flatMap.2 ⟨v, fr v, List.mem_flatMap.2 ⟨i, ?_, List.mem_map.2 ⟨x, fr x, rfl⟩⟩⟩)))
      rcases i with _ | _ | s
      exacts [absurd rfl h, by simp, by simp [Subsingleton.elim s 0]]
    · refine .right (.flat (pick j) (by cases pick j <;> simp) ?_)
      rw [if_pos ⟨j, rfl⟩]
      exact .region (held_wire _ rfl (List.mem_flatMap.2 ⟨v, fr v, List.mem_map.2 ⟨x, fr x, rfl⟩⟩))

end SeedEngine.Specified.Witness.Size
