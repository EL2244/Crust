import Rep3.Protocol.Defs
/-! Every value of the check is linear, and reads only what it should. -/
namespace Faest.Rep3.Three.Chk
open List (range range')
variable {ι : Type} {S : Cell → Prop} {p : Plan} {ps : List Product}

theorem mem_square {l : List Nat} {ab : Nat × Nat} : ab ∈ square l ↔ ab.1 ∈ l ∧ ab.2 ∈ l := by cases ab; simp [square]
theorem first_le (p : Plan) (j) : p.first j ≤ 1 := by unfold Plan.first; split <;> omega
theorem mem_indices {j i} : i ∈ p.indices j ↔ p.first j ≤ i ∧ i ≤ (p.fold j).k := by
  simp only [Plan.indices, List.mem_range'_1]; omega
theorem mem_slots {j a b} : (a, b) ∈ p.slots (j + 1) ↔ p.first j ≤ a ∧ a ≤ b ∧ b ≤ (p.fold j).k ∧ a < (p.fold j).k := by
  simp only [Plan.slots, List.mem_filter, mem_square, mem_indices, decide_eq_true_eq]; omega
theorem mem_slots_zero {a b} : (a, b) ∈ p.slots 0 ↔ (a < 15 ∧ b < 15) ∧ ¬ (a < 8 ∧ b < 8) := by
  simp only [Plan.slots, List.mem_filter, mem_square, List.mem_range, decide_eq_true_eq]
theorem grid_mem {h a b} (hh : h ∈ p.grids) (ha : a < 8) (hb : b < 8) : h.relation a b ∈ p.relations :=
  List.mem_flatMap.2 ⟨h, hh, List.mem_map.2 ⟨(a, b), mem_square.2 ⟨List.mem_range.2 ha, List.mem_range.2 hb⟩, rfl⟩⟩

/-- Additive, and a function of the cells in `S`. -/
structure On (S : Cell → Prop) (f : Secret) : Prop where
  add : f.Additive
  reads : ∀ M N : Memory, (∀ c, S c → M c = N c) → f M = f N

def On2 (S : Cell → Prop) (q : Secret × Secret) : Prop := On S q.1 ∧ On S q.2
def HasOperands (S : Cell → Prop) : Prop := ∀ t, S (.x t) ∧ S (.y t)

theorem on_zero : On S fun _ => 0 := ⟨fun _ _ => (K.add_zero 0).symm, fun _ _ _ => rfl⟩
theorem on_cell {c} (h : S c) : On S (cell c) := ⟨fun _ _ => rfl, fun _ _ e => e c h⟩
theorem On.scale {f} (h : On S f) (c : K) : On S fun M => c * f M :=
  ⟨fun M N => (congrArg (c * ·) (h.add M N)).trans (GF.mul_add ..), fun M N e => congrArg (c * ·) (h.reads M N e)⟩
theorem on_combine {l : List (K × Secret)} (h : ∀ t ∈ l, On S t.2) : On S (combine l) :=
  ⟨fun M N => (total_congr fun t m => ((h t m).scale t.1).add M N).trans (total_add ..),
   fun M N e => total_congr fun t m => ((h t m).scale t.1).reads M N e⟩
theorem on_combinePairs {l : List (K × Secret × Secret)} (h : ∀ t ∈ l, On2 S t.2) : On2 S (combinePairs l) :=
  ⟨on_combine (List.forall_mem_map.2 fun t m => (h t m).1), on_combine (List.forall_mem_map.2 fun t m => (h t m).2)⟩
theorem on_pairAt {uv : Pairs} (h : ∀ q ∈ uv, On2 S q) (n) : On2 S (pairAt uv n) := by
  rw [pairAt, List.getD_eq_getElem?_getD]
  cases e : uv[n]? with
  | none => exact ⟨on_zero, on_zero⟩
  | some q => exact h q (List.mem_of_getElem? e)
theorem on_weighted {uv : Pairs} (h : ∀ q ∈ uv, On2 S q) (c) : ∀ q ∈ weighted c uv, On2 S q :=
  List.forall_mem_map.2 fun q m => ⟨(h q m).1.scale c, (h q m).2⟩

theorem on_operands {uv : Pairs} (hS : HasOperands S) (h : uv.OfOperands) : ∀ q ∈ uv, On2 S q := by
  have one {f : Secret} (h : f.OfOperands) : On S f := ⟨h.1, fun M N e => h.2 M N fun t => ⟨e _ (hS t).1, e _ (hS t).2⟩⟩
  exact fun q m => ⟨one (h q m).1, one (h q m).2⟩

theorem ofOperands {f} (h : ∀ S, HasOperands S → On S f) : f.OfOperands :=
  ⟨(h (fun _ => True) fun _ => ⟨trivial, trivial⟩).add, fun M N e => (h (fun c => M c = N c) e).reads M N fun _ => id⟩

theorem on_gridPairs (hp : p.Valid ps) (hS : HasOperands S) (w x y) : ∀ q ∈ p.gridPairs w x y, On2 S q :=
  List.forall_mem_flatMap.2 fun _ hh => on_weighted (List.forall_mem_map.2 fun j _ => on_combinePairs <| List.forall_mem_map.2 fun _ m =>
    on_pairAt (on_operands hS (hp.relations _ (grid_mem hh (List.mem_range.1 (mem_square.1 m).1)
      (List.mem_range.1 (mem_square.1 m).2))).linear) j) _

theorem on_plain (hp : p.Valid ps) (hS : HasOperands S) (w r) : ∀ q ∈ p.plain w r, On2 S q :=
  List.forall_mem_append.2 ⟨on_gridPairs hp hS _ _ _, List.forall_mem_flatMap.2 fun _ _ =>
    on_weighted (List.forall_mem_singleton.2 ⟨on_cell (hS _).1, on_cell (hS _).2⟩) _⟩

theorem on_part {uv : Pairs} (h : ∀ q ∈ uv, On2 S q) (T j) {i} (hi : i = 0 → ∀ l, S (.part l)) (l) : On2 S (p.part T j uv i l) := by
  cases i with
  | zero => exact ⟨(on_cell (hi rfl l)).scale _, on_cell (hi rfl _)⟩
  | succ i => exact on_pairAt h _

theorem last_of_first {j} (h : p.first j ≤ 0) : j + 1 = p.folds.length := by unfold Plan.first at h; split at h <;> omega

theorem on_uv (hp : p.Valid ps) (hS : HasOperands S) (T) {j} (hj : p.folds.length ≤ j → ∀ l, S (.part l)) :
    ∀ q ∈ (p.claim T j).uv, On2 S q := by
  induction j with
  | zero => exact on_operands hS (hp.linear _ _)
  | succ j ih =>
    exact List.forall_mem_map.2 fun l _ => on_combinePairs <| List.forall_mem_map.2 fun i m =>
      on_part (ih fun h => hj (by omega)) T j (fun e => hj (Nat.le_of_eq (last_of_first (e ▸ (mem_indices.1 m).1)).symm)) l

theorem on_lhs (hz : ∀ t, S (.z t)) (ρ : Relation) : On S ρ.lhs := on_combine (List.forall_mem_map.2 fun _ _ => on_cell (hz _))

theorem on_c (hz : ∀ t, S (.z t)) (T) {j} (hr : ∀ s slot, s ≤ j → S (.reshared s slot)) : On S (p.claim T j).c := by
  induction j with
  | zero =>
    refine on_combine (List.forall_mem_cons.2 ⟨on_combine (List.forall_mem_map.2 fun ⟨a, b⟩ _ => ?_),
      List.forall_mem_map.2 fun _ _ => on_cell (hz _)⟩)
    dsimp only; split
    · exact on_combine (List.forall_mem_map.2 fun _ _ => on_lhs hz _)
    · exact on_cell (hr _ _ (Nat.le_refl _))
  | succ j ih =>
    have c (slot) := on_cell (hr _ slot (Nat.le_refl _))
    exact on_combine (List.forall_mem_cons.2 ⟨on_combine (List.forall_mem_cons.2 ⟨ih fun _ _ h => hr _ _ (by omega),
      List.forall_mem_map.2 fun _ _ => c _⟩), List.forall_mem_map.2 fun _ _ => c _⟩)

theorem on_sum (hp : p.Valid ps) (hS : HasOperands S) (T) {s slot} (h : slot ∉ p.slots s ∨ p.folds.length ≤ s → ∀ l, S (.part l)) :
    ∀ q ∈ p.sum T s slot, On2 S q := by
  obtain ⟨a, b⟩ := slot
  cases s with
  | zero => exact on_gridPairs hp hS _ _ _
  | succ j =>
    have uv := on_uv hp hS T (j := j) fun e => h (.inr (by omega))
    have k {i} (hi : i = a ∨ i = b) := on_part (p := p) uv T j (i := i) fun e => h <| Classical.or_iff_not_imp_left.2 fun m => by
      have := mem_slots.1 (Classical.not_not.1 m)
      exact Nat.le_of_eq (last_of_first (by omega)).symm
    have A := k (.inl rfl)
    have B := k (.inr rfl)
    simp only [Plan.sum]; split
    · exact List.forall_mem_map.2 fun l _ => A l
    · exact List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun l _ => ⟨(A l).1, (B l).2⟩, List.forall_mem_map.2 fun l _ => ⟨(B l).1, (A l).2⟩⟩

theorem part_congr {T T' : Tosses} (h : T 0 = T' 0) : p.part T = p.part T' := by
  funext j uv i l; cases i <;> simp only [Plan.part, h]

theorem claim_congr {T T' : Tosses} {j} (h : ∀ t, t ≤ j + 1 → T t = T' t) : p.claim T j = p.claim T' j := by
  induction j with
  | zero => simp only [Plan.claim, h 0 (by omega), h 1 (by omega)]
  | succ j ih => simp only [Plan.claim, Plan.alpha, ih fun t l => h t (by omega), part_congr (h 0 (by omega)), h (j + 2) (by omega)]

theorem sum_congr {T T' : Tosses} {s} (h : ∀ t, t ≤ s → T t = T' t) : p.sum T s = p.sum T' s := by
  funext ⟨a, b⟩
  cases s with
  | zero => simp only [Plan.sum, h 0 (by omega)]
  | succ j => simp only [Plan.sum, claim_congr h, part_congr (h 0 (by omega))]

theorem length_succ (T j) : (p.claim T (j + 1)).uv.length = (p.fold j).length := by simp [Plan.claim]

theorem length_last (hp : p.Valid ps) (T) : (p.claim T p.folds.length).uv.length = p.length := by
  have := length_succ (p := p) T (p.folds.length - 1)
  rwa [Nat.sub_add_cancel hp.folds.1] at this

theorem last_entry (hp : p.Valid ps) (T) {l} (hl : l < p.length) : ∃ q : Secret × Secret, (∀ S, HasOperands S → On2 S q) ∧
    (p.claim T p.folds.length).uv[l]? =
      some (fun M => p.scale (T 0) l * M (.part l) + q.1 M, fun M => 1 * M (.part (p.length + l)) + q.2 M) := by
  obtain ⟨j, e⟩ : ∃ j, p.folds.length = j + 1 := ⟨_, (Nat.sub_add_cancel hp.folds.1).symm⟩
  have f : p.first j = 0 := ite_eq_left e.symm
  have a : p.alpha T j 0 = 1 := ite_eq_left f.symm
  rw [Plan.length, e, Nat.add_sub_cancel] at hl
  refine ⟨combinePairs ((range' 1 (p.fold j).k).map fun i => (p.alpha T j i, p.part T j (p.claim T j).uv i l)), fun S hS => ?_, ?_⟩
  · exact on_combinePairs <| List.forall_mem_map.2 fun i m =>
      on_part (on_uv hp hS T (by omega)) T j (by have := List.mem_range'_1.1 m; omega) l
  · simp only [e, Plan.claim, List.getElem?_map, List.getElem?_range hl, Option.map_some, Plan.indices, f, Nat.sub_zero, List.range'_succ,
      List.map_cons, a]
    refine congrArg some (Prod.ext (funext fun M => ?_) (funext fun M => ?_)) <;>
      simp only [combinePairs, combine, List.map_cons, total_cons, Plan.part.eq_1, cell, K.one_mul]

theorem hides (hp : p.Valid ps) (T l) (hl : l < 2 * p.length) : ∃ f : Secret, f.OfOperands ∧
    (p.revealed T)[l]? = some fun M => (if l < p.length then p.scale (T 0) l else 1) * M (.part l) + f M := by
  simp only [Plan.revealed, List.getElem?_append, List.length_append, List.length_map, length_last hp,
    show l < p.length + p.length by omega, ite_true, List.getElem?_map]
  by_cases h : l < p.length
  · obtain ⟨q, o, e⟩ := last_entry hp T h
    exact ⟨q.1, ofOperands fun S s => (o S s).1, by simp only [h, ite_true, e, Option.map_some]⟩
  · obtain ⟨q, o, e⟩ := last_entry hp T (l := l - p.length) (by omega)
    exact ⟨q.2, ofOperands fun S s => (o S s).2, by simp only [h, ite_false, e, Option.map_some, show p.length + (l - p.length) = l by omega]⟩

end Faest.Rep3.Three.Chk
