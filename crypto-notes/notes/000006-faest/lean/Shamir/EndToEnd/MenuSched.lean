import Shamir.Spec.Menus
import Rep3.EndToEnd.Paced
/-! byField is sound. -/
namespace Faest.Shamir.E2E.Menus
open Rep3

def fields (ps : List Product) : List Instr := [.big, .F16, .F4, .F2].map (fun F => .layer (ps.filter (·.field = F))) ++ [.check]
def piece (i : Instr) : List Instr := (slices i.products).flatMap fields
def split (l : List Instr) : List Instr := l.flatMap piece

theorem byField_plain {N : Netlist} (h : ∀ g ∈ N, g.2.masked = false) : byField N = split (byRound N) :=
  ite_eq_right (by simpa using fun a b m => h (a, b) m)

theorem products_append (a b : List Instr) : products (a ++ b) = products a ++ products b := List.flatMap_append

theorem slices_flatten (ps : List Product) : (slices ps).flatten = ps := (Rep3.E2E.Paced.flatten_take ..).trans (List.take_of_length_le (by omega))

theorem slices_le {ps l : List Product} (h : l ∈ slices ps) : l.length ≤ 2 ^ 28 := by
  obtain ⟨c, -, e⟩ := List.mem_map.1 h
  rw [← e]; exact List.length_take_le ..

theorem slices_length (ps : List Product) : (slices ps).length ≤ ps.length / 2 ^ 28 + 1 := by
  rw [slices, tab, List.length_map, List.length_range]; omega

attribute [local irreducible] slices

theorem products_fields (ps) : (products (fields ps)).Perm ps := by
  simp only [fields, products, List.map, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, Instr.products, List.append_nil]
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    refine .trans ?_ (ih.cons p)
    cases e : p.field <;> simp only [List.filter_cons, e, decide_true, reduceCtorEq, decide_false, ite_true, Bool.false_eq_true, ite_false]
    · simp only [← List.append_assoc]; exact List.perm_middle
    · exact (List.Perm.append_left _ List.perm_middle).trans List.perm_middle
    · exact List.perm_middle
    · exact .refl _

theorem products_flatMap {α} (f : α → List Instr) (l : List α) : products (l.flatMap f) = l.flatMap fun a => products (f a) := List.flatMap_assoc

theorem products_piece (i : Instr) : (products (piece i)).Perm i.products := by
  rw [piece, products_flatMap]
  conv => rhs; rw [← slices_flatten i.products]
  induction slices i.products with
  | nil => exact .nil
  | cons a l ih => exact (products_fields a).append ih

theorem products_split (l : List Instr) : (products (split l)).Perm (products l) := by
  induction l with
  | nil => exact .nil
  | cons i l ih => rw [split, List.flatMap_cons, products_append]; exact (products_piece i).append ih

theorem mem_piece {i j : Instr} (h : j ∈ piece i) : j = .check ∨ ∃ ps, j = .layer ps ∧ ∀ p ∈ ps, p ∈ i.products := by
  obtain ⟨ps, a, b⟩ := List.mem_flatMap.1 h
  rcases List.mem_append.1 b with b | b
  · obtain ⟨F, -, rfl⟩ := List.mem_map.1 b
    exact .inr ⟨_, rfl, fun p m => slices_flatten i.products ▸ List.mem_flatten.2 ⟨ps, a, (List.mem_filter.1 m).1⟩⟩
  · exact .inl (List.mem_singleton.1 b)

theorem defined_split {l : List Instr} (h : ∀ i ∈ l, ∃ ps, i = .layer ps) {w} : Defined (fun _ => 0) (split l) w ↔ Defined (fun _ => 0) l w := by
  have no {j} (a : j ≠ .check) (b : ∀ ps, j ≠ .layer ps) : j ∈ split l ↔ j ∈ l := ⟨fun m => by
      obtain ⟨i, -, m⟩ := List.mem_flatMap.1 m
      rcases mem_piece m with e | ⟨_, e, -⟩
      · exact absurd e a
      · exact absurd e (b _),
    fun m => (h j m).elim fun _ e => absurd e (b _)⟩
  cases w <;> simp only [Defined, (products_split l).mem_iff]
  · exact no nofun nofun
  · exact exists_congr fun _ => no nofun nofun

theorem defined_left {a b : List Instr} {w} (h : Defined (fun _ => 0) a w) : Defined (fun _ => 0) (a ++ b) w := by
  cases w <;> simp only [Defined, products_append, List.mem_append] at h ⊢
  · exact h
  · exact .inl h
  · exact h.imp fun _ => .inl
  · exact h.imp fun _ x => ⟨.inl x.1, x.2⟩

theorem perm_map {α β} {f : α → β} {a b : List β} (h : a.Perm b) : ∀ M : List α, b = M.map f → ∃ M' : List α, M'.Perm M ∧ a = M'.map f := by
  induction h with
  | nil => exact fun M e => ⟨M, .refl _, e⟩
  | cons x _ ih =>
    intro M e
    obtain ⟨m, M, rfl, rfl, e1⟩ := List.map_eq_cons_iff.1 e.symm
    obtain ⟨M', p, rfl⟩ := ih M e1.symm
    exact ⟨m :: M', p.cons _, rfl⟩
  | swap x y l =>
    intro M e
    obtain ⟨m, M, rfl, rfl, e1⟩ := List.map_eq_cons_iff.1 e.symm
    obtain ⟨m', M, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e1
    exact ⟨m' :: m :: M, .swap .., rfl⟩
  | trans _ _ ih ih' =>
    intro M e
    obtain ⟨M', p, e⟩ := ih' M e
    obtain ⟨M'', q, e⟩ := ih M' e
    exact ⟨M'', q.trans p, e⟩

theorem arranges_split {N : Netlist} {body} (plain : ∀ g ∈ N, g.2.masked = false) (layers : ∀ i ∈ body, ∃ ps, i = .layer ps)
    (h : Arranges N body) : Arranges N (split body) := by
  obtain ⟨M, p, e, -⟩ := h.same
  obtain ⟨M', p', e'⟩ := perm_map (products_split body) M e
  have none : M'.filter (·.2.masked) = [] := List.filter_eq_nil_iff.2 fun g m => by simp [plain g ((p'.trans p).mem_iff.1 m)]
  refine ⟨⟨M', p'.trans p, e', none ▸ .nil⟩, fun before i after e => ?_⟩
  obtain ⟨b, j, a, x, y, e1, e2, rfl⟩ := Rep3.E2E.Paced.split e
  have s := h.steps b j a e1
  obtain ⟨ps, rfl⟩ := layers j (by simp [e1])
  have lb : ∀ i ∈ b, ∃ ps, i = .layer ps := fun i m => layers i (by simp [e1, m])
  rcases mem_piece (e2 ▸ List.mem_append_right _ (.head _) : i ∈ piece (.layer ps)) with rfl | ⟨qs, rfl, sub⟩
  · trivial
  intro q hq
  refine ⟨fun k => ?_, fun l hl u v hw hn => (s q (sub q hq)).2 l hl u v
    (fun w k => hw w fun d => defined_left ((defined_split lb).2 (k ((defined_split layers).1 d)))) fun n k => hn n fun d => ?_⟩
  · obtain ⟨_, e⟩ := lb _ ((s q (sub q hq)).1 k); cases e
  · obtain ⟨r, hr, z⟩ := d
    obtain ⟨r, hr, z⟩ := k ⟨r, (products_split body).mem_iff.1 hr, z⟩
    exact ⟨r, by rw [products_append]; exact List.mem_append_left _ ((products_split b).mem_iff.2 hr), z⟩

theorem byRound_plain {N : Netlist} (h : ∀ g ∈ N, g.2.masked = false) : ∃ f : Nat → List Product, byRound N = (List.range N.rounds).map (.layer <| f ·) :=
  ⟨_, by rw [byRound, List.filter_eq_nil_iff.2 fun g m => by simp [h g m]]; rfl⟩

theorem sound : byField.Sound := fun N h => by
  by_cases m : ∀ g ∈ N, g.2.masked = false
  · rw [byField_plain m]
    obtain ⟨f, e⟩ := byRound_plain m
    exact arranges_split m (e ▸ List.forall_mem_map.2 fun _ _ => ⟨_, rfl⟩) h
  · rwa [byField, ite_eq_left (by simpa using m)]

end Faest.Shamir.E2E.Menus
