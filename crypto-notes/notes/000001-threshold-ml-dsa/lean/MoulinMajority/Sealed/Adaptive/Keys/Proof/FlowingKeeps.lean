import MoulinMajority.Sealed.Adaptive.Keys.Proof.FlowingShape
import MoulinMajority.Sealed.Keys.Proof.FlowingLate
/-! # Each change of the state keeps the facts, and moves the book by the rules -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions (pairOf)
open MoulinMajority.Adaptive.Sealed.Many (runOut runOut_ask low lowLaw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinMajority.Sealed.Keys.Flow (lookup_more lookup_cases)
variable {c c' : Part G} {S : Shown G} {rid : Dig} {p : Pr G} {h : Option (Handle G)}

theorem pair_swap (a b : Party G) : pairOf a b = pairOf b a := by rw [pairOf, pairOf, min_comm, max_comm]
theorem pair_le (a b : Party G) : (pairOf a b).1 ≤ (pairOf a b).2 := min_le_max
theorem pair_cases {a b i j : Party G} (e : pairOf a b = pairOf i j) : (a, b) = (i, j) ∨ (a, b) = (j, i) := by
  simp only [pairOf, Prod.mk.injEq] at *
  rcases le_total a b with u | u <;> rcases le_total i j with v | v <;> simp_all
theorem opened_pair {F : List (Party G)} {i j : Party G} : Opened F (pairOf i j) ↔ i ∈ F ∨ j ∈ F := by
  rcases le_total i j with v | v <;> simp [Opened, pairOf, v, or_comm]
theorem pair_out (i j : Party G) (out : Bool) : pairOf (if out then (i, j) else (j, i)).1 (if out then (i, j) else (j, i)).2 = pairOf i j := by
  cases out; exacts [pair_swap .., rfl]
theorem moves_of (used : c.used ⊆ c'.used) (new : ∀ k ∈ c'.used, k ∈ c.used ∨ ¬ c.closed k) (closed : ∀ k, c.closed k → c'.closed k)
    (first : ∀ x, c'.names.lookup x = c.names.lookup x ∨ c.names.lookup x = none ∧ ¬ Opened c.fallen x.2 ∧ ∀ h, .inl (h, x) ∉ c.used)
    (sure : ∀ x, c'.truth.lookup x = c.truth.lookup x ∨ c.truth.lookup x = none ∧ ∀ h, c'.truth.lookup x = some h → .inl (h, x) ∉ c.used) :
    Moves (c.book S) (c'.book S) :=
  ⟨rfl, used, fun k f => ⟨fun m => (new k m).elim f.1 (· f.2), closed k f.2⟩,
    fun x h e => (first x).elim (·.trans e) fun w => (nomatch w.1.symm.trans e), fun x h e => (sure x).elim (·.trans e) fun w => (nomatch w.1.symm.trans e),
    fun x h e => (first x).imp (·.symm.trans e) fun w => ⟨w.2.2 h, fun f => f.2.elim w.2.1 (· w.1)⟩, fun x h e => (sure x).imp (·.symm.trans e) (·.2 h e)⟩
variable (g : Good c S)
include g
theorem Good.note (y : Dig × Bool) : Good { c with kinds := y :: c.kinds } S ∧ Moves (c.book S) (Part.book { c with kinds := y :: c.kinds } S) :=
  ⟨{ g with names := fun z m => .tail _ (g.names z m), kinds := fun k m => .tail _ (g.kinds k m) },
    moves_of (fun _ => id) (fun _ => .inl) (fun k => Or.imp_right (by cases k; exacts [id, .tail _])) (fun _ => .inl rfl) fun _ => .inl rfl⟩
theorem Good.name (u : (rid, false) ∈ c.kinds) (v : (rid, true) ∉ c.kinds) (w : ¬ Opened c.fallen p) :
    Good { c with names := c.names ++ [((rid, p), h)] } S ∧ Moves (c.book S) (Part.book { c with names := c.names ++ [((rid, p), h)] } S) := by
  have no (h' p') : .inl (h', rid, p') ∉ c.used := fun m => v (g.kinds _ m)
  refine ⟨{ g with
    names := fun z m => (List.mem_append.1 m).elim (g.names z) fun m => by cases List.mem_singleton.1 m; exact u
    first := fun h' x m => (lookup_cases c.names (rid, p) x h).elim (·.trans (g.first h' x m)) fun e => (no h' p (e.2.1 ▸ m)).elim },
    moves_of (fun _ => id) (fun _ => .inl) (fun k => Or.imp_right ?_) (fun x => ?_) fun _ => .inl rfl⟩
  · cases k with
    | inl k => exact fun n => (lookup_cases c.names (rid, p) k.2 h).elim (fun e w => n (e.symm.trans w)) fun e => (n e.1).elim
    | inr => exact id
  · exact (lookup_cases c.names (rid, p) x h).imp_right fun ⟨a, e, _⟩ => ⟨a, e ▸ w, fun h' => e ▸ no h' p⟩
theorem Good.unnamed (v : (rid, false) ∉ c.kinds) : c.names.lookup (rid, p) = none := by
  cases e : c.names.lookup (rid, p)
  exacts [rfl, (v (g.names _ (lookup_mem e))).elim]
/-- A name comes into use, or is used again. -/
theorem Good.use {k : Name G} (e : c'.kinds = c.kinds ∧ c'.names = c.names ∧ c'.fallen = c.fallen ∧ c'.draws = c.draws ∧ c'.opened = c.opened ∧ c'.named = c.named ∧
      c'.flows = c.flows ∧ c'.wides = c.wides) (used : ∀ k', k' ∈ c'.used ↔ k' ∈ c.used ∨ k' = k) (u : (tag k, true) ∈ c.kinds) (v : (tag k, false) ∉ c.kinds)
    (w : k ∈ c.used ∨ ¬ Down c.fallen k) (pairs : ∀ h rid p, k = .inl (h, rid, p) → p.1 ≤ p.2)
    (truth : ∀ z ∈ c'.truth, c'.truth.lookup z.1 = some z.2) (offs : ∀ z ∈ c'.offs, c'.truth.lookup (z.1, z.2.1) ≠ some z.2.2)
    (sure : ∀ x, c'.truth.lookup x = c.truth.lookup x ∨ c.truth.lookup x = none ∧ ∀ h, c'.truth.lookup x = some h → .inl (h, x) ∉ c.used) :
    Good c' S ∧ Moves (c.book S) (c'.book S) := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ := e
  refine ⟨⟨by rw [e₁, e₂]; exact g.names, fun k' m => ?_, fun h x m => ?_, truth, offs, fun h rid p m => ?_, by rw [e₃, e₅]; exact g.opened,
    by rw [e₃, e₆]; exact g.named, fun k' m d => ?_, fun p m x f => ?_, by rw [e₃, e₄]; exact g.draws⟩,
    moves_of (fun k' m => (used k').2 (.inl m)) (fun k' m => ?_) (fun k' => ?_) (fun _ => .inl (by rw [e₂])) sure⟩
  · rw [e₁]; exact ((used k').1 m).elim (g.kinds k') (· ▸ u)
  · rw [e₂]; exact ((used _).1 m).elim (g.first h x) fun w => by subst w; exact g.unnamed v
  · exact ((used _).1 m).elim (g.pairs h rid p) fun w => pairs _ _ _ w.symm
  · rw [e₃] at d; exact ((used k').1 m).elim (g.out k' · d) fun e => g.out k' (e ▸ w.resolve_right (· (e ▸ d))) d
  · have := g.known p m x f
    cases x <;> simpa only [Part.Known, e₇, e₈] using this
  · refine ((used k').1 m).elim .inl fun e => e ▸ w.imp_right fun n d => d.elim n ?_
    cases k
    exacts [(· (g.unnamed v)), v]
  · unfold Part.closed; rw [e₁, e₂, e₃]; exact id
variable (u : (rid, true) ∈ c.kinds) (v : (rid, false) ∉ c.kinds) (w : .inl (h, rid, p) ∈ c.used ∨ ¬ Opened c.fallen p) (le : p.1 ≤ p.2)
include u v w le
theorem Good.sure (t : c.truth.lookup (rid, p) = some h ∨ c.truth.lookup (rid, p) = none ∧ (rid, p, h) ∉ c.offs) :
    let c' := { c with truth := c.truth ++ [((rid, p), h)] }; (Good c' S ∧ Moves (c.book S) (c'.book S)) ∧ c'.truth.lookup (rid, p) = some h := by
  have e : (c.truth ++ [((rid, p), h)]).lookup (rid, p) = some h := by
    rw [lookup_more]; rcases t with t | t; exacts [by rw [t]; rfl, by rw [t.1, if_pos rfl]; rfl]
  have cs (x) := lookup_cases c.truth (rid, p) x h
  refine ⟨g.use (k := .inl (h, rid, p)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun k' => ?_) u v w (fun _ _ _ e => by cases e; exact le) (fun z m => ?_)
    (fun z m e' => ?_) fun x => (cs x).imp_right fun y => ⟨y.1, fun h' e' m => ?_⟩, e⟩
  · simp only [Part.used, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton]; tauto
  · rcases List.mem_append.1 m with m | m
    · exact (cs z.1).elim (·.trans (g.truth z m)) fun y => nomatch y.1.symm.trans (g.truth z m)
    · cases List.mem_singleton.1 m; exact e
  · rcases cs (z.1, z.2.1) with y | ⟨y, y₁, y₂⟩
    · exact g.offs z m (y.symm.trans e')
    · obtain ⟨_, _, _⟩ := z
      cases y₁; cases y₂.symm.trans e'
      exact (t.resolve_left fun a => nomatch y.symm.trans a).2 m
  · obtain ⟨y, rfl, y₂⟩ := y
    cases y₂.symm.trans e'
    exact (used_inl.1 m).elim (fun a => nomatch y.symm.trans (g.truth _ a)) (t.resolve_left fun a => nomatch y.symm.trans a).2
theorem Good.off (t : c.truth.lookup (rid, p) ≠ some h) :
    let c' := { c with offs := (rid, p, h) :: c.offs }; Good c' S ∧ Moves (c.book S) (c'.book S) := by
  refine g.use (k := .inl (h, rid, p)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun k' => ?_) u v w (fun _ _ _ e => by cases e; exact le) g.truth
    (List.forall_mem_cons.2 ⟨t, g.offs⟩) fun _ => .inl rfl
  simp only [Part.used, List.map_cons, List.mem_append, List.mem_cons]; tauto
omit u v w le
theorem Good.ask {k : Seeded G} (u : (k.2.2, true) ∈ c.kinds) (v : (k.2.2, false) ∉ c.kinds) (w : k.1 ∉ c.fallen) :
    let c' := { c with asked := k :: c.asked }; Good c' S ∧ Moves (c.book S) (c'.book S) := by
  refine g.use (k := .inr k) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun k' => ?_) u v (.inr w) nofun g.truth g.offs fun _ => .inl rfl
  simp only [Part.used, List.map_cons, List.mem_append, List.mem_cons]; tauto
omit g
theorem part_enter (W : Gear G) (s : Mid G) (i j o) : ∃ n, part { s with toChest := s.toChest.enter W i j o } = { part s with named := s.named ++ n } ∧
    ∀ z ∈ n, z.hidden ∨ z.i ∈ s.vault.fallen ∨ z.j ∈ s.vault.fallen := by
  cases o with
  | none => exact ⟨[], by simp [Chest.enter, part], nofun⟩
  | some h =>
    rw [Chest.enter]; split
    · exact ⟨[], by simp [part], nofun⟩
    · refine ⟨_, rfl, fun z m => ?_⟩
      cases List.mem_singleton.1 m
      simp only [decide_eq_true_eq]; tauto
theorem Good.enter (g : Good c S) {n} (u : ∀ z ∈ n, z.hidden ∨ z.i ∈ c.fallen ∨ z.j ∈ c.fallen) : Good { c with named := c.named ++ n } S :=
  { g with named := fun z m => (List.mem_append.1 m).elim (g.named z) (u z) }

/-! ## The names that a fall shows -/
variable {s : Mid G} {j : Party G}
theorem mate_some {k} (e : s.toChest.mate j p = some k) (le : p.1 ≤ p.2) : pairOf j k = p := by
  obtain ⟨a, b⟩ := p
  unfold Chest.mate at e; split_ifs at e with _ u v <;> cases e
  · cases u; simp [pairOf, le]
  · cases v; simp [pairOf, le]
theorem mate_end (e : (s.toChest.mate j p).isSome) : Opened (s.vault.fallen ++ [j]) p := by
  unfold Chest.mate at e; split_ifs at e with _ u v
  exacts [(nomatch e), .inl (by simp [u]), .inr (by simp [v]), (nomatch e)]
theorem mate_of (n : ¬ Opened s.vault.fallen p) (o : Opened (s.vault.fallen ++ [j]) p) : ∃ k, s.toChest.mate j p = some k := by
  unfold Chest.mate; rw [if_neg n]; split_ifs with u v
  exacts [⟨_, rfl⟩, ⟨_, rfl⟩, (n (o.imp (by simp [u]) (by simp [v]))).elim]
def Entry.name (j : Party G) (x : Entry G) : Name G := .inl (x.2.2.1, x.1, pairOf j x.2.1)
theorem Good.entry (g : Good (part s) S) {x : Entry G} (w : x ∈ s.toChest.flowing j) :
    x.name j ∈ (part s).used ∧ (x.2.2.2 ↔ s.truth.lookup (x.1, pairOf j x.2.1) = some x.2.2.1) := by
  rcases List.mem_append.1 w with m₀ | m₀ <;> obtain ⟨z, m, e₀⟩ := List.mem_filterMap.1 m₀ <;> obtain ⟨k, e, rfl⟩ := Option.map_eq_some_iff.1 e₀
  · have u : .inl (z.2, z.1) ∈ (part s).used := used_inl.2 (.inl m)
    simp only [Entry.name, mate_some e (g.pairs _ _ _ u)]
    exact ⟨u, iff_of_true trivial (g.truth z m)⟩
  · have u : .inl (z.2.2, z.1, z.2.1) ∈ (part s).used := used_inl.2 (.inr m)
    simp only [Entry.name, mate_some e (g.pairs _ _ _ u)]
    exact ⟨u, iff_of_false Bool.false_ne_true (g.offs z m)⟩
theorem Good.entered (g : Good (part s) S) (u : .inl (h, rid, p) ∈ (part s).used) (n : ¬ Opened s.vault.fallen p) (o : Opened (s.vault.fallen ++ [j]) p) :
    .inl (h, rid, p) ∈ (s.toChest.flowing j).map (Entry.name j) := by
  obtain ⟨k, e⟩ := mate_of n o
  have e' := mate_some e (g.pairs _ _ _ u)
  rcases used_inl.1 u with m | m
  · exact List.mem_map.2 ⟨(rid, k, h, true), List.mem_append_left _ (List.mem_filterMap.2 ⟨_, m, by rw [e]; rfl⟩), by rw [Entry.name, e']⟩
  · exact List.mem_map.2 ⟨(rid, k, h, false), List.mem_append_right _ (List.mem_filterMap.2 ⟨_, m, by rw [e]; rfl⟩), by rw [Entry.name, e']⟩
theorem down_mono {F : List (Party G)} {k : Name G} (d : Down F k) : Down (F ++ [j]) k := by
  cases k
  exacts [d.imp (List.mem_append_left _) (List.mem_append_left _), List.mem_append_left _ d]
theorem some_more {A B : Type} [BEq A] {l l' : List (A × B)} {a} (h : (l.lookup a).isSome ∨ (l'.lookup a).isSome) : ((l ++ l').lookup a).isSome := by
  rw [List.lookup_append, Option.isSome_or]; simpa using h
theorem Good.fell (g : Good (part s) S) {keys f w l S₁ S₂} (hk : ∀ z ∈ keys, Opened (s.vault.fallen ++ [j]) z.1.1) (hl : ∀ z ∈ l, z.i = j)
    (e₁ : S₁.map (·.1) = (s.toChest.flowing j).map (Entry.name j)) (e₂ : S₂.map (·.1) = (s.asked.filter (·.1 = j)).map fun x => .inr (j, x.2))
    (f₁ : ∀ q ∈ S₁, ∃ y ∈ f, ∀ x, fits q.1 x → ∃ a v, x = .inl a ∧ ((q.2, a), v) ∈ y.2) (f₂ : ∀ q ∈ S₂, ∃ y ∈ w, y.1 = q.2 ∧ ∀ x, fits q.1 x → x = .inr ()) :
    Good (part (felled s j keys f w l)) (S ++ S₁ ++ S₂) := { g with
  opened := fun z m => (List.mem_append.1 m).elim (fun m => down_mono (k := .inl (none, 0, z.1.1)) (g.opened z m)) (hk z)
  named := fun z m => (g.named z m).imp_right (Or.imp (List.mem_append_left _) (List.mem_append_left _))
  draws := fun z m => (List.mem_append.1 m).elim (fun m => List.mem_append_left _ (g.draws z m)) fun m => hl z m ▸ List.mem_append_right _ (.head _)
  out := fun k m d => by
    simp only [List.map_append, List.mem_append, e₁, e₂]
    by_cases o : Down s.vault.fallen k
    · exact .inl (.inl (g.out k m o))
    rcases k with ⟨h, rid, p⟩ | ⟨i, x⟩
    · exact .inl (.inr (g.entered m o d))
    · cases List.mem_singleton.1 ((List.mem_append.1 d).resolve_left o)
      exact .inr (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨used_inr.1 m, decide_eq_true rfl⟩, rfl⟩)
  known := fun q m x t => by
    rcases List.mem_append.1 m with m | m
    · rcases List.mem_append.1 m with m | m
      · have := g.known q m x t
        cases x <;> exact some_more (.inl this)
      · obtain ⟨y, a, b⟩ := f₁ q m
        obtain ⟨x, v, rfl, b⟩ := b x t
        exact some_more (.inr (lookup_some (List.mem_flatten.2 ⟨_, List.mem_map_of_mem a, b⟩)))
    · obtain ⟨y, a, e, b⟩ := f₂ q m
      cases b x t
      exact some_more (.inr (lookup_some (y := y.2) (e ▸ a))) }
end MoulinMajority.Adaptive.Sealed.Keys.Flow
