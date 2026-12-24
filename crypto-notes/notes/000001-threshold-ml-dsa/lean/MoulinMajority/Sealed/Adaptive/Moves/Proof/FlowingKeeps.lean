import MoulinMajority.Sealed.Adaptive.Moves.Proof.FlowingShape
/-! # Each change of the state keeps the facts, and moves the book by the rules -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions (pairOf)
open MoulinMajority.Adaptive.Sealed.Many (runOut runOut_ask low lowLaw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
variable {c c' : Part G} {S : Shown G} {K : Keyring G} {rid : Dig} {p : Pr G} {h : Option (Handle G)} {R : Finset (Party G)}

theorem moves_of (used : c.used ⊆ c'.used) (new : ∀ k ∈ c'.used, k ∈ c.used ∨ ¬ c.closed k) (closed : ∀ k, c.closed k → c'.closed k)
    (first : ∀ x, c'.names.lookup x = c.names.lookup x ∨ c.names.lookup x = none ∧ ¬ Opened c.fallen x.2 ∧ ∀ h n, .inl (h, x.1, x.2, n) ∉ c.used)
    (sure : ∀ x, c'.truth.lookup x = c.truth.lookup x ∨ c.truth.lookup x = none ∧ ∀ h, c'.truth.lookup x = some h → ∀ n, .inl (h, x.1, x.2, n) ∉ c.used)
    (role : ∀ x R, c.roles.lookup x = some R → c'.roles.lookup x = some R := by exact fun _ _ => id) : Turns (c.book S K) (c'.book S K) :=
  ⟨rfl, rfl, used, fun k f => ⟨fun m => (new k m).elim f.1 (· f.2), closed k f.2⟩,
    fun x h e => (first x).elim (·.trans e) fun w => (nomatch w.1.symm.trans e), fun x h e => (sure x).elim (·.trans e) fun w => (nomatch w.1.symm.trans e), role,
    fun x h e => (first x).imp (·.symm.trans e) fun w n => ⟨w.2.2 h n, fun f => f.2.elim w.2.1 (· w.1)⟩, fun x h e => (sure x).imp (·.symm.trans e) (·.2 h e)⟩
variable (g : Good c S K)
include g
theorem Good.note (y : Dig × Bool) : Good { c with kinds := y :: c.kinds } S K ∧ Turns (c.book S K) (Part.book { c with kinds := y :: c.kinds } S K) :=
  ⟨{ g with names := fun z m => .tail _ (g.names z m), kinds := fun k m => .tail _ (g.kinds k m) },
    moves_of (fun _ => id) (fun _ => .inl) (fun k => Or.imp_right (by cases k; exacts [id, .tail _])) (fun _ => .inl rfl) fun _ => .inl rfl⟩
theorem Good.name (u : (rid, false) ∈ c.kinds) (v : (rid, true) ∉ c.kinds) (w : ¬ Opened c.fallen p) :
    Good { c with names := c.names ++ [((rid, p), h)] } S K ∧ Turns (c.book S K) (Part.book { c with names := c.names ++ [((rid, p), h)] } S K) := by
  have no (h' p' n) : .inl (h', rid, p', n) ∉ c.used := fun m => v (g.kinds _ m)
  refine ⟨{ g with
    names := fun z m => (List.mem_append.1 m).elim (g.names z) fun m => by cases List.mem_singleton.1 m; exact u
    first := fun h' x q n m => (lookup_cases c.names (rid, p) (x, q) h).elim (·.trans (g.first h' x q n m)) fun e => by cases e.2.1; exact (no h' _ n m).elim },
    moves_of (fun _ => id) (fun _ => .inl) (fun k => Or.imp_right ?_) (fun x => ?_) fun _ => .inl rfl⟩
  · cases k with
    | inl k => exact fun n => (lookup_cases c.names (rid, p) (k.2.1, k.2.2.1) h).elim (fun e w => n (e.symm.trans w)) fun e => (n e.1).elim
    | inr => exact id
  · exact (lookup_cases c.names (rid, p) x h).imp_right fun ⟨a, e, _⟩ => ⟨a, e ▸ w, fun h' => e ▸ no h' p⟩
theorem Good.unnamed (v : (rid, false) ∉ c.kinds) : c.names.lookup (rid, p) = none := by
  cases e : c.names.lookup (rid, p)
  exacts [rfl, (v (g.names _ (lookup_mem e))).elim]
/-- An identifier keeps its new parties. -/
theorem Good.cast (u : ∀ y ∈ c.roles, y.1 = rid → y.2 = R) : let c' := { c with roles := (rid, R) :: c.roles }
    (Good c' S K ∧ Turns (c.book S K) (c'.book S K)) ∧ c'.used = c.used ∧ c'.roles.lookup rid = some R := by
  intro c'
  have keeps (x R') (e : c.roles.lookup x = some R') : c'.roles.lookup x = some R' := by
    by_cases a : x = rid
    · subst a; obtain rfl : R' = R := u _ (lookup_mem e) rfl; exact List.lookup_cons_self
    · exact (List.lookup_cons.trans (by rw [beq_false_of_ne a])).trans e
  have same {h x p n} (m : .inl (h, x, p, n) ∈ c.used) : c'.role x = c.role x := congrArg (·.getD ∅) (keeps _ _ (g.pairs _ _ _ _ m).2)
  have e : c'.used = c.used := congrArg (· ++ _) (congr (congrArg _ (List.map_congr_left fun z m => by rw [same (used_inl.2 ⟨.inl m, rfl⟩)]))
    (List.map_congr_left fun z m => by rw [same (used_inl.2 ⟨.inr m, rfl⟩)]))
  exact ⟨⟨{ g with
    kinds := e ▸ g.kinds, first := e ▸ g.first, out := e ▸ g.out
    pairs := fun h x p n m => ⟨(g.pairs h x p n (e ▸ m)).1, same (e ▸ m) ▸ keeps _ _ (g.pairs h x p n (e ▸ m)).2⟩ },
    moves_of (fun _ m => e ▸ m) (fun _ m => .inl (e ▸ m)) (fun _ => id) (fun _ => .inl rfl) (fun _ => .inl rfl) keeps⟩, e, List.lookup_cons_self⟩
/-- A name comes into use, or is used again. -/
theorem Good.use {k : Name G} (e : c'.kinds = c.kinds ∧ c'.names = c.names ∧ c'.fallen = c.fallen ∧ c'.draws = c.draws ∧ c'.opened = c.opened ∧ c'.named = c.named ∧
      c'.flows = c.flows ∧ c'.wides = c.wides ∧ c'.roles = c.roles ∧ c'.lates = c.lates) (used : ∀ k', k' ∈ c'.used ↔ k' ∈ c.used ∨ k' = k) (u : (tag k, true) ∈ c.kinds) (v : (tag k, false) ∉ c.kinds)
    (w : k ∈ c.used ∨ ¬ Down c.fallen k) (pairs : ∀ h rid p n, k = .inl (h, rid, p, n) → p.1 ≤ p.2 ∧ c.roles.lookup rid = some (c.role rid))
    (truth : ∀ z ∈ c'.truth, c'.truth.lookup z.1 = some z.2) (offs : ∀ z ∈ c'.offs, c'.truth.lookup (z.1, z.2.1) ≠ some z.2.2)
    (sure : ∀ x, c'.truth.lookup x = c.truth.lookup x ∨ c.truth.lookup x = none ∧ ∀ h, c'.truth.lookup x = some h → ∀ n, .inl (h, x.1, x.2, n) ∉ c.used) :
    Good c' S K ∧ Turns (c.book S K) (c'.book S K) := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₀⟩ := e
  refine ⟨⟨by rw [e₁, e₂]; exact g.names, fun k' m => ?_, fun h x p n m => ?_, truth, offs, fun h rid p n m => ?_, by rw [e₃, e₅]; exact g.opened,
    by rw [e₃, e₆]; exact g.named, fun k' m d => ?_, fun p m x f => ?_, by rw [e₃, e₄]; exact g.draws, by rw [e₀]; exact g.late, by rw [e₈]; exact g.keys⟩,
    moves_of (fun k' m => (used k').2 (.inl m)) (fun k' m => ?_) (fun k' => ?_) (fun _ => .inl (by rw [e₂])) sure (by rw [e₉]; exact fun _ _ => id)⟩
  · rw [e₁]; exact ((used k').1 m).elim (g.kinds k') (· ▸ u)
  · rw [e₂]; exact ((used _).1 m).elim (g.first h x p n) fun w => by subst w; exact g.unnamed v
  · rw [Part.role, e₉]; exact ((used _).1 m).elim (g.pairs h rid p n) fun w => pairs _ _ _ _ w.symm
  · rw [e₃] at d; exact ((used k').1 m).elim (g.out k' · d) fun e => g.out k' (e ▸ w.resolve_right (· (e ▸ d))) d
  · have := g.known p m x f
    cases x <;> simpa only [Part.Known, e₇, e₈] using this
  · refine ((used k').1 m).elim .inl fun e => e ▸ w.imp_right fun n d => d.elim n ?_
    cases k
    exacts [(· (g.unnamed v)), v]
  · unfold Part.closed; rw [e₁, e₂, e₃]; exact id
variable (u : (rid, true) ∈ c.kinds) (v : (rid, false) ∉ c.kinds) (w : runName h rid p (c.role rid) ∈ c.used ∨ ¬ Opened c.fallen p)
  (le : p.1 ≤ p.2 ∧ c.roles.lookup rid = some (c.role rid))
include u v w le
theorem Good.sure (t : c.truth.lookup (rid, p) = some h ∨ c.truth.lookup (rid, p) = none ∧ (rid, p, h) ∉ c.offs) :
    let c' := { c with truth := c.truth ++ [((rid, p), h)] }; (Good c' S K ∧ Turns (c.book S K) (c'.book S K)) ∧ c'.truth.lookup (rid, p) = some h := by
  have e : (c.truth ++ [((rid, p), h)]).lookup (rid, p) = some h := by
    rw [lookup_more]; rcases t with t | t; exacts [by rw [t]; rfl, by rw [t.1, if_pos rfl]; rfl]
  have cs (x) := lookup_cases c.truth (rid, p) x h
  refine ⟨g.use (k := runName h rid p (c.role rid)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun k' => ?_) u v w (fun _ _ _ _ e => by cases e; exact le) (fun z m => ?_)
    (fun z m e' => ?_) fun x => (cs x).imp_right fun y => ⟨y.1, fun h' e' n m => ?_⟩, e⟩
  · simp only [Part.used, Part.role, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton]; tauto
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
    exact (used_inl.1 m).1.elim (fun a => nomatch y.symm.trans (g.truth _ a)) (t.resolve_left fun a => nomatch y.symm.trans a).2
theorem Good.off (t : c.truth.lookup (rid, p) ≠ some h) :
    let c' := { c with offs := (rid, p, h) :: c.offs }; Good c' S K ∧ Turns (c.book S K) (c'.book S K) := by
  refine g.use (k := runName h rid p (c.role rid)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun k' => ?_) u v w (fun _ _ _ _ e => by cases e; exact le) g.truth
    (List.forall_mem_cons.2 ⟨t, g.offs⟩) fun _ => .inl rfl
  simp only [Part.used, Part.role, List.map_cons, List.mem_append, List.mem_cons]; tauto
omit u v w le
theorem Good.ask {k : Seeded G} (u : (k.2.2, true) ∈ c.kinds) (v : (k.2.2, false) ∉ c.kinds) (w : k.1 ∉ c.fallen) :
    let c' := { c with asked := k :: c.asked }; Good c' S K ∧ Turns (c.book S K) (c'.book S K) := by
  refine g.use (k := .inr k) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun k' => ?_) u v (.inr w) nofun g.truth g.offs fun _ => .inl rfl
  simp only [Part.used, Part.role, List.map_cons, List.mem_append, List.mem_cons]; tauto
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
theorem Good.enter (g : Good c S K) {n} (u : ∀ z ∈ n, z.hidden ∨ z.i ∈ c.fallen ∨ z.j ∈ c.fallen) : Good { c with named := c.named ++ n } S K :=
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
def Entry.name (role : Dig → Finset (Party G)) (j : Party G) (x : Entry G) : Name G := runName x.2.2.1 x.1 (pairOf j x.2.1) (role x.1)
theorem Good.entry (g : Good (part s) S K) {x : Entry G} (w : x ∈ s.toChest.flowing j) :
    x.name s.toChest.role j ∈ (part s).used ∧ (x.2.2.2 ↔ s.truth.lookup (x.1, pairOf j x.2.1) = some x.2.2.1) := by
  rcases List.mem_append.1 w with m₀ | m₀ <;> obtain ⟨z, m, e₀⟩ := List.mem_filterMap.1 m₀ <;> obtain ⟨k, e, rfl⟩ := Option.map_eq_some_iff.1 e₀
  · have u : runName z.2 z.1.1 z.1.2 (s.toChest.role z.1.1) ∈ (part s).used := used_inl.2 ⟨.inl m, rfl⟩
    simp only [Entry.name, mate_some e (g.pairs _ _ _ _ u).1]
    exact ⟨u, iff_of_true trivial (g.truth z m)⟩
  · have u : runName z.2.2 z.1 z.2.1 (s.toChest.role z.1) ∈ (part s).used := used_inl.2 ⟨.inr m, rfl⟩
    simp only [Entry.name, mate_some e (g.pairs _ _ _ _ u).1]
    exact ⟨u, iff_of_false Bool.false_ne_true (g.offs z m)⟩
theorem Good.entered (g : Good (part s) S K) {n} (u : .inl (h, rid, p, n) ∈ (part s).used) (d : ¬ Opened s.vault.fallen p) (o : Opened (s.vault.fallen ++ [j]) p) :
    .inl (h, rid, p, n) ∈ (s.toChest.flowing j).map (Entry.name s.toChest.role j) := by
  obtain ⟨k, e⟩ := mate_of d o
  have e' := mate_some e (g.pairs _ _ _ _ u).1
  obtain ⟨m | m, rfl⟩ := used_inl.1 u
  · exact List.mem_map.2 ⟨(rid, k, h, true), List.mem_append_left _ (List.mem_filterMap.2 ⟨_, m, by rw [e]; rfl⟩), by rw [Entry.name, e']; rfl⟩
  · exact List.mem_map.2 ⟨(rid, k, h, false), List.mem_append_right _ (List.mem_filterMap.2 ⟨_, m, by rw [e]; rfl⟩), by rw [Entry.name, e']; rfl⟩
theorem down_mono {F : List (Party G)} {k : Name G} (d : Down F k) : Down (F ++ [j]) k := by
  cases k
  exacts [d.imp (List.mem_append_left _) (List.mem_append_left _), List.mem_append_left _ d]
/-- The values y hold the streams and late pads under the name q. -/
def Lays (q : Name G × Dig) (y : Freed G) : Prop := (∀ x, fits q.1 x → ∃ n, x = .inl n ∧ ∃ z ∈ y.2, z.1.1 = (q.2, n)) ∧
  ∀ h rid a b R, q.1 = runName h rid (pairOf a b) R → ∃ z ∈ y.2, z.2.1 = (h, rid, (a, b), marks h R a b)
theorem Good.fell (g : Good (part s) S K) {keys f w l n S₁ S₂ K₂} (hk : ∀ z ∈ keys, Opened (s.vault.fallen ++ [j]) z.1.1) (hl : ∀ z ∈ l, z.i = j)
    (e₁ : S₁.map (·.1) = (s.toChest.flowing j).map (Entry.name s.toChest.role j)) (e₂ : S₂.map (·.1) = (s.asked.filter (·.1 = j)).map fun x => .inr (j, x.2))
    (f₁ : ∀ q ∈ S₁, ∃ y ∈ f, Lays q y) (f₂ : ∀ q ∈ S₂, ∃ y ∈ w, y.1 = q.2 ∧ ∃ k, q.1 = .inr k) (f₃ : ∀ q ∈ K₂, ∃ y ∈ w, y.2.1 = q.2) :
    Good (part (felled s j keys f w l n)) (S ++ S₁ ++ S₂) (K ++ K₂) := { g with
  opened := fun z m => (List.mem_append.1 m).elim (fun m => (g.opened z m).imp (List.mem_append_left _) (List.mem_append_left _)) (hk z)
  named := fun z m => (g.named z m).imp_right (Or.imp (List.mem_append_left _) (List.mem_append_left _))
  draws := fun z m => (List.mem_append.1 m).elim (fun m => List.mem_append_left _ (g.draws z m)) fun m => hl z m ▸ List.mem_append_right _ (.head _)
  out := fun k m d => by
    simp only [List.map_append, List.mem_append, e₁, e₂]
    by_cases o : Down s.vault.fallen k
    · exact .inl (.inl (g.out k m o))
    rcases k with ⟨h, rid, p, n⟩ | ⟨i, x⟩
    · exact .inl (.inr (g.entered m o d))
    · cases List.mem_singleton.1 ((List.mem_append.1 d).resolve_left o)
      exact .inr (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨used_inr.1 m, decide_eq_true rfl⟩, rfl⟩)
  known := fun q m x t => by
    rcases List.mem_append.1 m with m | m
    · rcases List.mem_append.1 m with m | m
      · have := g.known q m x t
        cases x <;> exact some_more (.inl this)
      · obtain ⟨y, a, b⟩ := f₁ q m
        obtain ⟨x, rfl, z, b, e⟩ := b.1 x t
        exact some_more (.inr (lookup_some (y := z.1.2) (e ▸ List.mem_map_of_mem (List.mem_flatten.2 ⟨_, List.mem_map_of_mem a, b⟩))))
    · obtain ⟨y, a, e, k, b⟩ := f₂ q m
      rw [b] at t
      cases x
      exacts [t.elim, some_more (.inr (lookup_some (y := y.2) (e ▸ a)))]
  late := fun q m h rid a b R t => by
    rcases List.mem_append.1 m with m | m
    · rcases List.mem_append.1 m with m | m
      · exact some_more (.inl (g.late q m h rid a b R t))
      · obtain ⟨y, c, u⟩ := f₁ q m
        obtain ⟨z, u, e⟩ := u.2 h rid a b R t
        exact some_more (.inr (lookup_some (y := z.2.2) (e ▸ List.mem_map_of_mem (List.mem_flatten.2 ⟨_, List.mem_map_of_mem c, u⟩))))
    · obtain ⟨y, a, e, k, b⟩ := f₂ q m
      cases b.symm.trans t
  keys := fun q m => by
    refine List.find?_isSome.2 ((List.mem_append.1 m).elim (fun m => ?_) fun m => ?_)
    · obtain ⟨y, a, e⟩ := List.find?_isSome.1 (g.keys q m); exact ⟨y, List.mem_append_left _ a, e⟩
    · obtain ⟨y, a, e⟩ := f₃ q m; exact ⟨y, List.mem_append_right _ a, decide_eq_true e⟩ }
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Flow
