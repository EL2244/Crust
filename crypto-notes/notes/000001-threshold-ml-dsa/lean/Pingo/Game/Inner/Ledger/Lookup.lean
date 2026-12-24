import Pingo.Statement.Inner

/-! # Pingo: lookups in a ledger

How each lookup changes under a new entry. A lemma `_hit` treats an entry that the lookup reads, and a lemma `_skip` any other entry.
A lemma `_mem` finds the entry behind a value, and a lemma `_eq_none` says when there is no value. -/
noncomputable section
namespace Pingo.Ledger
open Classical Finset Function
open Common Coin Relation
variable {Γ : Family} {l : Ledger Γ} {x y : Inner Γ} {a : x.Ans} {e : Σ x : Inner Γ, x.Ans}

@[simp] theorem has_nil : ¬ Has ([] : Ledger Γ) x := by simp [Has]
@[simp] theorem has_cons : Has (⟨x, a⟩ :: l) y ↔ y = x ∨ l.Has y := by
  refine ⟨fun ⟨b, h⟩ => (List.mem_cons.1 h).imp (fun h => congrArg Sigma.fst h) fun h => ⟨b, h⟩, ?_⟩
  rintro (rfl | ⟨b, h⟩)
  exacts [⟨a, List.mem_cons_self⟩, ⟨b, List.mem_cons_of_mem _ h⟩]
theorem Has.cons (h : l.Has y) : Has (e :: l) y := h.imp fun _ => List.mem_cons_of_mem _
theorem Has.of_mem (h : ⟨x, a⟩ ∈ l) : l.Has x := ⟨a, h⟩
theorem Has.mono {l' : Ledger Γ} (h : l.Has y) (s : l <:+ l') : l'.Has y := h.imp fun _ m => s.subset m
@[simp] theorem got_nil : got ([] : Ledger Γ) x = none := rfl
@[simp] theorem got_hit : got (⟨x, a⟩ :: l) x = some a := List.dlookup_cons_eq ..
@[simp] theorem got_skip (h : y ≠ x) : got (⟨x, a⟩ :: l) y = l.got y := List.dlookup_cons_ne _ _ h
theorem got_mem (h : l.got x = some a) : ⟨x, a⟩ ∈ l := List.of_mem_dlookup h
theorem got_eq_none : l.got x = none ↔ ¬ l.Has x := by
  rw [got, List.dlookup_eq_none, List.mem_keys]; rfl
theorem got_isSome : (l.got x).isSome ↔ l.Has x := by rw [← Option.ne_none_iff_isSome, Ne, got_eq_none, not_not]

/-- The pool and block of a content. -/
def content (l : Ledger Γ) (ct : Dig) : Option (Dig × Serial) :=
  l.findSome? fun | ⟨.content x p b, _⟩ => if x = ct then some (p, b) else none | _ => none
theorem place_eq (l : Ledger Γ) (ct : Dig) : l.place ct = (l.content ct).bind fun y => (l.layout y.1).map (y.1, y.2, ·) := rfl
/-- The reply of `j` on a content, less what the caller knew. -/
def replied (l : Ledger Γ) (ct : Dig) (j : Place Γ) : Option Sd :=
  l.findSome? fun | ⟨.reply c j' x, a⟩ => if (c, j') = (ct, j) then some (a - x) else none | _ => none

@[simp] theorem layout_nil (pid : Dig) : layout ([] : Ledger Γ) pid = none := rfl
@[simp] theorem layout_hit (pid : Dig) (p L) (a : Unit) :
    layout (⟨.pool p L, a⟩ :: l) pid = if p = pid then some L else l.layout pid := by
  simp only [layout, List.findSome?_cons]; split_ifs <;> rfl
@[simp] theorem layout_skip (pid : Dig) (h : ∀ {p L}, x ≠ .pool p L) : layout (⟨x, a⟩ :: l) pid = l.layout pid := by
  cases x <;> first | rfl | exact (h rfl).elim | simp at h
@[simp] theorem listed_nil (lst : Dig) : listed ([] : Ledger Γ) lst = none := rfl
@[simp] theorem listed_hit (lst : Dig) (v p) (a : Unit) :
    listed (⟨.list v p, a⟩ :: l) lst = if v = lst then some p else l.listed lst := by
  simp only [listed, List.findSome?_cons]; split_ifs <;> rfl
@[simp] theorem listed_skip (lst : Dig) (h : ∀ {v p}, x ≠ .list v p) : listed (⟨x, a⟩ :: l) lst = l.listed lst := by
  cases x <;> first | rfl | exact (h rfl).elim | simp at h
@[simp] theorem content_nil (ct : Dig) : content ([] : Ledger Γ) ct = none := rfl
@[simp] theorem content_hit (ct : Dig) (c p b) (a : Unit) :
    content (⟨.content c p b, a⟩ :: l) ct = if c = ct then some (p, b) else l.content ct := by
  simp only [content, List.findSome?_cons]; split_ifs <;> rfl
@[simp] theorem content_skip (ct : Dig) (h : ∀ {c p b}, x ≠ .content c p b) : content (⟨x, a⟩ :: l) ct = l.content ct := by
  cases x <;> first | rfl | exact (h rfl).elim | simp at h
@[simp] theorem scene_nil (vw : Dig) : scene ([] : Ledger Γ) vw = none := rfl
@[simp] theorem scene_hit (vw : Dig) (v s) (a : Unit) :
    scene (⟨.view v s, a⟩ :: l) vw = if v = vw then some s else l.scene vw := by
  simp only [scene, List.findSome?_cons]; split_ifs <;> rfl
@[simp] theorem scene_skip (vw : Dig) (h : ∀ {v s}, x ≠ .view v s) : scene (⟨x, a⟩ :: l) vw = l.scene vw := by
  cases x <;> first | rfl | exact (h rfl).elim | simp at h
@[simp] theorem twist_nil (pid : Dig) (b k : Serial) (j : Place Γ) : twist ([] : Ledger Γ) pid b k j = none := rfl
@[simp] theorem twist_hit (pid : Dig) (b k : Serial) (j : Place Γ) (p b' k' j' w) (a : Pad 10) :
    twist (⟨.cells p b' k' j' w, a⟩ :: l) pid b k j = if (p, b', k', j') = (pid, b, k, j) then some w else l.twist pid b k j := by
  simp only [twist, List.findSome?_cons]; split_ifs <;> rfl
@[simp] theorem twist_skip (pid : Dig) (b k : Serial) (j : Place Γ) (h : ∀ {p b k j w}, x ≠ .cells p b k j w) : twist (⟨x, a⟩ :: l) pid b k j = l.twist pid b k j := by
  cases x <;> first | rfl | exact (h rfl).elim | simp at h
@[simp] theorem scored_nil (pid : Dig) (b k : Serial) (j : Place Γ) : scored ([] : Ledger Γ) pid b k j = none := rfl
@[simp] theorem scored_hit (pid : Dig) (b k : Serial) (j : Place Γ) (p b' k' j' c) (a : Score) :
    scored (⟨.score p b' k' j' c, a⟩ :: l) pid b k j = if (p, b', k', j') = (pid, b, k, j) then some (c, a) else l.scored pid b k j := by
  simp only [scored, List.findSome?_cons]; split_ifs <;> rfl
@[simp] theorem scored_skip (pid : Dig) (b k : Serial) (j : Place Γ) (h : ∀ {p b k j c}, x ≠ .score p b k j c) : scored (⟨x, a⟩ :: l) pid b k j = l.scored pid b k j := by
  cases x <;> first | rfl | exact (h rfl).elim | simp at h
@[simp] theorem tossed_nil (pid : Dig) (b k : Serial) : tossed ([] : Ledger Γ) pid b k = none := rfl
@[simp] theorem tossed_hit (pid : Dig) (b k : Serial) (p b' k' v) (a : Party Γ → Γ.tw.W) :
    tossed (⟨.toss p b' k' v, a⟩ :: l) pid b k = if (p, b', k') = (pid, b, k) then some (v, a) else l.tossed pid b k := by
  simp only [tossed, List.findSome?_cons]; split_ifs <;> rfl
@[simp] theorem tossed_skip (pid : Dig) (b k : Serial) (h : ∀ {p b k v}, x ≠ .toss p b k v) : tossed (⟨x, a⟩ :: l) pid b k = l.tossed pid b k := by
  cases x <;> first | rfl | exact (h rfl).elim | simp at h
@[simp] theorem weighed_nil (ct : Dig) (j : Place Γ) : weighed ([] : Ledger Γ) ct j = none := rfl
@[simp] theorem weighed_hit (ct : Dig) (j : Place Γ) (c j' w) (a : F × F) :
    weighed (⟨.weights c j' w, a⟩ :: l) ct j = if (c, j') = (ct, j) then some (w, a) else l.weighed ct j := by
  simp only [weighed, List.findSome?_cons]; split_ifs <;> rfl
@[simp] theorem weighed_skip (ct : Dig) (j : Place Γ) (h : ∀ {c j w}, x ≠ .weights c j w) : weighed (⟨x, a⟩ :: l) ct j = l.weighed ct j := by
  cases x <;> first | rfl | exact (h rfl).elim | simp at h
@[simp] theorem replied_nil (ct : Dig) (j : Place Γ) : replied ([] : Ledger Γ) ct j = none := rfl
@[simp] theorem replied_hit (ct : Dig) (j : Place Γ) (c j' v) (a : Sd) :
    replied (⟨.reply c j' v, a⟩ :: l) ct j = if (c, j') = (ct, j) then some (a - v) else l.replied ct j := by
  simp only [replied, List.findSome?_cons]; split_ifs <;> rfl
@[simp] theorem replied_skip (ct : Dig) (j : Place Γ) (h : ∀ {c j v}, x ≠ .reply c j v) : replied (⟨x, a⟩ :: l) ct j = l.replied ct j := by
  cases x <;> first | rfl | exact (h rfl).elim | simp at h
@[simp] theorem proved_nil (ct : Dig) (j : Place Γ) : proved ([] : Ledger Γ) ct j = none := rfl
@[simp] theorem proved_hit (ct : Dig) (j : Place Γ) (c k j') (a : Salt × (Leaf → ℤ) × (Later → ℤ)) :
    proved (⟨.prove c k j', some a⟩ :: l) ct j = if (c, j') = (ct, j) then some (k, a) else l.proved ct j := by
  simp only [proved, List.findSome?_cons]; split_ifs <;> rfl
@[simp] theorem proved_none (ct : Dig) (j : Place Γ) (c k j') : proved (⟨.prove c k j', none⟩ :: l) ct j = l.proved ct j := rfl
@[simp] theorem proved_skip (ct : Dig) (j : Place Γ) (h : ∀ {c k j}, x ≠ .prove c k j) : proved (⟨x, a⟩ :: l) ct j = l.proved ct j := by
  cases x <;> first | rfl | exact (h rfl).elim
theorem proved_other {ct c : Dig} {j j' : Place Γ} {k} {a} (h : (c, j') ≠ (ct, j)) :
    proved (⟨.prove c k j', a⟩ :: l) ct j = l.proved ct j := by cases a <;> simp only [proved_none, proved_hit, if_neg h]
@[simp] theorem folded_nil (ct : Dig) (j : Place Γ) : folded ([] : Ledger Γ) ct j = [] := rfl
@[simp] theorem folded_hit (ct : Dig) (j : Place Γ) (c j' s) (a : F × F ⊕ F) :
    folded (⟨.coin c j' s, a⟩ :: l) ct j = if (c, j') = (ct, j) then l.folded ct j ++ [(s, a)] else l.folded ct j := by
  simp only [folded, List.filterMap_cons]; split_ifs <;> simp
@[simp] theorem folded_skip (ct : Dig) (j : Place Γ) (h : ∀ {c j s}, x ≠ .coin c j s) : folded (⟨x, a⟩ :: l) ct j = l.folded ct j := by
  cases x <;> first | rfl | exact (h rfl).elim
@[simp] theorem place_nil (ct : Dig) : place ([] : Ledger Γ) ct = none := rfl
@[simp] theorem place_skip (ct : Dig) (h : ∀ {c p b}, x ≠ .content c p b) (h' : ∀ {p L}, x ≠ .pool p L) :
    place (⟨x, a⟩ :: l) ct = l.place ct := by simp only [place_eq, content_skip _ h, layout_skip _ h']
@[simp] theorem place_hit (ct : Dig) (c p b) (a : Unit) :
    place (⟨.content c p b, a⟩ :: l) ct = if c = ct then (l.layout p).map (p, b, ·) else l.place ct := by
  simp only [place_eq, content_hit]; split_ifs <;> simp
theorem place_some {ct pid b L} : l.place ct = some (pid, b, L) ↔ l.content ct = some (pid, b) ∧ l.layout pid = some L := by
  rw [place_eq]; rcases l.content ct with _ | ⟨p, b'⟩ <;> simp
  aesop
theorem place_layout {ct} {y : Dig × Serial × Layout Γ} (h : l.place ct = some y) : l.layout y.1 = some y.2.2 := (place_some.1 h).2

/-! ## The entry behind a value -/
theorem layout_mem {pid L} (h : l.layout pid = some L) : l.Has (.pool pid L) := by
  obtain ⟨⟨x, a⟩, m, e⟩ := List.exists_of_findSome?_eq_some h
  cases x <;> simp at e
  casesm* _ ∧ _; subst_vars; first | exact m | exact ⟨_, m⟩
theorem layout_eq_none {pid} : l.layout pid = none ↔ ∀ L, ¬ l.Has (.pool pid L) := by
  induction l with
  | nil => simp
  | cons e l ih => obtain ⟨x, a⟩ := e; cases x <;> simp [ih] <;> grind
theorem listed_mem {lst p} (h : l.listed lst = some p) : l.Has (.list lst p) := by
  obtain ⟨⟨x, a⟩, m, e⟩ := List.exists_of_findSome?_eq_some h
  cases x <;> simp at e
  casesm* _ ∧ _; subst_vars; first | exact m | exact ⟨_, m⟩
theorem listed_eq_none {lst} : l.listed lst = none ↔ ∀ p, ¬ l.Has (.list lst p) := by
  induction l with
  | nil => simp
  | cons e l ih => obtain ⟨x, a⟩ := e; cases x <;> simp [ih] <;> grind
theorem content_mem {ct p b} (h : l.content ct = some (p, b)) : l.Has (.content ct p b) := by
  obtain ⟨⟨x, a⟩, m, e⟩ := List.exists_of_findSome?_eq_some h
  cases x <;> simp at e
  casesm* _ ∧ _; subst_vars; first | exact m | exact ⟨_, m⟩
theorem content_eq_none {ct} : l.content ct = none ↔ ∀ p b, ¬ l.Has (.content ct p b) := by
  induction l with
  | nil => simp
  | cons e l ih => obtain ⟨x, a⟩ := e; cases x <;> simp [ih] <;> grind
theorem scene_mem {vw s} (h : l.scene vw = some s) : l.Has (.view vw s) := by
  obtain ⟨⟨x, a⟩, m, e⟩ := List.exists_of_findSome?_eq_some h
  cases x <;> simp at e
  casesm* _ ∧ _; subst_vars; first | exact m | exact ⟨_, m⟩
theorem scene_eq_none {vw} : l.scene vw = none ↔ ∀ s, ¬ l.Has (.view vw s) := by
  induction l with
  | nil => simp
  | cons e l ih => obtain ⟨x, a⟩ := e; cases x <;> simp [ih] <;> grind
theorem twist_mem {pid b k j w} (h : l.twist pid b k j = some w) : l.Has (.cells pid b k j w) := by
  obtain ⟨⟨x, a⟩, m, e⟩ := List.exists_of_findSome?_eq_some h
  cases x <;> simp at e
  casesm* _ ∧ _; subst_vars; first | exact m | exact ⟨_, m⟩
theorem twist_eq_none {pid b k j} : l.twist pid b k j = none ↔ ∀ w, ¬ l.Has (.cells pid b k j w) := by
  induction l with
  | nil => simp
  | cons e l ih => obtain ⟨x, a⟩ := e; cases x <;> simp [ih] <;> grind
theorem scored_mem {pid b k j c o} (h : l.scored pid b k j = some (c, o)) : ⟨.score pid b k j c, o⟩ ∈ l := by
  obtain ⟨⟨x, a⟩, m, e⟩ := List.exists_of_findSome?_eq_some h
  cases x <;> simp at e
  casesm* _ ∧ _; subst_vars; first | exact m | exact ⟨_, m⟩
theorem scored_eq_none {pid b k j} : l.scored pid b k j = none ↔ ∀ c, ¬ l.Has (.score pid b k j c) := by
  induction l with
  | nil => simp
  | cons e l ih => obtain ⟨x, a⟩ := e; cases x <;> simp [ih] <;> grind
theorem tossed_mem {pid b k v ω} (h : l.tossed pid b k = some (v, ω)) : ⟨.toss pid b k v, ω⟩ ∈ l := by
  obtain ⟨⟨x, a⟩, m, e⟩ := List.exists_of_findSome?_eq_some h
  cases x <;> simp at e
  casesm* _ ∧ _; subst_vars; first | exact m | exact ⟨_, m⟩
theorem tossed_eq_none {pid b k} : l.tossed pid b k = none ↔ ∀ v, ¬ l.Has (.toss pid b k v) := by
  induction l with
  | nil => simp
  | cons e l ih => obtain ⟨x, a⟩ := e; cases x <;> simp [ih] <;> grind
theorem weighed_mem {ct j w u} (h : l.weighed ct j = some (w, u)) : ⟨.weights ct j w, u⟩ ∈ l := by
  obtain ⟨⟨x, a⟩, m, e⟩ := List.exists_of_findSome?_eq_some h
  cases x <;> simp at e
  casesm* _ ∧ _; subst_vars; first | exact m | exact ⟨_, m⟩
theorem weighed_eq_none {ct j} : l.weighed ct j = none ↔ ∀ w, ¬ l.Has (.weights ct j w) := by
  induction l with
  | nil => simp
  | cons e l ih => obtain ⟨x, a⟩ := e; cases x <;> simp [ih] <;> grind
theorem replied_mem {ct j v} (h : l.replied ct j = some v) : ∃ u a, ⟨.reply ct j u, a⟩ ∈ l ∧ v = a - u := by
  obtain ⟨⟨x, a⟩, m, e⟩ := List.exists_of_findSome?_eq_some h
  cases x <;> simp at e
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e; exact ⟨_, _, m, rfl⟩
theorem replied_eq_none {ct j} : l.replied ct j = none ↔ ∀ u, ¬ l.Has (.reply ct j u) := by
  induction l with
  | nil => simp
  | cons e l ih => obtain ⟨x, a⟩ := e; cases x <;> simp [ih] <;> grind
theorem proved_mem {ct j k v} (h : l.proved ct j = some (k, v)) : ⟨.prove ct k j, some v⟩ ∈ l := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    obtain ⟨x, a⟩ := e
    by_cases p : ∃ c k j, x = .prove c k j
    · obtain ⟨c, k', j', rfl⟩ := p
      cases a with
      | none => exact List.mem_cons_of_mem _ (ih h)
      | some a =>
        rw [proved_hit] at h; split_ifs at h with q
        · cases q; cases h; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_of_mem _ (ih (by rwa [proved_skip _ _ fun h => p ⟨_, _, _, h⟩] at h))
theorem proved_eq_none {ct j} : l.proved ct j = none ↔ ∀ k v, ⟨.prove ct k j, some v⟩ ∉ l := by
  refine ⟨fun h k v m => ?_, fun h => ?_⟩
  · simpa using List.findSome?_eq_none_iff.1 h _ m
  · rcases e : l.proved ct j with _ | ⟨k, v⟩
    exacts [rfl, (h k v (proved_mem e)).elim]
theorem mem_folded {ct j s v} : (s, v) ∈ l.folded ct j ↔ ⟨.coin ct j s, v⟩ ∈ l := by
  induction l with
  | nil => simp
  | cons e l ih => obtain ⟨x, a⟩ := e; cases x <;> simp [ih]; split_ifs <;> simp [ih] <;> grind
theorem folded_eq_nil {ct j} : l.folded ct j = [] ↔ ∀ s, ¬ l.Has (.coin ct j s) := by
  simp only [List.eq_nil_iff_forall_not_mem, Prod.forall, mem_folded, Has, not_exists]
theorem place_mem {ct} {y : Dig × Serial × Layout Γ} (h : l.place ct = some y) : l.Has (.content ct y.1 y.2.1) :=
  content_mem (place_some.1 h).1
end Pingo.Ledger
