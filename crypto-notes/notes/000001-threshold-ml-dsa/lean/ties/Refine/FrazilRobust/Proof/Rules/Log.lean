import Refine.FrazilRobust.Proof.Rules.Moves
/-! # The log of events, and what ties it to the memory -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Fits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

open frazil_robust.ahead (Ahead)
variable {M N : Memory} {log E : List Event} {seen seen' : List Bytes}

def Alive (m : Shelf) (y : Ident) : Prop := m.FreeCoin y ∨ m.kitMark y ≠ none ∨ m.attemptMark y ≠ none
theorem alive_back {m m' : Shelf} {y} (h : Wanes m m' y ∧ (m.attemptMark y = none → m'.attemptMark y = none)) (q : Alive m' y) : Alive m y :=
  q.imp h.1.1 (.imp (mt h.1.2.2) (mt h.2))
theorem whole_mem {m : Shelf} {x : Bytes} {h} (hx : x.length = 64) (e : m.held x = some h) : x ∈ wholes m :=
  List.mem_map.2 ⟨h, (held_some e).1, whole hx (held_some e).2⟩
theorem alive_whole {m : Shelf} {y : Ident} (hy : y.1.length = 64) (q : Alive m y) : y.1 ∈ wholes m := by
  cases e : m.held y.1 with
  | none => simp [Alive, attemptMark_eq, kitMark_eq, Shelf.FreeCoin, e] at q
  | some h => exact whole_mem hy e
theorem short_of {m : Shelf} {x : Bytes} (q : x ∈ wholes m) : x.take 8 ∈ names m := by
  obtain ⟨h, a, rfl⟩ := List.mem_map.1 q
  exact List.mem_map.2 ⟨h, a, rfl⟩
theorem went_whole {b v : Bench} (w : Went b v) (n : (bytes v.work.digest.val).take 8 ∉ names b.shelf) (p : (bytes v.work.digest.val).take 8 ∈ names v.shelf) :
    bytes v.work.digest.val ∈ wholes v.shelf := by
  rcases w with ⟨a, -, -⟩ | ⟨h, a, c, -⟩ | ⟨-, -, i, g, -, e, k⟩
  · exact absurd (a ▸ p) n
  · simp [a, wholes, c]
  · rw [e, names_congr (digests_modify (fun h => (k h).1) ..)] at p
    exact absurd p n

/-- What an event asks of the events before it. -/
def Due (before : List Event) : Event → Prop
  | .listed _ items => ∀ early c l late, before = early ++ .listed c l :: late → ∀ x ∈ items, ∀ y ∈ l.zipIdx,
      x.1 = y.1.1 ∨ x.2 = y.1.2 → ∃ i < y.2, .shown c i ∈ late
  | .masked k => ∃ c l, .listed c l ∈ before ∧ k ∈ l.map (·.2)
  | .released c i => ∃ l, .listed c l ∈ before ∧ ∃ x ∈ l[i]?, .masked x.2 ∈ before
  | .shown c i => .released c i ∈ before
  | .clash => True
def New (before : List Event) : Event → Prop
  | .listed c _ => ∀ l, .listed c l ∉ before
  | .shown .. | .clash => True
  | e => e ∉ before
inductive Fine : List Event → Prop
  | nil : Fine []
  | snoc {log e} : Fine log → Due log e → New log e → Fine (log ++ [e])
theorem Fine.due (h : Fine log) {before e after} (q : log = before ++ e :: after) : Due before e := by
  induction h generalizing after with
  | nil => simp at q
  | snoc _ d _ ih =>
    rcases List.eq_nil_or_concat after with rfl | ⟨l, z, rfl⟩
    · obtain ⟨rfl, ⟨⟩⟩ := List.append_inj' q rfl; exact d
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at q
      exact ih (List.append_inj' q rfl).1
theorem Fine.nodup {α : Type} (f : Event → Option α) (hf : ∀ l e a, New l e → f e = some a → ∀ e' ∈ l, f e' ≠ some a) (h : Fine log) :
    (log.filterMap f).Nodup := by
  induction h with
  | nil => exact .nil
  | @snoc l e _ _ n ih =>
    rw [List.filterMap_append]
    cases q : f e with
    | none => simpa [q] using ih
    | some a =>
      simp only [List.filterMap_cons, q, List.filterMap_nil]
      exact List.nodup_append.2 ⟨ih, List.nodup_singleton a, fun b hb c hc z => by
        obtain ⟨e', m, u⟩ := List.mem_filterMap.1 hb
        exact hf l e a n q e' m (by rw [u, z, List.mem_singleton.1 hc])⟩
theorem Fine.listed (h : Fine log) {c i} (q : Event.released c i ∈ log) : ∃ l, Event.listed c l ∈ log := by
  obtain ⟨a, b, e⟩ := List.append_of_mem q
  obtain ⟨l, m, -⟩ := h.due e
  exact ⟨l, e ▸ List.mem_append_left _ m⟩
theorem Fine.kit (h : Fine log) {k} (q : Event.masked k ∈ log) : ∃ c l, Event.listed c l ∈ log ∧ k ∈ l.map (·.2) := by
  obtain ⟨a, b, e⟩ := List.append_of_mem q
  obtain ⟨c, l, m, z⟩ := h.due e
  exact ⟨c, l, e ▸ List.mem_append_left _ m, z⟩
theorem Fine.append (h : Fine log) (n : E.Nodup) (q : ∀ e ∈ E, (∀ c l, e ≠ .listed c l) ∧ Due log e ∧ New log e) : Fine (log ++ E) := by
  induction E using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton E e ih =>
    obtain ⟨n1, -, n2⟩ := List.nodup_append.1 n
    obtain ⟨a, b, c⟩ := q e (by simp)
    have out : e ∉ E := fun z => n2 e z e (by simp) rfl
    rw [← List.append_assoc]
    refine .snoc (ih n1 fun z hz => q z (by simp [hz])) ?_ ?_ <;> cases e
    exacts [absurd rfl (a _ _), have ⟨c, l, u, v⟩ := b; ⟨c, l, List.mem_append_left _ u, v⟩,
      have ⟨l, u, x, v, w⟩ := b; ⟨l, List.mem_append_left _ u, x, v, List.mem_append_left _ w⟩, List.mem_append_left _ b, trivial,
      absurd rfl (a _ _), fun z => (List.mem_append.1 z).elim c out, fun z => (List.mem_append.1 z).elim c out, trivial, trivial]
theorem split_append (hE : ∀ c l, .listed c l ∉ E) {early c l late} (q : log ++ E = early ++ .listed c l :: late) :
    ∃ late', log = early ++ .listed c l :: late' ∧ late = late' ++ E := by
  rcases List.append_eq_append_iff.1 q with ⟨a, -, e⟩ | ⟨a, e1, e2⟩
  · exact absurd (by simp [e]) (hE c l)
  · cases a with
    | nil => exact absurd (by simp [← show _ = E from e2]) (hE c l)
    | cons z a => cases e2; exact ⟨a, e1, rfl⟩

/-- The log names the list, its bodies and its masked kits. -/
def Each (log : List Event) (o : Opened) : Prop := .listed o.coin o.positions ∈ log ∧ (∀ i, .released o.coin i ∈ log ↔ i < o.bodies.length) ∧
  ∀ x ∈ o.positions.take o.tale.masked, .masked x.2 ∈ log
/-- No run in work is for the batch d. -/
def Off (M : Memory) (d : Bytes) : Prop := ∀ A ∈ M.work, Running A → d ≠ bytes A.digest.val
def Gone (m : Shelf) (x : Ident × Ident) : Prop := m.attemptMark x.1 = none ∧ m.kitMark x.2 = none
structure Inv (M : Memory) (seen : List Bytes) (log : List Event) : Prop where
  loose : Loose M
  names : ∀ y : Ident, y.1.length = 64 → Alive M.shelf y → y.1 ∈ seen
  fine : Fine log
  coins : (M.lists.map (·.coin)).Nodup
  each : ∀ o ∈ M.lists, Each log o
  listed : ∀ c l, .listed c l ∈ log → (c.1.length = 64 ∧ c.1 ∈ seen ∧ ¬ M.shelf.FreeCoin c) ∧ Full l ∧
    ∀ y ∈ l, y.1.1 ∈ seen ∧ y.2.1 ∈ seen ∧ Off M y.1.1
  masked : ∀ k, .masked k ∈ log → M.shelf.kitMark k = some .Masked ∨ M.shelf.kitMark k = none
  locked : ∀ early c l late, log = early ++ .listed c l :: late → ∀ y ∈ l.zipIdx,
    (∃ i < y.2, .shown c i ∈ late) ∨ (∃ o ∈ M.lists, ¬ o.held ∧ o.coin = c ∧ o.positions = l) ∨ Gone M.shelf y.1
/-- A move that lists nothing. -/
theorem Inv.move (h : Inv M seen log) (l : Loose N) (hn : ∀ y : Ident, y.1.length = 64 → Alive N.shelf y → y.1 ∈ seen') (hs : ∀ d ∈ seen, d ∈ seen')
    (hw : ∀ y : Ident, y.1.length = 64 → y.1 ∈ seen → Wanes M.shelf N.shelf y ∧ (Off M y.1 → M.shelf.attemptMark y = none → N.shelf.attemptMark y = none))
    (hr : ∀ d : Bytes, d ∈ seen → Off M d → Off N d) (hc : (N.lists.map (·.coin)).Nodup)
    (hE : ∀ c l, .listed c l ∉ E) (fine : Fine (log ++ E)) (he : ∀ o ∈ N.lists, Each (log ++ E) o)
    (hm : ∀ k, .masked k ∈ E → N.shelf.kitMark k = some .Masked)
    (ho : ∀ o ∈ M.lists, ¬ o.held → (∃ o' ∈ N.lists, ¬ o'.held ∧ o'.coin = o.coin ∧ o'.positions = o.positions) ∨ ∀ early late,
      log = early ++ .listed o.coin o.positions :: late → ∀ y ∈ o.positions.zipIdx, (∃ i < y.2, .shown o.coin i ∈ late) ∨ Gone N.shelf y.1) :
    Inv N seen' (log ++ E) := by
  refine ⟨l, hn, fine, hc, he, fun c L q => ?_, fun k q => ?_, fun early c L late q y hy => ?_⟩
  · obtain ⟨⟨a, b, d⟩, f, g⟩ := h.listed c L ((List.mem_append.1 q).resolve_right (hE c L))
    exact ⟨⟨a, hs _ b, d ∘ (hw c a b).1.1⟩, f, fun y hy => ⟨hs _ (g y hy).1, hs _ (g y hy).2.1, hr _ (g y hy).1 (g y hy).2.2⟩⟩
  · rcases List.mem_append.1 q with q | q
    · obtain ⟨c, L, a, b⟩ := h.fine.kit q
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 b
      obtain ⟨-, f, g⟩ := h.listed c L a
      have w := (hw _ (f y hy).2 (g y hy).2.1).1
      exact (h.masked _ q).elim w.2.1 fun z => .inr (w.2.2 z)
    · exact .inl (hm k q)
  · obtain ⟨late', e, rfl⟩ := split_append hE q
    have more : (∃ i < y.2, Event.shown c i ∈ late') → ∃ i < y.2, Event.shown c i ∈ late' ++ E := fun ⟨i, a, b⟩ => ⟨i, a, List.mem_append_left _ b⟩
    rcases h.locked early c L late' e y hy with a | ⟨o, a, b, rfl, rfl⟩ | a
    · exact .inl (more a)
    · exact (ho o a b).elim (.inr ∘ .inl) fun z => (z early late' e y hy).imp more .inr
    · obtain ⟨-, f, g⟩ := h.listed c L (by simp [e])
      have p := List.fst_mem_of_mem_zipIdx hy
      exact .inr (.inr ⟨(hw _ (f _ p).1 (g _ p).1).2 (g _ p).2.2 a.1, (hw _ (f _ p).2 (g _ p).2.1).1.2.2 a.2⟩)
/-- A move with no event, under the names seen so far. -/
theorem Inv.quiet (h : Inv M seen log) (l : Loose N) (hn : (Refine.FrazilRobust.names N.shelf).Sublist (Refine.FrazilRobust.names M.shelf))
    (hw : Fades M.shelf N.shelf) (hr : ∀ d, Off M d → Off N d) (hc : (N.lists.map (·.coin)).Sublist (M.lists.map (·.coin))) (he : ∀ o ∈ N.lists, Each log o)
    (ho : ∀ o ∈ M.lists, ¬ o.held → (∃ o' ∈ N.lists, ¬ o'.held ∧ o'.coin = o.coin ∧ o'.positions = o.positions) ∨ ∀ early late,
      log = early ++ .listed o.coin o.positions :: late → ∀ y ∈ o.positions.zipIdx, (∃ i < y.2, .shown o.coin i ∈ late) ∨ Gone N.shelf y.1) :
    Inv N seen log := by
  simpa using h.move (E := []) l (fun y a q => h.names y a (alive_back (hw y a) q)) (fun _ => id) (fun y a _ => ⟨(hw y a).1, fun _ => (hw y a).2⟩) (fun d _ => hr d)
    (h.coins.sublist hc) (by simp) (by simpa using h.fine) (by simpa using he) (by simp) ho
theorem stay {o : Opened} (a : o ∈ N.lists) (b : ¬ o.held) {P} : (∃ o' ∈ N.lists, ¬ o'.held ∧ o'.coin = o.coin ∧ o'.positions = o.positions) ∨ P :=
  .inl ⟨o, a, b, rfl, rfl⟩
theorem coins_set {L : List Opened} {i o o'} (e : L[i]? = some o) (c : o'.coin = o.coin) : (L.set i o').map (·.coin) = L.map (·.coin) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
  rw [List.map_set, c, ← List.map_set, List.set_getElem_self]
theorem mem_set_of {α : Type} {L : List α} {i j : ℕ} {a x} (e : L[j]? = some a) (n : j ≠ i) : a ∈ L.set i x :=
  List.mem_of_getElem? (by rwa [List.getElem?_set_ne n.symm])
theorem Inv.close (h : Inv M seen log) {i o} (e : M.lists[i]? = some o) (keep)
    (hk : ∀ a ∈ keep, ∀ early l late, log = early ++ .listed o.coin l :: late → ∃ n < a, .shown o.coin n ∈ late) : Inv (M.close i keep) seen log := by
  obtain ⟨a, -, c⟩ := close_facts h.loose e keep
  have m := List.mem_of_getElem? e
  refine h.quiet (h.loose.close i keep) a.1 c (by rewrite [close_eq e]; exact fun _ => id) (by rw [close_eq e]; exact (coins_set (o' := o.shut) e rfl).symm ▸ .refl _) (fun z hz => ?_) fun z hz q => ?_
  · rw [close_eq e] at hz
    exact (List.mem_or_eq_of_mem_set hz).elim (h.each z) fun q => q ▸ h.each o m
  · obtain ⟨j, ej⟩ := List.getElem?_of_mem hz
    by_cases n : j = i
    · cases (n ▸ ej).symm.trans e
      refine .inr fun early late u y hy => ?_
      by_cases d : ∃ a ∈ keep, a ≤ y.2
      · obtain ⟨a, b, d⟩ := d
        obtain ⟨n, v, w⟩ := hk a b early _ late u
        exact .inl ⟨n, by omega, w⟩
      · obtain ⟨⟨-, f⟩, g⟩ := h.loose.lists.2 _ m
        have s := (still_sweep ((left_facts f (g q).2 keep).1.nodup h.loose.nodup)).2.1
        have p := f _ (List.fst_mem_of_mem_zipIdx hy)
        obtain ⟨u, v⟩ := left_spent f keep hy d M.shelf
        rw [close_eq e, if_neg q]
        exact .inr ⟨(s _ p.1).2 u, (s _ p.2).1.2.2 v⟩
    · exact stay (by rw [close_eq e]; exact mem_set_of ej n) q
theorem Inv.shut (h : Inv M seen log) (i) : Inv (M.close i none) seen log := by
  cases e : M.lists[i]? with
  | none => rwa [close_none e]
  | some o => exact h.close e none nofun
theorem Inv.shown (h : Inv M seen log) {o n} (m : o ∈ M.lists) (q : n < o.bodies.length) : Inv M seen (log ++ [.shown o.coin n]) :=
  h.move h.loose h.names (fun _ => id) (fun y _ _ => ⟨.refl _ y, fun _ => id⟩) (fun _ _ => id) h.coins (by simp)
    (h.fine.snoc (((h.each o m).2.1 n).2 q) trivial) (fun z hz => by simpa [Each] using h.each z hz) (by simp) fun _ a b => stay a b

variable [X : Ext] {aes : Cipher}
theorem Inv.calm (hX : Sound aes) (c : Calm aes M N) (h : Inv M seen log) : Inv N seen log := by
  induction c with
  | refl => exact h
  | trans _ _ a b => exact b (a h)
  | fields M _ _ _ _ _ s c =>
    have l := h.loose.signer s c
    exact ⟨⟨l.holder, l.work, l.lists, l.apart⟩, h.names, h.fine, h.coins, h.each, h.listed, h.masked, h.locked⟩
  | close M i => exact h.shut i
  | spend M short kind hk =>
    exact spend_ind hk (Inv · seen log) (fun _ q => q.loose) (fun _ i q => q.shut i)
      (fun _ _ q l t f => q.quiet l t.1 f (fun _ => id) (.refl _) q.each fun _ a b => stay a b) h
  | abandon M =>
    have s := abandon_still h.loose
    exact h.quiet h.loose.abandon s.1.1 s.2.1 (fun _ _ _ e => nomatch e) (.refl _) h.each fun _ a b => stay a b
  | discard M =>
    exact h.quiet h.loose.discard (List.nil_sublist _) (fun y _ => ⟨⟨fun ⟨_, e, _⟩ => (nomatch e), fun _ => .inr rfl, fun _ => rfl⟩, fun _ => rfl⟩)
      (fun _ _ _ e => nomatch e) (List.nil_sublist _) (fun _ e => nomatch e) fun _ _ _ => .inr fun _ _ _ _ _ => .inr ⟨rfl, rfl⟩
  | sub M L s a => exact h.quiet (h.loose.sub s) (.refl _) (.refl _) (fun _ => id) (s.map _) (fun o q => h.each o (s.subset q)) fun o b c => stay (a o b c) c
  | touch M i o o' e t =>
    have m := List.mem_of_getElem? e
    have s : o'.coin = o.coin ∧ o'.positions = o.positions ∧ o'.held = o.held ∧ o'.picks = o.picks ∧ o'.tale = o.tale := by rw [t.1]; simp
    have len : o'.bodies.length = o.bodies.length := by simpa using congrArg List.length t.2.1
    refine h.quiet (h.loose.set e ⟨s.1, s.2.1, s.2.2.1.trans⟩ (.refl _) (.refl _) fun q => ?_) (.refl _) (.refl _) (fun _ => id) ((coins_set e s.1).symm ▸ .refl _)
      (fun z hz => (List.mem_or_eq_of_mem_set hz).elim (h.each z) fun q => q ▸ by simpa only [Each, s, len] using h.each o m) fun z hz q => ?_
    · have g := (h.loose.lists.2 o m).2 (s.2.2.1 ▸ q)
      exact ⟨t.2.2 (s.2.2.1 ▸ q) _ _ g.1, by simpa only [Owns, s] using g.2⟩
    · obtain ⟨j, ej⟩ := List.getElem?_of_mem hz
      by_cases n : j = i
      · cases (n ▸ ej).symm.trans e
        exact .inl ⟨o', List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1), s.2.2.1 ▸ q, s.1, s.2.1⟩
      · exact stay (mem_set_of ej n) q
  | join M A f n =>
    exact h.quiet ⟨h.loose.holder, fun _ e => by cases e; exact f hX h.loose, h.loose.lists, h.loose.apart⟩ (.refl _) (.refl _)
      (fun _ _ _ e r => by cases e; exact absurd r n) (.refl _) h.each fun _ a b => stay a b
  | bench M A t e f hh s r =>
    obtain ⟨a, b, c⟩ := s h.loose.nodup
    exact h.quiet (h.loose.bench (f hX h.loose) hh c) a b (fun _ q _ z u => by cases z; exact (r u).2 ▸ q A e (r u).1) (.refl _) h.each fun _ a b => stay a b

end Refine.FrazilRobust.Proof.Fits
