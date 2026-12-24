import Ogive.Proof.Shared.Marks
/-! # Marks along runs: what never comes back -/
noncomputable section
namespace Ogive.Keeper
open Classical Function Common
variable {f : Form} {Γ : Setting} {X Y : Type} (k : Keeper f Γ X Y) (x : Hash × ℕ)
/-- The counter has passed the index, so no Commit covers it again. -/
def Past (pid : Hash) (a : ℕ) : Prop := ¬ k.Ahead (pid, a)
/-- The block at x is not committed and never will be, so Open is refused on it. -/
def Left : Prop := ¬ k.Ahead x ∧ ∀ K, k.blocks x ≠ some (.committed K)
/-- No block stands at x, and none will. -/
def Gone : Prop := ¬ k.Ahead x ∧ k.blocks x = none
/-- All free and held records meet Q. -/
def Recorded (Q : Attempt → Prop) : Prop := (∀ x y, k.free x = some y → Q y) ∧ ∀ d n y, k.Holds d n y → Q y
/-- The attempt is spent, or stands at the first place of a list. -/
def First : Prop := k.Spent x ∨ ∃ d, k.Held x d 0
/-- A close keeps the first place back. -/
def Usual (_ : Keeper f Γ X Y) (m : Act f Γ X Y) : Prop := ∀ d l c, m = .close d l c → 1 ≤ c
variable {k x} {k' : Keeper f Γ X Y} {m : Act f Γ X Y} {A : Keeper f Γ X Y → Act f Γ X Y → Prop} {pid : Hash} {a K : ℕ} {P : Pool f Γ X}
theorem Past.act (h : k.Past pid a) (o : m.Ok k) : (k.act m).Past pid a := fun c => h (ahead_act o c)
/-- A Commit covers only indices that lie ahead, and they are past afterwards. -/
theorem commit_ahead (o : (Act.commit pid P a K).Ok k) {j : ℕ} (l : a ≤ j) : k.Ahead (pid, j) := .inr ⟨P, o.1, o.2.2.2.trans l⟩
theorem past_setPool (s : pid ∈ k.seen) {n j : ℕ} (l : j < n) : (k.setPool pid { P with next := n }).Past pid j := by
  rintro (c | ⟨P', p, c⟩)
  · dsimp only [setPool] at c; exact c s
  · simp only [setPool, update_self] at p; cases p; exact absurd c (not_le.2 l)
theorem commit_past (s : k.Sound) (o : (Act.commit pid P a K).Ok k) {j : ℕ} (l : j < a + K) : (k.act (.commit pid P a K)).Past pid j :=
  fun c => past_setPool (P := P) (s.seen _ _ o.1) l (by simpa only [Ahead, act, setBlock] using c)
theorem advance_past (s : k.Sound) {n j : ℕ} (o : (Act.advance pid P n).Ok k) (l : j < n) : (k.act (.advance pid P n)).Past pid j :=
  past_setPool (s.seen _ _ o.1) l
theorem Sound.past (s : k.Sound) {b : Block f Γ} (h : k.blocks x = some b) : ¬ k.Ahead x :=
  s.not_ahead ⟨x.2, b, h, le_rfl, by have := (s.block x b h).1; omega⟩
theorem Left.act (h : k.Left x) (o : m.Ok k) : (k.act m).Left x := by
  refine ⟨fun c => h.1 (ahead_act o c), fun K e => ?_⟩
  rcases blocks_act o e with e₀ | ⟨_, _, _, _, -, -, c⟩ | ⟨P, K, rfl, -⟩
  · exact h.2 K e₀
  · cases c
  · exact h.1 (commit_ahead o le_rfl)
theorem Gone.act (h : k.Gone x) (o : m.Ok k) : (k.act m).Gone x := by
  refine ⟨fun c => h.1 (ahead_act o c), Option.eq_none_iff_forall_ne_some.2 fun b e => ?_⟩
  rcases blocks_act o e with e₀ | ⟨_, _, _, _, -, e₀, -⟩ | ⟨P, K, rfl, -⟩
  · rw [h.2] at e₀; cases e₀
  · rw [h.2] at e₀; cases e₀
  · exact h.1 (commit_ahead o le_rfl)
theorem Gone.left (h : k.Gone x) : k.Left x := ⟨h.1, fun _ e => by rw [h.2] at e; cases e⟩
theorem open_left (s : k.Sound) {cm sum ct} (o : (Act.open x K cm sum ct).Ok k) : (k.act (.open x K cm sum ct)).Left x :=
  ⟨fun c => s.past o (ahead_act o c), fun _ e => by simp only [act, setBlock, update_self] at e; cases e⟩
theorem take_gone (s : k.Sound) {l} (o : (Act.take x l).Ok k) : (k.act (.take x l)).Gone x := by
  obtain ⟨K, cm, sum, ct, P, e, -⟩ := id o
  exact ⟨fun c => s.past e (ahead_act o c), by simp only [act, setBlock, release, update_self]⟩
theorem clear_gone (h : ¬ k.Ahead x) : (k.act (.clear x)).Gone x :=
  ⟨fun c => h (ahead_act (m := .clear x) trivial c), by simp only [act, setBlock, update_self]⟩
/-- An opened block stays as it is, or is gone. -/
theorem opened_act (s : k.Sound) (o : m.Ok k) {cm sum ct} (h : k.blocks x = some (.opened K cm sum ct)) :
    (k.act m).blocks x = some (.opened K cm sum ct) ∨ (k.act m).Gone x := by
  cases e : (k.act m).blocks x with
  | none => exact .inr ⟨fun c => s.past h (ahead_act o c), e⟩
  | some b =>
    rcases blocks_act o e with e₀ | ⟨_, _, _, _, -, e₀, -⟩ | ⟨P, K, rfl, -⟩
    · exact .inl (e₀.symm.trans h)
    · rw [h] at e₀; cases e₀
    · exact (s.past h (commit_ahead o le_rfl)).elim
theorem Recorded.empty (Q : Attempt → Prop) : (empty : Keeper f Γ X Y).Recorded Q := ⟨fun _ _ h => (nomatch h), fun _ _ _ ⟨_, h, _⟩ => nomatch h⟩
theorem Recorded.mono {Q Q' : Attempt → Prop} (h : k.Recorded Q) (i : ∀ y, Q y → Q' y) : k.Recorded Q' :=
  ⟨fun x y e => i y (h.1 x y e), fun d n y e => i y (h.2 d n y e)⟩
theorem Recorded.mem {Q : Attempt → Prop} (h : k.Recorded Q) {d l y} (e : k.lists d = some l) (i : y ∈ l.places) : Q y :=
  let ⟨n, p⟩ := List.mem_iff_getElem?.1 i; h.2 d n y ⟨l, e, p⟩
theorem Recorded.act {Q : Attempt → Prop} (h : k.Recorded Q) (o : m.Ok k) (t : ∀ x l, m = .take x l → ∀ y ∈ l, Q y) : (k.act m).Recorded Q := by
  refine ⟨fun x y e => ?_, fun d n y e => ?_⟩
  · rcases free_from o e with e₀ | ⟨a, l, c, i, -⟩ | ⟨d, l, c, n, -, -, e₀, -⟩
    exacts [h.1 x y e₀, t _ l c y i, h.2 d n y e₀]
  · rcases holds_act o e with e₀ | ⟨_, _, -, -, z, -, e₀⟩
    exacts [h.2 d n y e₀, h.1 z y e₀]
theorem First.act (h : k.First x) (s : k.Sound) (o : m.Ok k) (u : Usual k m) : (k.act m).First x := by
  rcases h with h | ⟨d, h⟩
  · exact .inl (h.act s o)
  · rcases h.act s o with h | h | ⟨l, c, e, z⟩
    exacts [.inr ⟨d, h⟩, .inl h, absurd ((u d l c e).trans z) (by omega)]
theorem First.not_free (h : k.First x) (s : k.Sound) : k.free x = none := h.elim (·.free) fun ⟨d, h⟩ => (s.held x d 0 h).2.2.1
/-- A List holds the attempts that it names, in order. -/
theorem list_held (s : k.Sound) {d places l n} (o : (Act.list d places l).Ok k) (p : places[n]? = some x) : (k.act (.list d places l)).Held x d n := by
  have c := forall₂_of_mapM o.2.1
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 p
  have h' : n < l.places.length := c.length_eq ▸ h
  exact ⟨l.places[n], ⟨l, by simp only [act, setList, update_self], List.getElem?_eq_getElem h'⟩, (s.free _ _ (c.get h h')).1⟩
theorem list_keys (s : k.Sound) {places : List (Hash × ℕ)} {l : List Attempt} (h : places.mapM k.free = some l) : l.map Attempt.key = places := by
  have c := forall₂_of_mapM h
  clear h
  induction c with
  | nil => rfl
  | cons e _ ih => rw [List.map_cons, ih, (s.free _ _ e).1]
/-- A List names only free attempts. -/
theorem list_free {d places l} (o : (Act.list d places l).Ok k) (i : x ∈ places) : ∃ y ∈ l.places, k.free x = some y := by
  have c := forall₂_of_mapM o.2.1
  obtain ⟨n, h, rfl⟩ := List.getElem_of_mem i
  exact ⟨l.places[n]'(c.length_eq ▸ h), List.getElem_mem _, c.get h (c.length_eq ▸ h)⟩

/-! ## Runs -/
theorem Sound.acts (s : k.Sound) (h : Acts A k k') : k'.Sound := h.keeps (fun _ _ s o _ => s.act o) s
theorem Sound.op (s : k.Sound) (h : k.Op k') : k'.Sound := s.acts h.ops
/-- A property that each act keeps on sound keepers. -/
theorem Acts.keeps' {I : Keeper f Γ X Y → Prop} (h : Acts A k k') (s : k.Sound)
    (step : ∀ k m, k.Sound → I k → m.Ok k → A k m → I (k.act m)) (i : I k) : I k' :=
  (h.keeps (I := fun k => k.Sound ∧ I k) (fun k m s o a => ⟨s.1.act o, step k m s.1 s.2 o a⟩) ⟨s, i⟩).2
theorem Spent.acts (i : k.Spent x) (s : k.Sound) (h : Acts A k k') : k'.Spent x := h.keeps' (I := (·.Spent x)) s (fun _ _ s i o _ => i.act s o) i
theorem Past.acts (i : k.Past pid a) (h : Acts A k k') : k'.Past pid a := h.keeps (I := (·.Past pid a)) (fun _ _ i o _ => i.act o) i
theorem Left.acts (i : k.Left x) (h : Acts A k k') : k'.Left x := h.keeps (I := (·.Left x)) (fun _ _ i o _ => i.act o) i
theorem Gone.acts (i : k.Gone x) (h : Acts A k k') : k'.Gone x := h.keeps (I := (·.Gone x)) (fun _ _ i o _ => i.act o) i
theorem First.acts (i : k.First x) (s : k.Sound) (h : Acts Usual k k') : k'.First x :=
  h.keeps' (I := (·.First x)) s (fun _ _ s i o u => i.act s o u) i
theorem Recorded.acts {Q : Attempt → Prop} (i : k.Recorded Q) (h : Acts A k k') (t : ∀ k x l, A k (.take x l) → ∀ y ∈ l, Q y) : k'.Recorded Q :=
  h.keeps (I := (·.Recorded Q)) (fun k _ i o a => i.act o fun x l e => t k x l (e ▸ a)) i
theorem seen_acts (i : pid ∈ k.seen) (h : Acts A k k') : pid ∈ k'.seen := h.keeps (I := fun k => pid ∈ k.seen) (fun _ _ i _ _ => seen_act i) i
theorem Pool.Later.trans {P P' P'' : Pool f Γ X} (h : P.Later P') (h' : P'.Later P'') : P.Later P'' :=
  ⟨h'.S.trans h.S, h'.p.trans h.p, h'.toss.trans h.toss, h'.J.trans h.J, h.next.trans h'.next⟩
/-- A name is kept once: a pool of a seen name is the old one, or none. -/
theorem pools_acts (h : Acts A k k') (i : pid ∈ k.seen) {P' : Pool f Γ X} (p : k'.pools pid = some P') : ∃ P, k.pools pid = some P ∧ P.Later P' := by
  induction h generalizing P' with
  | refl => exact ⟨P', p, .refl _⟩
  | step m r o _ ih =>
    rcases pools_act o p with ⟨Q, q, c⟩ | ⟨-, c⟩
    · obtain ⟨P, p₀, c₀⟩ := ih q; exact ⟨P, p₀, Pool.Later.trans c₀ c⟩
    · exact (c (seen_acts i r)).elim
/-- A held record stays held or is spent along a run in which each close of its list cuts after its place. -/
theorem Holds.acts {d n y} (i : k.Holds d n y) (s : k.Sound) (h : Acts A k k') (t : ∀ k l c, A k (.close d l c) → n < c) :
    k'.Holds d n y ∨ k'.Spent y.key :=
  h.keeps' (I := fun k => k.Holds d n y ∨ k.Spent y.key) s (fun k m s i o a => by
    rcases i with i | i
    · rcases i.act s o with j | j | ⟨l, c, rfl, z⟩
      exacts [.inl j, .inr j, absurd (t k l c a) (not_lt.2 z)]
    · exact .inr (i.act s o)) (.inl i)
end Ogive.Keeper
