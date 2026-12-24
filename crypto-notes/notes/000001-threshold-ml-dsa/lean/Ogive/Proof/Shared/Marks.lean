import Ogive.Proof.Shared.MarksBase
/-! # Marks: an attempt is ahead, in a block, free, held by one list at one place, or spent -/
noncomputable section
namespace Ogive.Keeper
open Classical Function Common
variable {f : Form} {Γ : Setting} {X Y : Type} (k : Keeper f Γ X Y) (x : Hash × ℕ)
/-- No Commit has reached the attempt. -/
def Ahead : Prop := x.1 ∉ k.seen ∨ ∃ P, k.pools x.1 = some P ∧ P.next ≤ x.2
/-- The attempt lies in a block that stands. -/
def InBlock : Prop := ∃ a b, k.blocks (x.1, a) = some b ∧ a ≤ x.2 ∧ x.2 < a + b.size
/-- The list d holds the record y at the place n. -/
def Holds (d : Hash) (n : ℕ) (y : Attempt) : Prop := ∃ l, k.lists d = some l ∧ l.places[n]? = some y
def Held (d : Hash) (n : ℕ) : Prop := ∃ y, k.Holds d n y ∧ y.key = x
structure Spent : Prop where (ahead : ¬ k.Ahead x) (block : ¬ k.InBlock x) (free : k.free x = none) (held : ∀ d n, ¬ k.Held x d n)
structure Sound : Prop where
  seen : ∀ pid P, k.pools pid = some P → pid ∈ k.seen
  block : ∀ x b, k.blocks x = some b → 1 ≤ b.size ∧ b.size ≤ 64 ∧ ∃ P, k.pools x.1 = some P ∧ x.2 + b.size ≤ P.next
  apart : ∀ pid a b a' b', k.blocks (pid, a) = some b → k.blocks (pid, a') = some b' → a ≤ a' → a' < a + b.size → a = a'
  free : ∀ x y, k.free x = some y → y.key = x ∧ ¬ k.Ahead x ∧ ¬ k.InBlock x ∧ (k.pools x.1).isSome
  held : ∀ x d n, k.Held x d n → ¬ k.Ahead x ∧ ¬ k.InBlock x ∧ k.free x = none ∧ (k.pools x.1).isSome
  once : ∀ x d n d' n', k.Held x d n → k.Held x d' n' → d = d' ∧ n = n'
  list : ∀ d l, k.lists d = some l → 1 ≤ l.places.length ∧ l.places.length ≤ 64 ∧ (k.pools l.pid).isSome
variable {k x} {k' : Keeper f Γ X Y} {m : Act f Γ X Y} {d : Hash} {n : ℕ} {y : Attempt}
theorem Sound.empty : (empty : Keeper f Γ X Y).Sound :=
  ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h), fun _ _ h => (nomatch h),
    fun _ _ _ ⟨_, ⟨_, h, _⟩, _⟩ => (nomatch h), fun _ _ _ _ _ ⟨_, ⟨_, h, _⟩, _⟩ => (nomatch h), fun _ _ h => (nomatch h)⟩
theorem Sound.not_ahead (s : k.Sound) (h : k.InBlock x) : ¬ k.Ahead x := by
  obtain ⟨a, b, e, -, l⟩ := h
  obtain ⟨-, -, P, p, l'⟩ := s.block _ b e
  rintro (c | ⟨P', p', c⟩)
  · exact c (s.seen _ P p)
  · rw [p] at p'; cases p'; dsimp only at l'; omega
/-- Two blocks that hold one attempt are one. -/
theorem Sound.block_eq (s : k.Sound) {pid : Hash} {a a' j : ℕ} {b b' : Block f Γ} (h : k.blocks (pid, a) = some b) (h' : k.blocks (pid, a') = some b')
    (l : a ≤ j ∧ j < a + b.size) (l' : a' ≤ j ∧ j < a' + b'.size) : a = a' := by
  rcases le_total a a' with c | c
  · exact s.apart pid a b a' b' h h' c (by omega)
  · exact (s.apart pid a' b' a b h' h c (by omega)).symm

/-! ## One act -/
theorem ahead_act (o : m.Ok k) (h : (k.act m).Ahead x) : k.Ahead x := by
  rcases h with h | ⟨P', p, l⟩
  · exact .inl fun c => h (seen_act c)
  · rcases pools_act o p with ⟨P, p, c⟩ | ⟨-, c⟩
    · exact .inr ⟨P, p, c.next.trans l⟩
    · exact .inl c
theorem inBlock_act (o : m.Ok k) (h : (k.act m).InBlock x) :
    k.InBlock x ∨ k.Ahead x ∧ ∃ P a K, m = .commit x.1 P a K ∧ a ≤ x.2 ∧ x.2 < a + K := by
  obtain ⟨a, b, e, l, l'⟩ := h
  rcases blocks_act o e with e₀ | ⟨K, cm, sum, ct, -, e₀, rfl⟩ | ⟨P, K, rfl, rfl⟩
  · exact .inl ⟨a, b, e₀, l, l'⟩
  · exact .inl ⟨a, _, e₀, l, l'⟩
  · exact .inr ⟨.inr ⟨P, o.1, o.2.2.2.trans l⟩, P, a, K, rfl, l, l'⟩
theorem holds_act (o : m.Ok k) (h : (k.act m).Holds d n y) :
    k.Holds d n y ∨ ∃ places l, m = .list d places l ∧ l.places[n]? = some y ∧ ∃ z, places[n]? = some z ∧ k.free z = some y := by
  obtain ⟨l', e, p⟩ := h
  rcases lists_act o e with ⟨l, e, c⟩ | ⟨places, rfl⟩
  · exact .inl ⟨l, e, c.places ▸ p⟩
  · have c := forall₂_of_mapM o.2.1
    obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 p
    have h' : n < places.length := c.length_eq ▸ h
    exact .inr ⟨places, l', rfl, p, places[n], List.getElem?_eq_getElem h', c.get h' h⟩
/-- A record becomes free by a take of its block, or by a close of a list that holds it at or after the cut. -/
theorem free_from (o : m.Ok k) (h : (k.act m).free x = some y) : k.free x = some y ∨
    (∃ a l, m = .take (x.1, a) l ∧ y ∈ l ∧ y.key = x ∧ k.InBlock x) ∨ ∃ d l c n, m = .close d l c ∧ c ≤ n ∧ k.Holds d n y ∧ y.key = x := by
  rcases free_act h with h₀ | ⟨b, l, rfl, h₀, rfl⟩ | ⟨d, l, c, rfl, h₀, e⟩
  · exact .inl h₀
  · obtain ⟨K, cm, sum, ct, P, e, -, c⟩ := o
    obtain ⟨c₁, c₂, c₃, -⟩ := c y h₀
    obtain ⟨pid, a⟩ := b; cases c₁
    exact .inr (.inl ⟨a, l, rfl, h₀, rfl, a, _, e, c₂, c₃⟩)
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h₀
    rw [List.getElem?_drop] at hi
    exact .inr (.inr ⟨d, l, c, c + i, rfl, Nat.le_add_right .., ⟨l, o, hi⟩, e⟩)
theorem held_act (s : k.Sound) (o : m.Ok k) (h : (k.act m).Held x d n) :
    k.Held x d n ∨ ∃ places l y, m = .list d places l ∧ places[n]? = some x ∧ k.free x = some y := by
  obtain ⟨y, h, rfl⟩ := h
  rcases holds_act o h with h | ⟨places, l, rfl, -, z, p, e⟩
  · exact .inl ⟨y, h, rfl⟩
  · cases (s.free z y e).1; exact .inr ⟨places, l, y, rfl, p, e⟩
theorem Spent.act (h : k.Spent x) (s : k.Sound) (o : m.Ok k) : (k.act m).Spent x := by
  refine ⟨fun c => h.ahead (ahead_act o c), fun c => (inBlock_act o c).elim h.block fun c => h.ahead c.1, ?_, fun d n c => ?_⟩
  · refine Option.eq_none_iff_forall_ne_some.2 fun y e => ?_
    rcases free_from o e with e | ⟨a, l, -, -, -, c⟩ | ⟨d, l, c, n, -, -, e, e'⟩
    · rw [h.free] at e; cases e
    · exact h.block c
    · exact h.held d n ⟨y, e, e'⟩
  · rcases held_act s o c with c | ⟨_, _, y, -, -, e⟩
    · exact h.held d n c
    · rw [h.free] at e; cases e
theorem drop_gone (pid : Hash) : (∀ a, (k.act (.drop pid)).blocks (pid, a) = none) ∧ (∀ j, (k.act (.drop pid)).free (pid, j) = none) ∧
    ∀ d l, (k.act (.drop pid)).lists d = some l → l.pid ≠ pid ∧ ∀ y ∈ l.places, y.pid ≠ pid :=
  ⟨fun _ => by simp only [act, drop, if_true], fun _ => by simp only [act, drop, if_true],
    fun _ _ h => by simpa using (Option.filter_eq_some_iff.1 h).2⟩
theorem Sound.pool (s : k.Sound) (o : m.Ok k) {pid : Hash} (h : (k.pools pid).isSome) : ((k.act m).pools pid).isSome ∨ m = .drop pid := by
  obtain ⟨P, p⟩ := Option.isSome_iff_exists.1 h
  exact (act_pools o (s.seen _ P p) p).imp_left fun ⟨P', p', _⟩ => by rw [p']; rfl
theorem Sound.act (s : k.Sound) (o : m.Ok k) : (k.act m).Sound := by
  have far {x} (a : ¬ k.Ahead x) (b : ¬ k.InBlock x) : ¬ (k.act m).Ahead x ∧ ¬ (k.act m).InBlock x :=
    ⟨fun c => a (ahead_act o c), fun c => (inBlock_act o c).elim b fun c => a c.1⟩
  have old {x b} (e : (k.act m).blocks x = some b) : (∃ b', k.blocks x = some b' ∧ b'.size = b.size) ∨ ∃ P K, m = .commit x.1 P x.2 K ∧ b = .committed K := by
    rcases blocks_act o e with e₀ | ⟨K, cm, sum, ct, -, e₀, rfl⟩ | e₀
    exacts [.inl ⟨b, e₀, rfl⟩, .inl ⟨_, e₀, rfl⟩, .inr e₀]
  refine ⟨fun pid P' p => ?_, fun x b e => ?_, fun pid a b a' b' e e' l l' => ?_, fun x y e => ?_, fun x d n h => ?_, fun x d n d' n' h h' => ?_,
    fun d l e => ?_⟩
  · rcases pools_act o p with ⟨P, p, -⟩ | ⟨rfl, c⟩
    · exact seen_act (s.seen pid P p)
    · simp only [Keeper.act, keep, if_neg c, List.mem_cons_self]
  · rcases old e with ⟨b', e', c⟩ | ⟨P, K, rfl, rfl⟩
    · obtain ⟨h₁, h₂, P, p, l⟩ := s.block x b' e'
      rcases act_pools o (s.seen _ P p) p with ⟨P', p', c'⟩ | rfl
      · exact c ▸ ⟨h₁, h₂, P', p', l.trans c'.next⟩
      · rw [(drop_gone x.1).1 x.2] at e; cases e
    · exact ⟨o.2.1, o.2.2.1, { P with next := x.2 + K }, by simp only [Keeper.act, setBlock, setPool, update_self], le_rfl⟩
  · rcases old e with ⟨c, h, z⟩ | ⟨P, K, rfl, rfl⟩ <;> rcases old e' with ⟨c', h', z'⟩ | ⟨P', K', z', rfl⟩
    · exact s.apart pid a c a' c' h h' l (z ▸ l')
    · subst z'
      obtain ⟨-, -, Q, p, u⟩ := s.block _ c h
      have := o.2.2.2; rw [o.1] at p; cases p; dsimp only at u this; omega
    · obtain ⟨u', -, Q, p, u⟩ := s.block _ c' h'
      have := o.2.2.2; rw [o.1] at p; cases p; dsimp only at u this; omega
    · cases z'; rfl
  · have kept (h : (k.pools x.1).isSome) : ((k.act m).pools x.1).isSome :=
      (s.pool o h).resolve_right fun c => by subst c; rw [(drop_gone x.1).2.1 x.2] at e; cases e
    rcases free_from o e with h | ⟨a, l, rfl, h, c, i⟩ | ⟨d, l, c, n, rfl, -, h, c'⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := s.free x y h
      exact ⟨h₁, (far h₂ h₃).1, (far h₂ h₃).2, kept h₄⟩
    · refine ⟨c, fun u => s.not_ahead i (ahead_act o u), fun ⟨a', b', e', u⟩ => ?_, ?_⟩
      · obtain ⟨K, cm, sum, ct, P, b, -, v⟩ := o
        have w := v y h; subst c
        simp only [Keeper.act, setBlock, release, update_apply] at e'; split_ifs at e' with z
        exact z (congrArg _ (s.block_eq e' b u ⟨w.2.1, w.2.2.1⟩))
      · obtain ⟨K, cm, sum, ct, P, -, p, -⟩ := id o
        exact kept (by rw [p]; rfl)
    · obtain ⟨h₁, h₂, -, h₄⟩ := s.held x d n ⟨y, h, c'⟩
      exact ⟨c', (far h₁ h₂).1, (far h₁ h₂).2, kept h₄⟩
  · have kept (p : (k.pools x.1).isSome) : ((k.act m).pools x.1).isSome := (s.pool o p).resolve_right fun c => by
      subst c; obtain ⟨y, ⟨l, e, p₀⟩, rfl⟩ := h
      exact ((drop_gone _).2.2 d l e).2 y (List.mem_of_getElem? p₀) rfl
    rcases held_act s o h with u | ⟨places, l, y, rfl, p, e⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := s.held x d n u
      refine ⟨(far h₁ h₂).1, (far h₁ h₂).2, Option.eq_none_iff_forall_ne_some.2 fun y e => ?_, kept h₄⟩
      rcases free_from o e with e | ⟨a, l, -, -, -, c⟩ | ⟨d', l, c, n', rfl, -, e, e'⟩
      · rw [h₃] at e; cases e
      · exact h₂ c
      · cases (s.once x d n d' n' u ⟨y, e, e'⟩).1
        obtain ⟨_, ⟨_, h, -⟩, -⟩ := h
        simp only [Keeper.act, setList, release, update_self] at h; cases h
    · obtain ⟨-, h₂, h₃, h₄⟩ := s.free x y e
      exact ⟨(far h₂ h₃).1, (far h₂ h₃).2, by simp only [Keeper.act, if_pos (List.mem_of_getElem? p)], kept h₄⟩
  · rcases held_act s o h with u | ⟨places, l, y, rfl, p, e⟩ <;> rcases held_act s o h' with u' | ⟨places', l', y', z, p', e'⟩
    · exact s.once x d n d' n' u u'
    · rw [(s.held x d n u).2.2.1] at e'; cases e'
    · rw [(s.held x d' n' u').2.2.1] at e; cases e
    · cases z
      obtain ⟨a, a'⟩ := List.getElem?_eq_some_iff.1 p
      obtain ⟨b, b'⟩ := List.getElem?_eq_some_iff.1 p'
      exact ⟨rfl, (List.Nodup.getElem_inj_iff o.2.2.1).1 (a'.trans b'.symm)⟩
  · rcases lists_act o e with ⟨l₀, e₀, c⟩ | ⟨places, rfl⟩
    · obtain ⟨h₁, h₂, h₃⟩ := s.list d l₀ e₀
      refine ⟨c.places ▸ h₁, c.places ▸ h₂, c.pid ▸ (s.pool o h₃).resolve_right fun u => ?_⟩
      subst u; exact ((drop_gone _).2.2 d l e).1 c.pid
    · have c := (forall₂_of_mapM o.2.1).length_eq
      exact ⟨c ▸ o.2.2.2.1, c ▸ o.2.2.2.2.1, (s.pool o o.2.2.2.2.2).resolve_right fun u => nomatch u⟩
/-- A held record stays held, is spent, or is freed by a close of its list at or before its place. -/
theorem Holds.act (h : k.Holds d n y) (s : k.Sound) (o : m.Ok k) :
    (k.act m).Holds d n y ∨ (k.act m).Spent y.key ∨ ∃ l c, m = .close d l c ∧ c ≤ n := by
  obtain ⟨l, e, p⟩ := id h
  rcases act_lists o e with ⟨l', e', c⟩ | ⟨e', c⟩
  · exact .inl ⟨l', e', c.places ▸ p⟩
  have u : k.Held y.key d n := ⟨y, h, rfl⟩
  obtain ⟨h₁, h₂, h₃, -⟩ := s.held _ d n u
  by_cases z : ∃ l c, m = .close d l c ∧ c ≤ n
  · exact .inr (.inr z)
  refine .inr (.inl ⟨fun c => h₁ (ahead_act o c), fun c => (inBlock_act o c).elim h₂ fun c => h₁ c.1,
    Option.eq_none_iff_forall_ne_some.2 fun y' w => ?_, fun d' n' w => ?_⟩)
  · rcases free_from o w with w | ⟨a, l, -, -, -, c₀⟩ | ⟨d', l₀, c₀, n', rfl, c', w₀, w'⟩
    · rw [h₃] at w; cases w
    · exact h₂ c₀
    · obtain ⟨rfl, rfl⟩ := s.once _ d n d' n' u ⟨y', w₀, w'⟩
      exact z ⟨l₀, c₀, rfl, c'⟩
  · rcases held_act s o w with v | ⟨_, _, y', -, -, v⟩
    · cases (s.once _ d n d' n' u v).1
      obtain ⟨_, ⟨_, w, -⟩, -⟩ := w
      rw [e'] at w; cases w
    · rw [h₃] at v; cases v
theorem Held.act (h : k.Held x d n) (s : k.Sound) (o : m.Ok k) :
    (k.act m).Held x d n ∨ (k.act m).Spent x ∨ ∃ l c, m = .close d l c ∧ c ≤ n := by
  obtain ⟨y, h, rfl⟩ := h
  exact (h.act s o).imp_left fun h => ⟨y, h, rfl⟩
end Ogive.Keeper
