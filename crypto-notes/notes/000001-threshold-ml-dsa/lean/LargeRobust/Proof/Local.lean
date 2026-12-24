import LargeRobust.Proof.Moves

/-! # What holds at each holder alone -/
noncomputable section
namespace LargeRobust
open Common Common.KeyOnly Finset Function Classical
open scoped Polynomial
open MoulinCores (Chal)
open MoulinTables (Name Item Position Fit)
open LargeTables (Profile Listing Long)
variable {p : Profile} {W : Wires p}

/-- The mark is listed, burnt or spent. -/
def Taken : Option (Mark W) → Prop | some (.listed _) | some (.burnt _) | some .spent => True | _ => False
def View.Before (v o : View W) : Prop := v = base W o.list ∨ v = o.second ∨ v = o
structure View.Shaped (v : View W) : Prop where
  (first : v.toss = none → v = base W v.list) (third : v.poly ≠ none → v.toss ≠ none ∧ v.chal ≠ none) (fit : ∀ c ∈ v.chal, Fit c)
theorem Shares.refl (l : Listing p) : Shares l l := ⟨_, coin_mem l, coin_mem l⟩
theorem Shares.symm {l l' : Listing p} (h : Shares l l') : Shares l' l := let ⟨y, a, b⟩ := h; ⟨y, b, a⟩
namespace Book
variable (C : Finset p.Party) (B : Book W)
/-- j has listed l, or has burnt on it. -/
def Touched (j : p.Party) (l : Listing p) : Prop := base W l ∈ B.called j ∨ ∃ v, .burn v ∈ B.votes j ∧ v.list = l
/-- The list has its size, and its items are made. -/
structure Sized (l : Listing p) : Prop where
  (card : #l.signers = p.T) (one : l.positions.length = 1) (made : ∀ y ∈ all l, y ∈ B.made) (committed : (head l).attempt ∈ B.committed)
structure Local : Prop where
  honest : ∀ j y, B.mark j y ≠ none → j ∉ C ∧ y ∈ B.made
  ready : ∀ j a m, B.mark j (.attempt a) = some m → m = .waits ∨ m = .spent ∨ a ∈ B.committed
  gone : ∀ j l, B.Touched j l → ∀ y ∈ all l, Taken (B.mark j y)
  sized : ∀ j l, B.Touched j l → B.Sized l
  once : ∀ j l l', B.Touched j l → B.Touched j l' → Shares l l' → l = l'
  burnt : ∀ j v, .burn v ∈ B.votes j → v.toss ≠ none ∧ ∀ y ∈ all v.list, B.mark j y = some (.burnt v) ∨ B.mark j y = some .spent
  single : ∀ j v v', .burn v ∈ B.votes j → .burn v' ∈ B.votes j → Shares v.list v'.list → v = v'
  views : ∀ j, ∀ v ∈ B.called j, j ∈ v.list.signers ∧ base W v.list ∈ B.called j ∧ v.Shaped ∧ v.second ∈ B.called j
  chain : ∀ j, ∀ v ∈ B.called j, ∀ v' ∈ B.called j, v.list = v'.list → v.Before v' ∨ v'.Before v
  held : ∀ j n o, B.lists j n = some o → o.list.coin = n ∧ o ∈ B.called j ∧ ∀ v ∈ B.called j, v.list = o.list → v.Before o
  how : ∀ j v, .burn v ∈ B.votes j → base W v.list ∈ B.called j → v.second ∈ B.called j ∧ (v.poly = none → ∀ u ∈ B.called j, u.list = v.list → u.poly = none)

variable {C B} {B' : Book W} {j k : p.Party} {l : Listing p} {v o : View W} {y : Item} {n m : Name}
theorem setMarks_mark (f) : (B.setMarks j f).mark k y = if k = j then f y else B.mark k y := by by_cases e : k = j <;> simp [setMarks, e]
theorem markAll_mark (x) : (B.markAll j l x).mark k y = if k = j ∧ y ∈ all l then some x else B.mark k y := by
  rw [markAll, setMarks_mark]; by_cases e : k = j <;> simp [e]
theorem send_called {u} : u ∈ (B.send j v).called k ↔ (k = j ∧ u = v) ∨ u ∈ B.called k := by by_cases e : k = j <;> simp [send, e]
theorem send_lists : (B.send j v).lists k m = if k = j ∧ m = v.list.coin then some v else B.lists k m := by by_cases e : k = j <;> simp [send, e, update_apply]
theorem vote_votes {x x'} : x' ∈ (B.vote j x).votes k ↔ (k = j ∧ x' = x) ∨ x' ∈ B.votes k := by by_cases e : k = j <;> simp [vote, e]
theorem note_records {r : Record W} : (B.note r).records m = if m = r.list.coin then some r else B.records m := by simp [note, update_apply]
theorem Sized.mono (h : B.Sized l) (a : B.made ⊆ B'.made) (b : B.committed ⊆ B'.committed) : B'.Sized l := ⟨h.card, h.one, fun y e => a (h.made y e), b h.committed⟩

/-- A move that sends nothing and burns nothing. -/
structure Fades (C : Finset p.Party) (B B' : Book W) : Prop where
  (called : B'.called = B.called) (burns : ∀ k v, .burn v ∈ B'.votes k ↔ .burn v ∈ B.votes k) (made : B.made ⊆ B'.made) (committed : B.committed ⊆ B'.committed)
  mark : ∀ k y, B'.mark k y = B.mark k y ∨ (B'.mark k y = some .spent ∧ B.mark k y ≠ none) ∨ (¬ Taken (B.mark k y) ∧ k ∉ C ∧ y ∈ B.made ∧
    (B'.mark k y = some .waits ∨ B'.mark k y = some .free ∧ ∀ a, y = .attempt a → a ∈ B.committed))
  lists : ∀ k n o, B'.lists k n = some o → B.lists k n = some o
theorem Fades.still (a : B'.called = B.called) (b : ∀ k v, .burn v ∈ B'.votes k ↔ .burn v ∈ B.votes k) (c : B.made ⊆ B'.made) (d : B.committed ⊆ B'.committed)
    (e : B'.mark = B.mark) (f : B'.lists = B.lists) : Fades C B B' := ⟨a, b, c, d, fun _ _ => .inl (e ▸ rfl), fun _ _ _ z => f ▸ z⟩
namespace Local
variable (h : B.Local C)
include h
theorem touched (e : v ∈ B.called j) : B.Touched j v.list := .inl (h.views j v e).2.1
theorem not_free (t : B.Touched j l) (e : y ∈ all l) : B.mark j y ≠ some .free := fun z => by simpa [z, Taken] using h.gone j l t y e
theorem fades (f : Fades C B B') : B'.Local C := by
  have t (j l) : B'.Touched j l ↔ B.Touched j l := by simp only [Touched, f.called, f.burns]
  refine ⟨fun j y e => ?_, fun j a m e => ?_, fun j l a y e => ?_, fun j l a => (h.sized j l ((t j l).1 a)).mono f.made f.committed,
    fun j l l' a b => h.once j l l' ((t ..).1 a) ((t ..).1 b), fun j v a => ⟨(h.burnt j v ((f.burns ..).1 a)).1, fun y e => ?_⟩,
    fun j v v' a b => h.single j v v' ((f.burns ..).1 a) ((f.burns ..).1 b), f.called ▸ h.views, f.called ▸ h.chain,
    fun j n o e => f.called ▸ h.held j n o (f.lists j n o e), fun j v a => f.called ▸ h.how j v ((f.burns ..).1 a)⟩
  · rcases f.mark j y with u | u | u
    exacts [(h.honest j y (u ▸ e)).imp_right (f.made ·), (h.honest j y u.2).imp_right (f.made ·), ⟨u.2.1, f.made u.2.2.1⟩]
  · rcases f.mark j (.attempt a) with u | u | ⟨-, -, -, u | u⟩
    · exact (h.ready j a m (u ▸ e)).imp_right (·.imp_right (f.committed ·))
    · exact .inr (.inl (Option.some.inj (e.symm.trans u.1)))
    · exact .inl (Option.some.inj (e.symm.trans u))
    · exact .inr (.inr (f.committed (u.2 a rfl)))
  · have := h.gone j l ((t j l).1 a) y e
    rcases f.mark j y with u | u | u
    exacts [u ▸ this, u.1 ▸ trivial, (u.1 this).elim]
  · have := (h.burnt j v ((f.burns ..).1 a)).2 y e
    rcases f.mark j y with u | u | u
    exacts [u ▸ this, .inr u.1, (u.1 (by rcases this with z | z <;> rw [z] <;> trivial)).elim]
theorem sized_free (val : B.Valid j l) (fr : B.All j l .free) : B.Sized l := by
  refine ⟨val.1, val.2.1, fun y e => (h.honest j y (by simp [fr y e])).2, ?_⟩
  have := h.ready j _ _ (fr (.attempt (head l).attempt) (by rw [show LargeTables.Listing.all l = _ from all_eq val.2.1]; simp))
  simpa using this
theorem fresh (fr : B.All j l .free) {l'} (t : B.Touched j l') : ¬ Shares l l' := fun ⟨y, a, b⟩ => h.not_free t b (fr y a)
theorem list (t : B.Joins j l) (a : B'.called = (B.listed j l).called) (b : B'.votes = B.votes) (c : B'.mark = (B.listed j l).mark)
    (d : B'.lists = (B.listed j l).lists) (e : B'.made = B.made) (f : B'.committed = B.committed) : B'.Local C := by
  have called {k u} : u ∈ B'.called k ↔ (k = j ∧ u = base W l) ∨ u ∈ B.called k := a ▸ send_called
  have mark (k y) : B'.mark k y = if k = j ∧ y ∈ all l then some (.listed l.coin) else B.mark k y := c ▸ markAll_mark _
  have back {k l'} (z : B'.Touched k l') : (k = j ∧ l' = l) ∨ B.Touched k l' := by
    rcases z with z | z
    · exact (called.1 z).imp (·.imp_right (congrArg View.list)) .inl
    · exact .inr (.inr (b ▸ z))
  have new {u} (z : u ∈ B.called j) : u.list ≠ l := fun x => h.fresh t.2.2 (h.touched z) (x ▸ .refl _)
  refine ⟨fun k y z => ?_, fun k x m z => ?_, fun k l' z y w => ?_, fun k l' z => ?_, fun k l₁ l₂ z₁ z₂ s => ?_, fun k v z => ?_, b ▸ h.single, fun k v z => ?_,
    fun k v z v' z' s => ?_, fun k n o z => ?_, fun k v z z' => ?_⟩
  · rw [mark] at z; rw [e]; split_ifs at z with u
    exacts [u.1 ▸ h.honest j y (by simp [t.2.2 y u.2]), h.honest k y z]
  · rw [mark] at z; rw [f]; split_ifs at z with u
    · simpa using .inr (.inr (by simpa using h.ready j x _ (t.2.2 _ u.2)))
    · exact h.ready k x m z
  · rw [mark]; split_ifs with u
    · trivial
    · exact (back z).elim (fun x => (u ⟨x.1, x.2 ▸ w⟩).elim) (h.gone k l' · y w)
  · exact ((back z).elim (fun x => x.2 ▸ h.sized_free t.2.1 t.2.2) (h.sized k l')).mono e.ge f.ge
  · rcases back z₁ with ⟨rfl, rfl⟩ | z₁ <;> rcases back z₂ with ⟨x, rfl⟩ | z₂
    exacts [rfl, (h.fresh t.2.2 z₂ s).elim, (h.fresh t.2.2 (x ▸ z₁) s.symm).elim, h.once k _ _ z₁ z₂ s]
  · refine ⟨(h.burnt k v (b ▸ z)).1, fun y w => ?_⟩
    rw [mark, if_neg fun u : k = j ∧ y ∈ all l => h.fresh t.2.2 (.inr ⟨v, u.1 ▸ b ▸ z, rfl⟩) ⟨y, u.2, w⟩]
    exact (h.burnt k v (b ▸ z)).2 y w
  · rcases called.1 z with ⟨rfl, rfl⟩ | z
    · exact ⟨t.1, z, ⟨fun _ => rfl, fun x => (x rfl).elim, nofun⟩, z⟩
    · have := h.views k v z; exact ⟨this.1, called.2 (.inr this.2.1), this.2.2.1, called.2 (.inr this.2.2.2)⟩
  · rcases called.1 z with ⟨rfl, rfl⟩ | z <;> rcases called.1 z' with ⟨x, rfl⟩ | z'
    exacts [.inl (.inl rfl), (new z' s.symm).elim, (new (x ▸ z) s).elim, h.chain k v z v' z' s]
  · rw [d, listed, send_lists] at z; split_ifs at z with u
    · cases z; obtain ⟨rfl, rfl⟩ := u
      exact ⟨rfl, called.2 (.inl ⟨rfl, rfl⟩), fun v z s => (called.1 z).elim (fun x => .inl x.2) fun x => (new x s).elim⟩
    · obtain ⟨x₁, x₂, x₃⟩ := h.held k n o z
      exact ⟨x₁, called.2 (.inr x₂), fun v z s => (called.1 z).elim (fun x => (new (x.1 ▸ x₂) (s.symm.trans (congrArg View.list x.2))).elim) (x₃ v · s)⟩
  · have old : base W v.list ∈ B.called k := (called.1 z').resolve_left fun x =>
      h.fresh t.2.2 (.inr ⟨v, x.1 ▸ b ▸ z, rfl⟩) (by rw [show v.list = l from congrArg View.list x.2]; exact .refl _)
    obtain ⟨x₁, x₂⟩ := h.how k v (b ▸ z) old
    exact ⟨called.2 (.inr x₁), fun w u a s => (called.1 a).elim (fun x => x.2 ▸ rfl) (x₂ w u · s)⟩
/-- Number or Release, from the view o to the view v. -/
theorem send (ho : B.Holds j o) (same : v.list = o.list) (shape : v.Shaped) (next : o = base W v.list ∧ v.second = v ∨ o = v.second ∧ o.poly = none)
    (a : B'.called = (B.send j v).called) (b : B'.votes = B.votes) (c : B'.mark = B.mark) (d : B'.lists = (B.send j v).lists) (e : B'.made = B.made)
    (f : B'.committed = B.committed) : B'.Local C := by
  have called {k u} : u ∈ B'.called k ↔ (k = j ∧ u = v) ∨ u ∈ B.called k := a ▸ send_called
  obtain ⟨-, oc, last⟩ := h.held j _ o ho.1
  have bv := same ▸ (h.views j o oc).2.1
  have back {k l'} (z : B'.Touched k l') : B.Touched k l' := by
    rcases z with z | z
    · exact (called.1 z).elim (fun x => by rw [x.1, show l' = v.list from congrArg View.list x.2]; exact .inl bv) .inl
    · exact .inr (b ▸ z)
  have up {u : View W} (z : u.Before o) : u.Before v := by
    rcases next with ⟨x, -⟩ | ⟨x, w⟩
    · rcases z with z | z | z <;> exact .inl (by rw [z, x]; try rfl)
    · rcases z with z | z | z
      exacts [.inl (same ▸ z), .inr (.inl (by rw [z, View.second_eq w, x])), .inr (.inl (z.trans x))]
  refine ⟨c ▸ e ▸ h.honest, c ▸ f ▸ h.ready, fun k l z => c ▸ h.gone k l (back z), fun k l z => (h.sized k l (back z)).mono e.ge f.ge,
    fun k l l' z z' => h.once k l l' (back z) (back z'), c ▸ b ▸ h.burnt, b ▸ h.single, fun k u z => ?_, fun k u z u' z' s => ?_, fun k n u z => ?_,
    fun k u z z' => ?_⟩
  · rcases called.1 z with ⟨rfl, rfl⟩ | z
    · exact ⟨same ▸ (h.views k o oc).1, called.2 (.inr bv), shape, next.elim (fun x => x.2.symm ▸ z) fun x => called.2 (.inr (x.1 ▸ oc))⟩
    · have := h.views k u z; exact ⟨this.1, called.2 (.inr this.2.1), this.2.2.1, called.2 (.inr this.2.2.2)⟩
  · rcases called.1 z with ⟨rfl, rfl⟩ | z <;> rcases called.1 z' with ⟨x, rfl⟩ | z'
    exacts [.inl (.inr (.inr rfl)), .inr (up (last _ z' (s.symm.trans same))), .inl (up (last _ (x ▸ z) (s.trans same))), h.chain k u z u' z' s]
  · rw [d, send_lists] at z; split_ifs at z with w
    · cases z; obtain ⟨rfl, rfl⟩ := w
      exact ⟨rfl, called.2 (.inl ⟨rfl, rfl⟩), fun u z s => (called.1 z).elim (fun x => .inr (.inr x.2)) fun x => up (last u x (s.trans same))⟩
    · obtain ⟨x₁, x₂, x₃⟩ := h.held k n u z
      exact ⟨x₁, called.2 (.inr x₂), fun u' z s => (called.1 z).elim (fun x => (w ⟨x.1, by rw [← x₁, ← s, x.2]⟩).elim) (x₃ u' · s)⟩
  · have old : base W u.list ∈ B.called k := (called.1 z').elim (fun x => by rw [x.1, show u.list = v.list from (congrArg View.list x.2 :)]; exact bv) id
    obtain ⟨x₁, x₂⟩ := h.how k u (b ▸ z) old
    refine ⟨called.2 (.inr x₁), fun w u' a s => (called.1 a).elim (fun x => ?_) (x₂ w u' · s)⟩
    have := (h.burnt k u (b ▸ z)).2 _ (coin_mem _)
    rw [x.1, ← s, x.2, same, ho.2 _ (coin_mem _)] at this
    simp at this
theorem burn (ht : v.toss ≠ none) (role : (∃ o, B.Holds j o ∧ o.list = v.list ∧ (o = v ∨ o = v.second ∧ v.poly ≠ none)) ∨ B.Valid j v.list ∧ B.All j v.list .free) :
    (B.burnt j v).Local C := by
  have votes {k u} : .burn u ∈ (B.burnt j v).votes k ↔ (k = j ∧ u = v) ∨ .burn u ∈ B.votes k := vote_votes.trans (by simp [markAll, setMarks])
  have mark (k y) : (B.burnt j v).mark k y = if k = j ∧ y ∈ all v.list then some (.burnt v) else B.mark k y := markAll_mark (B := B) _
  have back {k l'} (z : (B.burnt j v).Touched k l') : (k = j ∧ l' = v.list) ∨ B.Touched k l' := by
    rcases z with z | ⟨u, z, rfl⟩
    · exact .inr (.inl z)
    · exact (votes.1 z).imp (·.imp_right (congrArg View.list)) fun x => .inr ⟨u, x, rfl⟩
  have was (y) (e : y ∈ all v.list) : B.mark j y = some (.listed v.list.coin) ∨ B.mark j y = some .free :=
    role.imp (fun ⟨o, a, b, _⟩ => b ▸ a.2 y (b ▸ e)) fun a => a.2 y e
  have apart {u : View W} (z : .burn u ∈ B.votes j) : ¬ Shares v.list u.list := fun ⟨y, a, b⟩ => by
    have := (h.burnt j u z).2 y b
    rcases was y a with x | x <;> simp [x] at this
  have alone {l'} (z : B.Touched j l') (s : Shares v.list l') : v.list = l' :=
    role.elim (fun ⟨o, a, b, _⟩ => h.once j _ _ (b ▸ h.touched (h.held j _ o a.1).2.1) z s) fun a => (h.fresh a.2 z s).elim
  refine ⟨fun k y z => ?_, fun k x m z => ?_, fun k l' z y w => ?_, fun k l' z => ?_, fun k l₁ l₂ z₁ z₂ s => ?_, fun k u z => ?_, fun k u u' z z' s => ?_, h.views,
    h.chain, h.held, fun k u z z' => ?_⟩
  · rw [mark] at z; split_ifs at z with u
    exacts [u.1 ▸ h.honest j y (by rcases was y u.2 with x | x <;> simp [x]), h.honest k y z]
  · rw [mark] at z; split_ifs at z with u
    · exact .inr (.inr (show x ∈ B.committed by rcases was _ u.2 with w | w <;> simpa using h.ready j x _ w))
    · exact h.ready k x m z
  · rw [mark]; split_ifs with u
    · trivial
    · exact (back z).elim (fun x => (u ⟨x.1, x.2 ▸ w⟩).elim) (h.gone k l' · y w)
  · refine Sized.mono (B := B) ((back z).elim (fun x => x.2 ▸ ?_) (h.sized k l')) subset_rfl subset_rfl
    exact role.elim (fun ⟨o, a, b, _⟩ => b ▸ h.sized j _ (h.touched (h.held j _ o a.1).2.1)) fun a => h.sized_free a.1 a.2
  · rcases back z₁ with ⟨rfl, rfl⟩ | z₁ <;> rcases back z₂ with ⟨x, rfl⟩ | z₂
    exacts [rfl, alone z₂ s, (alone (x ▸ z₁) s.symm).symm, h.once k _ _ z₁ z₂ s]
  · rcases votes.1 z with ⟨rfl, rfl⟩ | z
    · exact ⟨ht, fun y w => .inl (by rw [mark, if_pos ⟨rfl, w⟩])⟩
    · refine ⟨(h.burnt k u z).1, fun y w => ?_⟩
      rw [mark, if_neg fun x : k = j ∧ y ∈ all v.list => apart (x.1 ▸ z) ⟨y, x.2, w⟩]; exact (h.burnt k u z).2 y w
  · rcases votes.1 z with ⟨rfl, rfl⟩ | e <;> rcases votes.1 z' with ⟨x, rfl⟩ | e'
    exacts [rfl, (apart e' s).elim, (apart (x ▸ e) s.symm).elim, h.single k _ _ e e' s]
  · rcases votes.1 z with ⟨rfl, rfl⟩ | z
    swap; · exact h.how k u z z'
    rcases role with ⟨o, a, b, c⟩ | a
    · obtain ⟨-, oc, last⟩ := h.held k _ o a.1
      refine ⟨c.elim (fun x => x ▸ (h.views k o oc).2.2.2) fun x => x.1 ▸ oc, fun w u' e s => ?_⟩
      obtain rfl := c.resolve_right fun x => x.2 w
      rcases last u' e s with x | x | x <;> rw [x]
      exacts [rfl, w]
    · exact (h.fresh a.2 (.inl z') (.refl _)).elim
theorem drop_fades : Fades C B (B.drop j n) := by
  refine ⟨rfl, fun _ _ => .rfl, subset_rfl, subset_rfl, fun k y => ?_, fun k m o e => ?_⟩
  · rw [show (B.drop j n).mark k y = _ from setMarks_mark (B := B) _]
    split_ifs with e
    swap; · exact .inl rfl
    subst e
    rcases z : B.mark k y with _ | _ | _ | _ | _ | _ <;> dsimp only <;> first | exact .inl rfl | (split_ifs; exacts [.inr (.inl ⟨rfl, nofun⟩), .inl rfl])
  · by_cases a : k = j
    · subst a; simp only [drop, update_self, update_apply] at e; split_ifs at e; exact e
    · simpa [drop, a] using e
theorem one_fades {x} (a : (x = .spent ∧ B.mark j y ≠ none) ∨ (¬ Taken (B.mark j y) ∧ j ∉ C ∧ y ∈ B.made ∧ (x = .waits ∨ x = .free ∧ ∀ a, y = .attempt a → a ∈ B.committed)))
    (b : B'.called = B.called) (c : B'.votes = B.votes) (d : B'.made = B.made) (e : B'.committed = B.committed) (f : B'.lists = B.lists)
    (g : B'.mark = (B.setMarks j (update (B.mark j) y (some x))).mark) : Fades C B B' := by
  refine ⟨b, fun _ _ => c ▸ .rfl, d.ge, e.ge, fun k z => ?_, fun _ _ _ z => f ▸ z⟩
  rw [g, setMarks_mark, update_apply]
  split_ifs with u w
  · subst u w; exact .inr (by simpa only [Option.some.injEq] using a)
  · exact .inl (u ▸ rfl)
  · exact .inl rfl
theorem numbers_base (t : B.Numbers j n o) : o = base W o.list := (h.views j o (h.held j n o t.list).2.1).2.2.1.first t.toss
theorem next (q : Next C B B') : B'.Local C := by
  have vote {x : Vote W} (hx : ∀ v, x ≠ .burn v) {j} : (B.vote j x).Local C :=
    h.fades (.still rfl (fun _ v => vote_votes.trans ⟨fun z => z.resolve_left fun u => hx v u.2.symm, .inr⟩) subset_rfl subset_rfl rfl rfl)
  have number {j n o t c} (a : B.Numbers j n o) (fit : ∀ c' ∈ c, Fit c') : (o.tossed t c).Shaped ∧ o = base W (o.tossed t c).list ∧ (o.tossed t c).second = o.tossed t c := by
    have e := h.numbers_base a
    refine ⟨⟨nofun, fun z => (z ?_).elim, fit⟩, e, View.second_eq ?_⟩ <;> rw [e] <;> rfl
  cases q with
  | quiet q =>
    cases q with
    | same => exact h
    | @hold j y a b c => exact h.fades (h.one_fades (.inr ⟨by simp [c, Taken], a, b, by cases y <;> simp⟩) rfl rfl rfl rfl rfl rfl)
    | take a b =>
      have := h.honest _ _ (a ▸ Option.some_ne_none _)
      exact h.fades (h.one_fades (.inr ⟨by simp [a, Taken], this.1, this.2, .inr ⟨rfl, by rintro _ ⟨⟩; exact b⟩⟩) rfl rfl rfl rfl rfl rfl)
    | list a => exact h.list a rfl rfl rfl rfl rfl rfl
    | burn a => exact a.elim (fun a => h.burn a.1 (.inl ⟨_, a.2, rfl, .inl rfl⟩)) fun a => h.burn a.2.1.2.1 (.inr ⟨a.2.1.1, a.2.2⟩)
    | unlock => exact vote fun _ e => by cases e
    | drop => exact h.fades h.drop_fades
    | spend a => exact h.fades (h.one_fades (.inl ⟨rfl, by rcases a with a | a | a <;> simp [a]⟩) rfl rfl rfl rfl rfl rfl)
    | @restart j =>
      refine h.fades ⟨rfl, fun _ _ => .rfl, subset_rfl, subset_rfl, fun k y => ?_, fun k m o e => ?_⟩
      · rw [show (B.restarted j).mark k y = _ from setMarks_mark (B := B) _]
        split_ifs with e
        · subst e; rcases B.mark k y with _ | _; exacts [.inl rfl, .inr (.inl ⟨rfl, nofun⟩)]
        · exact .inl rfl
      · by_cases a : k = j
        · subst a; simp [restarted] at e
        · simpa [restarted, a] using e
  | key | ask | opens | tells | finish => exact h.fades (.still rfl (fun _ _ => .rfl) subset_rfl subset_rfl rfl rfl)
  | made => exact h.fades (.still rfl (fun _ _ => .rfl) (Set.subset_insert ..) subset_rfl rfl rfl)
  | commit => exact h.fades (.still rfl (fun _ _ => .rfl) subset_rfl (Set.subset_insert ..) rfl rfl)
  | complete a => exact h.list a rfl rfl rfl rfl rfl rfl
  | @number j n o t c a b => exact h.send (v := o.tossed t c) a.holds rfl (number a b).1 (.inl (number a b).2) rfl rfl rfl rfl rfl rfl
  | @numbered j n o t c r y a b =>
    have := number (t := t) (c := some c) a (by rintro _ ⟨⟩; exact b)
    exact h.send (v := o.tossed t (some c)) a.holds rfl this.1 (.inl this.2) rfl rfl rfl rfl rfl rfl
  | @release j n o c P a =>
    have s := (h.views j o (h.held j n o a.list).2.1).2.2.1
    have t : o.toss ≠ none := fun z => by have := a.chal; rw [s.first z] at this; cases this
    exact h.send (v := o.third P) a.holds rfl ⟨fun z => (t z).elim, fun _ => ⟨t, by simp [View.third, a.chal]⟩, s.fit⟩
      (.inr ⟨(View.second_eq a.poly).symm, a.poly⟩) rfl rfl rfl rfl rfl rfl
  | @joined j v G c P a =>
    refine a.role.elim (fun b => h.burn ?_ (.inl ⟨_, b, rfl, .inr ⟨rfl, by simp [a.poly]⟩⟩)) fun b => h.burn b.1.2.1 (.inr ⟨b.1.1, b.2⟩)
    intro z
    have := (h.views j _ (h.held j _ _ b.1).2.1).2.2.1.first z
    have := (congrArg View.chal this).symm.trans a.chal
    cases this
  | pass => exact vote fun _ e => by cases e
  | help a => exact h.fades (h.one_fades (.inl ⟨rfl, by rcases a.mark with a | a <;> simp [a]⟩) rfl rfl rfl rfl rfl rfl)
end Local
theorem Local.first : Local C ({} : Book W) := by constructor <;> simp [Touched]
end Book

end LargeRobust
