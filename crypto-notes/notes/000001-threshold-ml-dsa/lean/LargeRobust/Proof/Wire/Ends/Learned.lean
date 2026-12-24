import LargeRobust.Proof.Wire.Ends.Record

/-! # The values that the translator has noted are the true ones -/
noncomputable section
namespace LargeRobust.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open LargeTables (Profile Listing)
open Core (Third Firm)
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} {C C' : Finset p.Party} {g : Bytes → Out} {key : Key} {B B' : Book W} {V V' : Vault W} {v : View W}
  {l : Listing p} {x x' : Values W} {vs : Listing p → Values W}
attribute [local irreducible] LargeTables.index LargeTables.statistic MoulinTables.pickAt

def Coined (B : Book W) (l : Listing p) : Prop := (∃ r, B.records l.coin = some r ∧ r.list = l) ∨ ∃ v ∈ B.opened, v.list = l
variable (R C key) in
def Judged (B : Book W) (V : Vault W) (l : Listing p) (x : Values W) : Prop := (¬ Asked B l → ¬ x.bit) ∧
  (Asked B l → ∀ v, v.list = l → Third C B v → (x.bit ↔ (vals R key V v).bit) ∧ ((vals R key V v).bit → x.response = (vals R key V v).response))
variable (R C key) in
structure Facts (B : Book W) (V : Vault W) (l : Listing p) (x : Values W) : Prop where
  (coin : Coined B l → x.coin = R.enc (V.base.coins l.coin)) (number : ∀ v, v.list = l → B.Showed v → v.chal ≠ none → x.number = (vals R key V v).number)
  judged : Judged R C key B V l x
def Backed (C : Finset p.Party) (B : Book W) : Prop := ∀ n r, B.records n = some r → r.passed ≠ none → ∃ v, v.list = r.list ∧ Third C B v
section
variable (h : Core C C' g key B V) (h' : Core C C' g key B' V') (ok : Bounded W C C') (q : Next C B B') (k : Kept B.made V V') (bk : Backed C B)
omit [Fintype W.E] in
theorem Coined.up (a : Coined B l) (hs : B.Sound C) (ok : Bounded W C C') (q : Next C B B') : Coined B' l :=
  a.imp (fun ⟨_, a, b⟩ => let ⟨r', c, le⟩ := hs.records_up ok q a; ⟨r', c, le.list.trans b⟩) fun ⟨v, a, b⟩ => ⟨v, q.grows.opened a, b⟩
omit [Fintype W.E] in
include h ok in
theorem third_sized (a : Third C B v) : B.Sized v.list := let ⟨r, _, _, _, x₁, x₂, _⟩ := h.third_true ok a; x₂ ▸ (h.sound.records _ r x₁).sized
include h h' ok q k bk
theorem Judged.up (f : Judged R C key B V l x) (a : Asked B' l → Asked B l) (b : x'.bit ↔ x.bit)
    (c : x'.response = x.response ∨ ∀ v, v.list = l → Third C B' v → x'.response = (vals R key V' v).response) : Judged R C key B' V' l x' := by
  refine ⟨fun n z => f.1 (fun w => n (w.up h.sound ok q)) (b.1 z), fun z v e t => ?_⟩
  obtain ⟨r, r₁, r₂, r₃⟩ := a z
  obtain ⟨u, u₁, u₂⟩ := bk _ r r₁ r₃
  obtain rfl := h'.third_one ok t (Third.up u₂ q.grows) (u₁.trans (r₂.trans e.symm))
  have := f.2 (a z) u e u₂
  rw [← vals_kept (third_sized h ok u₂) k] at this
  exact ⟨b.trans this.1, fun w => c.elim (·.trans (this.2 w)) (· u e t)⟩
omit bk h' q in
theorem Facts.mk' (f : Facts R C key B V l x) (c : Coined B' l → Coined B l ∧ x'.coin = x.coin ∨ x'.coin = R.enc (V'.base.coins l.coin))
    (n : ∀ v, v.list = l → B'.Showed v → v.chal ≠ none → B.Showed v ∧ x'.number = x.number ∨ x'.number = (vals R key V' v).number) (j : Judged R C key B' V' l x') :
    Facts R C key B' V' l x' := by
  refine ⟨fun z => (c z).elim (fun w => ?_) id, fun v e a b => (n v e a b).elim (fun w => ?_) id, j⟩
  · have sz : B.Sized l := w.1.elim (fun ⟨r, a, b⟩ => b ▸ (h.sound.records _ r a).sized) fun ⟨v, a, b⟩ => b ▸ h.sound.showed_sized ok (.inl a)
    rw [w.2, f.coin w.1, k.coin _ (sz.made _ (coin_mem _))]
  · rw [w.2, f.number v e w.1 b, vals_kept (h.sound.showed_sized ok w.1) k]
/-- Records and opened views change on the list l₀ alone. -/
theorem Facts.other {l₀} (f : Facts R C key B V l x) (ne : l ≠ l₀) (a : ∀ n r, B'.records n = some r → B.records n = some r ∨ r.list = l₀)
    (b : ∀ v ∈ B'.opened, v ∈ B.opened ∨ v.list = l₀) : Facts R C key B' V' l x :=
  f.mk' h ok k (fun z => .inl ⟨z.imp (fun ⟨r, c, d⟩ => ⟨r, (a _ r c).resolve_right (d ▸ ne), d⟩) fun ⟨v, c, d⟩ => ⟨v, (b v c).resolve_right (d ▸ ne), d⟩, rfl⟩)
    (fun v e z _ => .inl ⟨z.imp (fun c => (b v c).resolve_right (e ▸ ne)) fun ⟨n, r, y, c, d⟩ =>
      ⟨n, r, y, (a n r c).resolve_right (((h'.sound.records n r c).numbered _ d).1.symm.trans e ▸ ne), d⟩, rfl⟩)
    (f.judged.up h h' ok q k bk (fun ⟨r, c, d, e⟩ => ⟨r, (a _ r c).resolve_right (d ▸ ne), d, e⟩) .rfl (.inl rfl))
theorem facts_at {l₀} (f : ∀ l, Facts R C key B V l (vs l)) (a : ∀ n r, B'.records n = some r → B.records n = some r ∨ r.list = l₀)
    (b : ∀ v ∈ B'.opened, v ∈ B.opened ∨ v.list = l₀) (z : Facts R C key B' V' l₀ x) (l) : Facts R C key B' V' l (update vs l₀ x l) := by
  by_cases e : l = l₀
  · subst e; rwa [update_self]
  · rw [update_of_ne e]; exact (f l).other h h' ok q k bk e a b
theorem Facts.same (f : Facts R C key B V l x) (a : B'.records = B.records) (b : B'.opened = B.opened) (c₁ : x'.coin = x.coin) (c₂ : x'.number = x.number) (c₃ : x'.bit ↔ x.bit)
    (c₄ : x'.response = x.response ∨ ∀ v, v.list = l → Third C B' v → x'.response = (vals R key V' v).response) : Facts R C key B' V' l x' :=
  f.mk' h ok k (fun z => .inl ⟨by simpa only [Coined, a, b] using z, c₁⟩) (fun _ _ z _ => .inl ⟨(showed_congr a b).1 z, c₂⟩)
    (f.judged.up h h' ok q k bk (by simp only [Asked, a]; exact id) c₃ c₄)
end
variable (C C') in
def Fixable (s : State W) (u : Use) (v : View W) : Prop := match u with
  | .list | .number => Coined s.book v.list | _ => Asked s.book v.list ∧ Third C s.book (s.names.down C' v) ∧ Known s.names v
omit [Fintype W.E] in
theorem Fixable.up {s s' : State W} {u} (f : Fixable C C' s u v) (hs : s.book.Sound C) (ok : Bounded W C C') (q : Next C s.book s'.book) (m : More s.names s'.names) :
    Fixable C C' s' u v := by
  cases u
  exacts [Coined.up f hs ok q, Coined.up f hs ok q, ⟨f.1.up hs ok q, by rw [down_more m fun _ => f.2.2]; exact Third.up f.2.1 q.grows, m.known f.2.2⟩,
    ⟨f.1.up hs ok q, by rw [down_more m fun _ => f.2.2]; exact Third.up f.2.1 q.grows, m.known f.2.2⟩]

end LargeRobust.Wire.Ends
