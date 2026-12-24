import LargeFew.Proof.Use.Local

/-! # The invariant of the book under the gates of the functionality, and what follows from it -/
noncomputable section
namespace LargeFew
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position Fit)
variable {p : Profile}
namespace Book
variable (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (B : Book p)

/-- The item lies in a pool that j has taken, or can no longer take. -/
def Held (j : p.Signer) (y : Item) : Prop := ∃ x, B.Past Cs j x ∧ B.Full C x ∧ x.Has y
/-- An earlier position of the complete list has passed. -/
def Dead (l : Listing p) (i : ℕ) : Prop := ∃ r, B.records l.coin = some r ∧ r.list = l ∧ ∃ k < i, r.passed = some k
/-- All honest signers of the list have listed, and there is one. -/
def Complete (l : Listing p) : Prop := (∃ j, base l ∈ B.called j) ∧ B.Agreed Cs (base l)
/-- The seeds of the view have passed the gate at j. -/
def Seeded (j : p.Signer) (v : View p) : Prop :=
  (∃ b, B.barred v.list = some b ∧ j ≠ b) ∨ ∃ r, B.records v.list.coin = some r ∧ r.list = v.list ∧ v.seeds = some r.seeds
/-- The record of a complete list with no ⊥. -/
structure Filed (n : Coin p) (r : Record p) : Prop where
  (coin : r.list.coin = n) (complete : B.Complete Cs r.list) (named : B.barred r.list = none)
  seeds : ∀ j ∉ r.list.signers ∩ Cs, r.seeds j = B.shown r.list j
  numbers : ∀ i y, r.numbers i = some y → ∀ j ∈ r.list.signers \ Cs, ∃ v ∈ B.called j, v.list = r.list ∧ v.picks[i]? = some y.1
  asked : ∀ i < r.asked, ∃ v, v.list = r.list ∧ B.Agreed Cs v ∧ i < v.answered ∧ ∀ i' < v.answered, (r.numbers i').map (·.2) = v.told[i']?
  passed : ∀ i, r.passed = some i → i + 1 = r.asked
/-- The records, under every gate. -/
structure Logged : Prop extends Local Cs B where
  records : ∀ n r, B.records n = some r → B.Filed Cs n r
  recorded : ∀ l, B.Complete Cs l → B.barred l = none → ∃ r, B.records l.coin = some r ∧ r.list = l
  barred : ∀ l b, B.barred l = some b → b ∈ l.signers \ Cs
/-- **The invariant.** -/
structure Inv : Prop extends Stocked C Q B, Logged Cs B where
  marks : ∀ j y, B.mark j y ≠ .spent → B.Held C Cs j y
  full : ∀ j n, B.Owns j n → B.Full C n.1
  holds : ∀ j n y, B.In j n y → ∃ o, B.lists j n = some o ∧ y ∈ o.list.items
  bound : ∀ j n o, B.lists j n = some o → ∀ i < o.list.positions.length, B.mark j (.attempt (o.list.at i).attempt) = .listed n ∧
    B.mark j (.kit (o.list.at i).kit) = if i < o.picks.length then .masked n else .listed n
  masked : ∀ j, ∀ v ∈ B.called j, ∀ i < v.picks.length, B.mark j (.kit (v.list.at i).kit) = .masked v.list.coin ∨ B.mark j (.kit (v.list.at i).kit) = .spent
  oneMask : ∀ j, ∀ v ∈ B.called j, ∀ v' ∈ B.called j, ∀ i < v.picks.length, ∀ i' < v'.picks.length, (v.list.at i).kit = (v'.list.at i').kit → v.list = v'.list
  held : ∀ j l i y, base l ∈ B.called j → l.At i y → B.mark j y = .spent ∨ B.In j l.coin y ∨ B.Dead l i
  twice : ∀ j l l' i i' y, base l ∈ B.called j → base l' ∈ B.called j → l ≠ l' → l.At i y → l'.At i' y → B.Dead l i ∨ B.Dead l' i'
  seeded : ∀ j n o, B.lists j n = some o → o.seeds ≠ none → B.Seeded j o
  stepped : ∀ j, ∀ v ∈ B.called j, v.steps ≠ [] → B.Seeded j v
  signed : ∀ m ∈ B.signed, ∃ l, l.msg = m ∧ B.Complete Cs l
/-- A record keeps what it holds. -/
structure _root_.LargeFew.Record.Le (r r' : Record p) : Prop where
  (list : r'.list = r.list) (seeds : r'.seeds = r.seeds) (numbers : ∀ i y, r.numbers i = some y → r'.numbers i = some y) (asked : r.asked ≤ r'.asked)
  passed : ∀ k, r.passed = some k → r'.passed = some k
/-- An honest signer has left the list l, and did not mask at i. -/
def Left (l : Listing p) (i : ℕ) : Prop :=
  ∃ j ∈ l.signers \ Cs, base l ∈ B.called j ∧ B.lists j l.coin = none ∧ ∀ v ∈ B.called j, v.list = l → v.picks.length ≤ i

variable {C Cs Q B} {G : Call p → Prop} {B' : Book p} {j k : p.Signer} {n m : Coin p} {o v : View p} {y : Item} {l l' : Listing p} {r : Record p} {i : ℕ}
theorem _root_.LargeFew.Record.Le.rfl : r.Le r := ⟨.refl _, .refl _, fun _ _ => id, le_rfl, fun _ => id⟩
theorem Held.next (a : B.Held C Cs j y) (q : Next C Cs Q G B B') : B'.Held C Cs j y := let ⟨x, b, c, d⟩ := a; ⟨x, b.next q, c.next q, d⟩
theorem Complete.next (a : B.Complete Cs l) (q : Next C Cs Q G B B') : B'.Complete Cs l := ⟨a.1.imp fun j e => q.called j e, a.2.next q⟩
theorem Dead.passed (a : B.Dead l i) (hr : B.records l.coin = some r) : ∃ k < i, r.passed = some k := by
  obtain ⟨r', e, -, b⟩ := a; cases hr.symm.trans e; exact b

namespace Logged
variable (h : B.Logged Cs)
include h
theorem signs (a : B.Complete Cs l) : #l.signers = p.T ∧ (l.signers \ Cs).Nonempty ∧ l.Valid :=
  let ⟨j, e⟩ := a.1; have b := h.past e
  ⟨b.sized.1, ⟨j, b.member⟩, (h.listed j l e).1⟩
/-- A coin has one complete list. -/
theorem one_list (a : B.Complete Cs l) (b : B.Complete Cs l') (e : l.coin = l'.coin) : l = l' :=
  let ⟨j, m⟩ := (h.signs a).2.1
  h.toLocal.once (a.2 j m) (b.2 j (by simpa only [Listing.signers, ← e] using m)) e
theorem aligned (hr : B.records l.coin = some r) (a : B.Complete Cs l) : r.list = l := h.one_list (h.records _ r hr).complete a (h.records _ r hr).coin
/-- The coin of a list that a signer may join has no complete list. -/
theorem incomplete (t : n ∈ B.coins j) (a : B.Complete Cs l) : l.coin ≠ n := fun e =>
  h.toLocal.fresh t (a.2 j (by have := (h.owns j n (.inl t)).member; rwa [← e] at this)) e
theorem untossed (t : n ∈ B.coins j) : B.records n = none := by
  by_contra e; obtain ⟨r, e⟩ := Option.ne_none_iff_exists'.1 e
  exact h.incomplete t (h.records _ r e).complete (h.records _ r e).coin
theorem within (hr : B.records n = some r) {y} (e : r.numbers i = some y) : i < r.list.positions.length ∧ Fit y.1.chal := by
  obtain ⟨j, m⟩ := (h.signs (h.records n r hr).complete).2.1
  obtain ⟨v, a, b, c⟩ := (h.records n r hr).numbers i y e j m
  have := (h.views j v a).2.1
  exact ⟨b ▸ (List.getElem?_eq_some_iff.1 c).1.trans_le this.short, this.fit _ (List.mem_of_getElem? c)⟩
theorem left_unnumbered (hr : B.records n = some r) (a : B.Left Cs r.list i) : r.numbers i = none := by_contra fun z => by
  obtain ⟨y, z⟩ := Option.ne_none_iff_exists'.1 z
  obtain ⟨j, s, -, -, b⟩ := a
  obtain ⟨v, c, d, e⟩ := (h.records n r hr).numbers i y z j s
  exact (b v c d).not_gt (List.getElem?_eq_some_iff.1 e).1
end Logged
theorem Logged.first : Logged Cs ({} : Book p) := by refine ⟨.first, ?_, ?_, ?_⟩ <;> simp [Complete]

namespace Inv
variable (h : B.Inv C Cs Q)
include h
theorem sized (a : B.Complete Cs l) : #l.signers = p.T ∧ (l.signers \ Cs).Nonempty ∧ l.Valid ∧ B.Full C l.coin.1 :=
  let ⟨j, e⟩ := a.1; have b := h.past e
  ⟨b.sized.1, ⟨j, b.member⟩, (h.listed j l e).1, h.full j _ (.inr ⟨l, e, rfl⟩)⟩
/-- **A barred signer has no seeds on its list.** -/
theorem not_seeded {b} (e : B.barred v.list = some b) : ¬ B.Seeded b v := by
  rintro (⟨b', a, c⟩ | ⟨r, a, c, -⟩)
  · exact c (Option.some.inj (e.symm.trans a))
  · have := (h.records _ r a).named; rw [c, e] at this; cases this
/-- A view with a step on which all have called lies on a complete list with no ⊥, and holds its seeds. -/
theorem agreed_record (a : ∀ j ∈ l.signers \ Cs, ∃ v ∈ B.called j, v.list = l ∧ v.steps ≠ []) (e : v ∈ B.called j) (el : v.list = l) (s : v.steps ≠ []) :
    ∃ r, B.records l.coin = some r ∧ r.list = l ∧ v.seeds = some r.seeds := by
  subst el
  refine (h.stepped j v e s).resolve_left fun ⟨b, u, _⟩ => ?_
  obtain ⟨v', w, x, z⟩ := a b (h.barred _ b u)
  exact h.not_seeded (x ▸ u) (h.stepped b v' w z)
theorem seeds_of (hr : B.records v.list.coin = some r) (e : r.list = v.list) (s : B.Seeded j v) : v.seeds = some r.seeds := by
  rcases s with ⟨b, u, -⟩ | ⟨r', a, -, c⟩
  · have := (h.records _ r hr).named; rw [e, u] at this; cases this
  · cases hr.symm.trans a; exact c
variable (ok : Bounded C Cs)
include ok
theorem same_pool {x x' : p.Req} (s : Sized x) (f : B.Full C x) (s' : Sized x') (f' : B.Full C x') (e : x.Has y) (e' : x'.Has y) : x' = x :=
  let ⟨a, m⟩ := exists_honest ok.1 ok.2.1 s'; h.toStocked.same_request ok.1 ok.2.1 s f (f'.1 a m) e e'
/-- The items of a list belong to its pool. -/
theorem has_items (o : B.Owns j l.coin) (val : l.Valid) (e : y ∈ l.items) : l.coin.1.Has y := by
  obtain ⟨a, b⟩ := h.toStocked.fits ok.1 ok.2.1 (h.owns j _ o).sized (h.full j _ o)
  obtain ⟨i, lt, e⟩ := Listing.mem_items.1 e
  have := b.fits.has (val.pairs _ (Listing.at_mem lt))
  rcases e with rfl | rfl; exacts [this.1, this.2]
theorem listed_held (a : base l ∈ B.called j) (e : y ∈ l.items) : B.Held C Cs j y :=
  have o : B.Owns j l.coin := .inr ⟨l, a, rfl⟩
  ⟨_, h.owns j _ o, h.full j _ o, h.has_items ok o (h.listed j l a).1 e⟩
/-- A signer that holds an item of a list belongs to the set of this list. -/
theorem member (a : base l ∈ B.called k) (b : B.Held C Cs j y) (e : y ∈ l.items) : j ∈ l.signers \ Cs := by
  obtain ⟨x, c, d, f⟩ := b
  have o : B.Owns k l.coin := .inr ⟨l, a, rfl⟩
  rw [Listing.signers, h.same_pool ok c.sized d (h.owns k _ o).sized (h.full k _ o) f (h.has_items ok o (h.listed k l a).1 e)]
  exact c.member
/-- A pool that j may take holds no item that j holds. -/
theorem new_pool {x} (t : B.Takes j x) (f : B.Full C x) (e : x.Has y) : ¬ B.Held C Cs j y := fun ⟨x', a, b, c⟩ => by
  obtain rfl := h.same_pool ok a.sized b t.2.1 f c e
  obtain ⟨y, u, v⟩ := t.2.2.1
  exact a.used y u v
/-- A free item is dead in each complete list. If it is the kit, it has no number there, and its holder has left. -/
theorem earlier (f : B.mark j y = .free) (a : B.Complete Cs l) (e : l.At i y) : B.Dead l i ∧ ∀ κ, y = .kit κ → B.Left Cs l i := by
  obtain ⟨k, b⟩ := a.1
  have s := h.member ok b (h.marks j y (by simp [f])) e.mem
  have c := a.2 j s
  refine ⟨by simpa [f, In] using h.held j _ i y c e, fun κ z => ⟨j, s, c, by_contra fun u => ?_, fun v u w => not_lt.1 fun lt => ?_⟩⟩
  · obtain ⟨o, u⟩ := Option.ne_none_iff_exists'.1 u
    have b := h.opened _ _ o u
    have ol : o.list = l := h.toLocal.once b.listed c b.coin
    have := (h.bound _ _ o u i (ol ▸ e.1)).2
    subst z; rw [ol, ← e.kit, f] at this; split_ifs at this
  · have := h.masked j v u i lt
    subst z; rw [w, ← e.kit, f] at this; simp at this
/-- **An item of two complete lists is dead in one of them.** -/
theorem live_once (a : B.Complete Cs l) (b : B.Complete Cs l') (ne : l ≠ l') {i'} (e : l.At i y) (e' : l'.At i' y) : B.Dead l i ∨ B.Dead l' i' := by
  obtain ⟨j, s⟩ := (h.sized a).2.1
  obtain ⟨k, c⟩ := b.1
  exact h.twice j l l' i i' y (a.2 j s) (b.2 j (h.member ok c (h.listed_held ok (a.2 j s) e.mem) e'.mem)) ne e e'
/-- **A kit shows its number at one position of one list.** -/
theorem one_number {r' i' π y'} (hr : B.records n = some r) (a : ∀ j ∈ r.list.signers \ Cs, ∃ v ∈ B.called j, v.list = r.list ∧ v.picks[i]? = some π)
    (hr' : B.records m = some r') (e : r'.numbers i' = some y') (z : (r.list.at i).kit = (r'.list.at i').kit) : m = n ∧ i' = i := by
  have F := h.records n r hr; have F' := h.records m r' hr'
  obtain ⟨j, s⟩ := (h.sized F.complete).2.1
  obtain ⟨v, b, c, d⟩ := a j s
  have lt : i < r.list.positions.length := c ▸ (List.getElem?_eq_some_iff.1 d).1.trans_le (h.views j v b).2.1.short
  have at' : r'.list.At i' (.kit (r.list.at i).kit) := z ▸ Listing.at_kit (h.within hr' e).1
  obtain ⟨k, u⟩ := F'.complete.1
  obtain ⟨v', b', c', d'⟩ := F'.numbers i' y' e j (h.member ok u (h.listed_held ok (F.complete.2 j s) (Listing.at_kit lt).mem) at'.mem)
  have el : r.list = r'.list := c ▸ c' ▸ h.oneMask j v b v' b' i (List.getElem?_eq_some_iff.1 d).1 i' (List.getElem?_eq_some_iff.1 d').1 (c ▸ c' ▸ z)
  exact ⟨by rw [← F'.coin, ← el, F.coin], at'.unique (h.sized F'.complete).2.2.1.nodup (by rw [← el]; exact Listing.at_kit lt)⟩
end Inv
theorem Inv.first : Inv C Cs Q ({} : Book p) := by
  refine ⟨.first, .first, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Owns, In, Complete]
end Book

end LargeFew
