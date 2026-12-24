import LargeFew.Proof.Use.Once
import LargeFew.Proof.Plan
import LargeFew.Proof.Code
import LargeTables.Proof.Signer.Use.Strong

/-! # The rules of the vault for large groups hold behind the adapter, under a fixed hash -/
noncomputable section
namespace LargeFew
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
open MoulinTables (Name Item Position pickAt firstRank)
open LargeTables (Long)
open LargeTables.Signer (Seen₁ Seen)
open LargeTables.Signer.Using (Abides strongUser PickedAt)
open OutsideTables (After Runs)
variable {p : Profile} {C : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {H : Bytes → Out} {k : Public} {B B' : Book p} {G : Call p → Prop}
  {t : Link p} {s : Seen₁ p.makers}
attribute [local irreducible] pick

/-- What Pick gives under H on the shift y. -/
def pickOn (H : Bytes → Out) (k : Public) (l : Listing p) (i : ℕ) (y : MoulinTables.Plus) : Option Pick :=
  let o (t) := H (take 64 (H (take 64 (H k.pk.encode) ++ l.msg)) ++ w1Encode (p.makers.base.candidate k.1.2 (l.at i).commit y t))
  (firstRank fun t => sampleInBall (H (take 48 (o t)))).map fun t =>
    ⟨take 48 (o t), p.makers.base.chosen k.1.2 (l.at i).commit y t, sampleInBall (H (take 48 (o t)))⟩
theorem pick_fixed {σ : Type} {w : After (Two (fun _ : Bytes => Out) (Ask.Reply (p := p))) σ} (m : w.Mono)
    (hash : ∀ x s (Φ : Out → σ → Prop), Φ (H x) s → w (.inl x) s Φ) {k l e i s} {Φ : Option Pick → σ → Prop}
    (h : w (.inr (.plus e l i)) s fun y s => Φ (pickOn H k l i y) s) : Runs w Φ (pick k l e i) s := by
  refine pick_runs m (fun x r => r = H x) (fun x s Φ a => hash x s Φ (a _ rfl)) (m _ _ _ _ (fun y s z a b o o' ha hb ho => ?_) h)
  subst ha hb
  obtain rfl := funext fun t => (ho t).1
  obtain rfl := funext fun t => (ho t).2
  exact z
theorem pick_chal {l : Listing p} {i y π} (h : pickOn H k l i y = some π) : pickAt (p := p.makers.base) H k l.msg (l.at i).commit y = some π.chal :=
  picked h fun _ => by dsimp only

/-- The adapter beside the monitor of the rules. -/
def behind (Q : ℕ) (H : Bytes → Out) (k : Public) : After (Two (fun _ : Bytes => Out) (Ask.Reply (p := p))) (Link p × Seen₁ p.makers) :=
  fun x u Φ => Abides (strongUser Q H k) (fun r s => Φ r.1 (r.2, s)) (adapt x u.1) u.2
theorem behind_mono : (behind (p := p) Q H k).Mono := fun _ _ _ _ h a => a.mono fun _ _ => h _ _
theorem abides_of {α : Type} {Φ} {c : Code p α} {u} (h : Runs (behind Q H k) Φ c u) : Abides (strongUser Q H k) (fun _ _ => True) (c.serve adapt u.1) u.2 := by
  induction c generalizing u with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih =>
    have h : Abides (strongUser Q H k) (fun r s => Runs (behind Q H k) Φ (f r.1) (r.2, s)) (adapt x u.1) u.2 := h
    exact (Abides.bind_iff _ _ _).2 (h.mono fun r s a => ih _ (u := (Prod.snd r, s)) a)

/-- The name of a coin at the vault. -/
def named (n : Coin p) : Name := n.1.code n.2
theorem named_inj {n m : Coin p} : named n = named m ↔ n = m := ⟨code_injective, congrArg _⟩
/-- The entry of a complete list with no ⊥. -/
def Entered (H : Bytes → Out) (k : Public) (B : Book p) (t : Link p) (s : Seen₁ p.makers) (n : Coin p) (r : Record p) : Prop :=
  ∃ κ picks, t.tossed r.list = some (r.seeds, κ) ∧ s.lists (named n) = some ⟨r.list.inner, picks, r.asked, r.passed⟩ ∧
    picks.length = r.list.positions.length ∧ (∀ i c, picks[i]? = some c → PickedAt H k r.list.inner κ i c s) ∧
    ∀ j, ∀ v ∈ B.called j, v.list = r.list → ∀ (i : ℕ) π, v.picks[i]? = some π → picks[i]? = some (some π.chal)
structure Linked (Cs : Finset p.Signer) (H : Bytes → Out) (k : Public) (B : Book p) (t : Link p) (s : Seen₁ p.makers) : Prop where
  key : ∀ k', B.key = some k' → k' = k
  covers : ∀ a, s.covers a ≠ none ↔ .attempt a ∈ B.made
  faces : ∀ κ, s.faces κ ≠ none ↔ .kit κ ∈ B.made
  coins : ∀ m ∈ s.coins, ∃ n, m = named n ∧ B.records n ≠ none
  commits : ∀ a, (s.commits a ≠ none ↔ ∃ x, (x, a) ∈ B.committed) ∧ (t.sums a ≠ none ↔ ∃ x, (x, a) ∈ B.committed)
  tries : Counted B s.tries
  back : ∀ m e, s.lists m = some e → ∃ n r, m = named n ∧ B.records n = some r
  some : ∀ n r, B.records n = some r → Entered H k B t s n r
  masks : Masked B s.masks
  home : ∀ n r i κ, B.records n = .some r → r.list.At i (.kit κ) → s.home κ = .some (named n, i) ∨ (B.Dead r.list i ∧ B.Left Cs r.list i)

theorem at_inner {l : Listing p} {i y} : l.inner.At i y ↔ l.At i y :=
  ⟨fun ⟨_, a, b⟩ => ⟨(Listing.at_of a).1, (Listing.at_of a).2 ▸ b⟩, fun a => ⟨_, Listing.get_at a.1, a.2⟩⟩
namespace Linked
variable (hs : B.Inv C Cs Q) (ok : Bounded C Cs) (hG : ∀ x, G x → B.Lets C x) (h : Linked Cs H k B t s)
include h
theorem plus {κ l i y o} (g : s.Gives H k (.plus κ l i) y o) : Linked Cs H k B t (s.note (.plus κ l i) y o) :=
  { h with some := fun n r e => let ⟨κ', ps, a, b, c, d, u⟩ := h.some n r e; ⟨κ', ps, a, b, c, fun i c' x => (d i c' x).plus g, u⟩ }
theorem shifts {T} : Linked Cs H k B { t with shifts := T } s := { h with }
/-- A call of H₊. On the seeds of a complete list it reads the table of the vault. -/
theorem plus' {e l i} : behind Q H k (.inr (.plus e l i)) (t, s) fun y u => Linked Cs H k B u.1 u.2 ∧ u.2.lists = s.lists ∧ u.1.tossed = t.tossed ∧
    ∀ κ, t.tossed l = .some (e, κ) → u.2.shifts (κ, l.inner, i) = .some y := by
  simp only [behind, adapt]
  split
  · next e' κ z =>
    split_ifs with x
    · exact ⟨trivial, fun y _ ⟨_, g, v⟩ => v ▸ ⟨h.plus g, rfl, rfl, fun κ' w => by
        cases z.symm.trans w; simp [Seen.note, Seen.after, LargeTables.Ask.use, LargeTables.Ask.up]⟩⟩
    · exact fun _ => ⟨h.shifts, rfl, rfl, fun κ' w => by cases z.symm.trans w; exact (x rfl).elim⟩
  · next z => exact fun _ => ⟨h.shifts, rfl, rfl, fun κ' w => by cases z.symm.trans w⟩
include hs ok hG
theorem home' (q : Next C Cs Q G B B') {n r i κ} (e : B.records n = .some r) (a : r.list.At i (.kit κ)) :
    s.home κ = .some (named n, i) ∨ (B'.Dead r.list i ∧ B'.Left Cs r.list i) := (h.home n r i κ e a).imp id fun u => ⟨hs.dead q u.1, hs.left ok q hG u.2⟩
/-- A move that keeps the records and calls no ideal step. -/
theorem next (q : Next C Cs Q G B B') (a : B'.records = B.records) (b : B'.made = B.made) (c : B'.committed = B.committed) (e : B'.key = B.key)
    (f : ∀ n r j v (i : ℕ) (π : Pick), B.records n = .some r → v ∈ B'.called j → v.list = r.list → v.picks[i]? = .some π → (∃ v' ∈ B.called j, v'.list = r.list ∧ v'.picks[i]? = .some π) ∨
      ∀ x, s.lists (named n) = .some x → x.picks[i]? = .some (.some π.chal)) : Linked Cs H k B' t s := by
  refine ⟨e ▸ h.key, b ▸ h.covers, b ▸ h.faces, a ▸ h.coins, c ▸ h.commits, by simpa only [Counted, c] using h.tries, a ▸ h.back, fun n r x => ?_, h.masks.same a,
    fun n r i κ x y => h.home' hs ok hG q (a ▸ x) y⟩
  obtain ⟨κ, ps, x₁, x₂, x₃, x₄, x₅⟩ := h.some n r (a ▸ x)
  exact ⟨κ, ps, x₁, x₂, x₃, x₄, fun j v u w i π z => (f n r j v i π (a ▸ x) u w z).elim (fun ⟨v', y₁, y₂, y₃⟩ => x₅ j v' y₁ y₂ i π y₃) fun y => y _ x₂⟩
theorem quiet (q : Quiet C Cs Q G B B') : Linked Cs H k B' t s :=
  h.next hs ok hG (.quiet q) q.rest.1 q.rest.2.1 q.rest.2.2.1 q.rest.2.2.2.1 fun _ _ _ v _ _ _ e a b => .inl ⟨v, q.rest.2.2.2.2.2 ▸ e, a, b⟩
theorem marked (q : Next C Cs Q G B B') {j l} (m : Marked B' B j l) (a : B'.records = B.records) (b : B'.made = B.made) (c : B'.committed = B.committed)
    (e : B'.key = B.key) : Linked Cs H k B' t s :=
  h.next hs ok hG q a b c e fun _ _ _ v _ _ _ u w z => (marked_called.1 (m.called ▸ u)).elim (fun y => by simp [y.2, View.picks] at z) fun y => .inl ⟨v, y, w, z⟩
/-- One record changes, and keeps its list and seeds. -/
theorem note {n r r'} {s' : Seen₁ p.makers} (q : Next C Cs Q G B (B.note r')) (hr : B.records n = .some r) (c : r'.list = r.list ∧ r'.seeds = r.seeds)
    (d : s'.covers = s.covers ∧ s'.faces = s.faces ∧ s'.coins = s.coins ∧ s'.commits = s.commits ∧ s'.tries = s.tries ∧ s'.home = s.home ∧ s'.shifts = s.shifts)
    (e : ∀ m, s'.lists m = if m = named n then (s.lists m).map fun x => { x with asked := r'.asked, passed := r'.passed } else s.lists m)
    (u : Masked (B.note r') s'.masks) : Linked Cs H k (B.note r') t s' := by
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇⟩ := d
  have rc (m) : (B.note r').records m = if m = n then .some r' else B.records m := note_records.trans (by rw [c.1, (hs.records n r hr).coin])
  refine ⟨h.key, d₁ ▸ h.covers, d₂ ▸ h.faces, fun m z => ?_, d₄ ▸ h.commits, d₅ ▸ h.tries, fun m x z => ?_, fun m x z => ?_, u, fun m x i κ z y => ?_⟩
  · obtain ⟨n', a, b⟩ := h.coins m (d₃ ▸ z); exact ⟨n', a, by rw [rc]; split_ifs; exacts [nofun, b]⟩
  · rw [e] at z; split_ifs at z with y
    · exact ⟨n, r', y, (rc n).trans (if_pos rfl)⟩
    · obtain ⟨n', x', a, b⟩ := h.back m x z
      exact ⟨n', x', a, (rc n').trans ((if_neg fun w : n' = n => y (w ▸ a)).trans b)⟩
  · rw [rc] at z; split_ifs at z with y
    · cases z; subst y
      obtain ⟨κ, ps, x₁, x₂, x₃, x₄, x₅⟩ := h.some m r hr
      exact ⟨κ, ps, c.1 ▸ c.2 ▸ x₁, by rw [e, if_pos rfl, x₂, c.1]; rfl, c.1 ▸ x₃, c.1 ▸ fun i c' z => by simpa only [PickedAt, d₇] using x₄ i c' z, c.1 ▸ x₅⟩
    · obtain ⟨κ, ps, x₁, x₂, x₃, x₄, x₅⟩ := h.some m x z
      exact ⟨κ, ps, x₁, by rw [e, if_neg (mt named_inj.1 y), x₂], x₃, fun i c' z => by simpa only [PickedAt, d₇] using x₄ i c' z, x₅⟩
  · rw [d₆]; rw [rc] at z; split_ifs at z with y'
    · cases z; rw [c.1] at y ⊢; exact h.home' hs ok hG q (y' ▸ hr) y
    · exact h.home' hs ok hG q z y
theorem complete {j l e named'} (ht : B.Joins j l) (ag : (B.marked j l).Agreed Cs (base l)) (hb : B.barred l = none) :
    Abides (strongUser Q H k) (fun _ s => Abides (strongUser Q H k) (fun (κ : Digest) s => Linked Cs H k (B.completed Cs j l e named')
      { t with tossed := update t.tossed l (.some (update (B.known Cs l named') j e, κ)) } s) (LargeTables.vault (.complete l.inner)) s)
      (LargeTables.vault (.coin l.inner.coin)) s := by
  have un := hs.untossed ht.coin
  have q : Next C Cs Q G B (B.completed Cs j l e named') := .complete ht ag hb
  refine ⟨fun z => ?_, fun _ _ ⟨o₀, _, z⟩ => z ▸ ⟨⟨.inl rfl, by_contra fun z => ?_, ht.valid.short.trans longest_le, ht.valid.nodup, fun x hx => ?_⟩,
    fun κ _ ⟨o, ⟨len, g⟩, z⟩ => ?_⟩⟩
  · obtain ⟨n, a, b⟩ := h.coins _ z; exact b (named_inj.1 a ▸ un)
  · obtain ⟨x, z⟩ := Option.ne_none_iff_exists'.1 z
    obtain ⟨n, r, a, b⟩ := h.back _ x z; rw [← named_inj.1 a, un] at b; cases b
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨lt, rfl⟩ := Listing.at_of (l := l) hi
    have f₁ := ht.items _ (Listing.at_attempt lt).mem; have f₂ := ht.items _ (Listing.at_kit lt).mem
    obtain ⟨m₁, -, m₃⟩ := hs.joins ok ht lt
    refine ⟨(h.commits _).1.2 ⟨_, m₁⟩, (h.faces _).2 m₃, h.masks.free hs ok f₂, fun m x i' y z₁ z₂ z₃ => ?_⟩
    obtain ⟨n, r, rfl, hr⟩ := h.back m x z₁
    obtain ⟨κ, ps, -, w, -⟩ := h.some n r hr
    cases w.symm.trans z₁
    obtain ⟨lt', rfl⟩ := Listing.at_of (l := r.list) z₂
    have F := hs.records n r hr
    exact Dead.passed (z₃.elim (fun z => (hs.earlier ok f₁ F.complete (z ▸ Listing.at_attempt lt')).1)
      fun z => (hs.earlier ok f₂ F.complete (z ▸ Listing.at_kit lt')).1) (F.coin ▸ hr)
  · subst z
    have ix {κ} := LargeTables.Signer.Using.idx_kit (l := l.inner) ht.valid.nodup (κ := κ)
    have e₁ : (B.completed Cs j l e named').key = B.key := by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]
    have e₂ : (B.completed Cs j l e named').made = B.made := by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]
    have e₃ : (B.completed Cs j l e named').committed = B.committed := by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]
    refine ⟨by rw [e₁]; exact h.key, by rw [e₂]; exact h.covers, by rw [e₂]; exact h.faces, fun m z => ?_, by rw [e₃]; exact h.commits, by unfold Counted; rw [e₃]; exact h.tries, fun m x z => ?_, fun m r z => ?_,
      h.masks.note (n := l.coin) (r' := ⟨l, update (B.known Cs l named') j e, fun _ => none, 0, none⟩) (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]) (.inl ⟨un, rfl⟩),
      fun m r i κ' z y => ?_⟩
    · rcases z with z | z
      · exact ⟨l.coin, z, by rw [completed_records, if_pos rfl]; nofun⟩
      · obtain ⟨n, a, b⟩ := h.coins m z; exact ⟨n, a, by rw [completed_records]; split_ifs; exacts [nofun, b]⟩
    · by_cases a : m = named l.coin
      · exact ⟨l.coin, _, a, completed_records.trans (if_pos rfl)⟩
      · obtain ⟨n, r, b, c⟩ := h.back m x ((update_of_ne a ..).symm.trans z)
        exact ⟨n, r, b, completed_records.trans ((if_neg fun w : n = l.coin => a (w ▸ b)).trans c)⟩
    · have old {j' v} (w : v ∈ (B.completed Cs j l e named').called j') {i : ℕ} {π} (z : v.picks[i]? = .some π) : v ∈ B.called j' :=
        (marked_called.1 (marked_completed.called ▸ w)).resolve_left fun y => by simp [y.2, View.picks] at z
      rw [completed_records] at z; split_ifs at z with a
      · cases z
        refine ⟨κ, o.map (·.2), by simp, by rw [a]; exact update_self .., (List.length_map ..).trans len, fun i c w x hx => ?_, fun j' v w y i π z => ?_⟩
        · obtain ⟨d, u, rfl⟩ : ∃ d, o[i]? = .some d ∧ d.2 = c := by simpa using w
          exact ⟨d.1, by simp [Seen.note, Seen.after, LargeTables.Ask.use, LargeTables.Ask.up, u], (g i x d hx u).1⟩
        · rcases hs.stepped j' v (old w z) (View.steps_ne (List.getElem?_eq_some_iff.1 z).1) with ⟨b, c, -⟩ | ⟨r, b, -⟩
          · rw [show v.list = l from y, hb] at c; cases c
          · rw [show v.list = l from y, un] at b; cases b
      · obtain ⟨κ', ps, x₁, x₂, x₃, x₄, x₅⟩ := h.some m r z
        have ne : r.list.coin ≠ l.coin := (hs.records m r z).coin ▸ a
        refine ⟨κ', ps, (update_of_ne (fun e => ne (congrArg _ e)) ..).trans x₁, (update_of_ne (mt named_inj.1 a) ..).trans x₂, x₃, fun i c w x hx => ?_,
          fun j' v w y i π z => x₅ j' v (old w z) y i π z⟩
        obtain ⟨y, b₁, b₂⟩ := x₄ i c w x hx
        exact ⟨y, (if_neg fun u => ne (named_inj.1 (congrArg MoulinTables.Listing.coin u.2))).trans b₁, b₂⟩
    · show ((l.inner.positions.map (·.kit)).idxOf? κ').elim (s.home κ') (fun i => Option.some (named l.coin, i)) = _ ∨ _
      rw [completed_records] at z; split_ifs at z with a
      · cases z; exact .inl (by rw [ix.1 i (at_inner.2 y), a]; rfl)
      · by_cases b : .kit κ' ∈ l.items
        · have := hs.earlier ok (ht.items _ b) (hs.records m r z).complete y
          exact .inr ⟨hs.dead q this.1, hs.left ok q hG (this.2 _ rfl)⟩
        · rw [ix.2 b]; exact h.home' hs ok hG q z y
end Linked

theorem corrupt_le (ok : Bounded C Cs) (x a) : #(corrupt C x a) ≤ p.f :=
  (card_le_card_of_injOn (p.maker x a) (fun _ m => (mem_filter.1 m).2) (ok.1.distinct x a).injOn).trans ok.2.1
theorem asks_strong (ok : Bounded C Cs) (hG : ∀ x, G x → B.Lets C x) (hs : B.Inv C Cs Q) {u} (h : Linked Cs H k B u.1 u.2) :
    Asks C Cs Q G (behind Q H k) (fun B u => Linked Cs H k B u.1 u.2) B u where
  quiet _ q := h.quiet hs ok hG q
  key _ _ := ⟨trivial, fun r _ ⟨_, g, e⟩ => e ▸ { h with
    key := fun k' z => g.elim (fun g => by cases g.symm.trans z) fun g => Option.some.inj (z.symm.trans g), masks := h.masks.same rfl }⟩
  nonce a _ m := ⟨by_contra fun z => m ((h.covers a).1 z), fun _ _ ⟨_, _, e⟩ => e ▸ { h with
    covers := fun a' => by have := h.covers a'; by_cases z : a' = a <;> simp_all [Seen.note, Seen.after, LargeTables.Ask.use]
    faces := fun _ => (h.faces _).trans (by simp), masks := h.masks.same rfl }⟩
  kit κ _ m := ⟨by_contra fun z => m ((h.faces κ).1 z), fun _ _ ⟨_, _, e⟩ => e ▸ { h with
    faces := fun a' => by have := h.faces a'; by_cases z : a' = κ <;> simp_all [Seen.note, Seen.after, LargeTables.Ask.use]
    covers := fun _ => (h.covers _).trans (by simp), masks := h.masks.same rfl }⟩
  commit x a split _ b c d := by
    have cm := Counted.commit (B' := { B with committed := insert (x, a) B.committed }) h.tries rfl
    have names (a') : (∃ x', (x', a') ∈ insert (x, a) B.committed) ↔ a' = a ∨ ∃ x', (x', a') ∈ B.committed := by simp [exists_or]
    simp only [behind, adapt]
    split_ifs with z
    · have new : ¬ ∃ x, (x, a) ∈ B.committed := fun e => (h.commits a).2.2 e z
      rw [if_neg new] at cm
      refine ⟨⟨(h.covers a).2 ((hs.handed _ _ b.choose_spec).made (.attempt a) c), by_contra fun e => new ((h.commits a).1.1 e), h.tries.lt hs.toStocked b c new,
        ⟨corrupt_le ok x a, LargeTables.Split.fixed_sums ok.1.base (corrupt_le ok x a) split a⟩, LargeTables.Signer.Using.wide ok.1.base (corrupt_le ok x a) _ a⟩,
        fun _ _ ⟨_, _, e⟩ => e ▸ { h with commits := fun a' => ?_, tries := cm, masks := h.masks.same rfl }⟩
      have := h.commits a'
      by_cases z : a' = a <;> simp_all [Seen.note, Seen.after, LargeTables.Ask.use]
    · have old := (h.commits a).2.1 z
      rw [if_pos old] at cm
      refine fun _ => { h with commits := fun a' => ?_, tries := cm, masks := h.masks.same rfl }
      have := h.commits a'
      by_cases z : a' = a <;> simp_all
  plus _ _ _ := behind_mono _ _ _ _ (fun _ _ => And.left) h.plus'
  list _ _ _ a b _ := h.marked hs ok hG (.list a b) marked_listed (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]) (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks])
    (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]) (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks])
  complete j l named _ a b c e := (Abides.seq_iff _ _ _).2 ((h.complete hs ok hG (e := e) a b c).mono fun _ _ a => (Abides.seq_iff _ _ _).2 a)
  voided _ _ _ a b c _ := h.marked hs ok hG (.voided a b c) marked_voided (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]) (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks])
    (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]) (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks])
  step k' j n v e numbers count said hk ht he g := by
    obtain rfl := h.key k' hk
    have op := hs.opened _ _ _ ht.list
    refine (runs_mapM behind_mono _ (fun rest d u' => Linked Cs H k' B u'.1 u'.2 ∧ rest = List.range' (v.picks.length + d.length) (count - d.length) ∧
      ∀ r, B.records n = some r → r.list = v.list → ∀ x, u'.2.lists (named n) = some x → ∀ (i : ℕ) (π : Pick), d[i]? = some (some π) →
        x.picks[v.picks.length + i]? = some (some π.chal)) (fun a rest d u' ⟨h', ha, old⟩ => ?_) _ [] u ⟨h, rfl, by simp⟩).mono behind_mono
      fun c u' ⟨h', _, new⟩ => ⟨fun _ => h'.quiet hs ok hG .close, fun picks ec a b => ?_⟩
    · obtain ⟨w, hw⟩ : ∃ w, count - d.length = w + 1 := Nat.exists_eq_succ_of_ne_zero fun z => by simp [z] at ha
      rw [hw, List.range'_succ] at ha
      obtain ⟨rfl, rfl⟩ := List.cons.inj ha
      refine pick_fixed behind_mono (fun _ _ _ a _ e => e ▸ a) (behind_mono _ _ _ _ (fun y u'' ⟨h'', ls, ts, sh⟩ => ⟨h'', ?_, fun r hr al x hx i π z => ?_⟩) h'.plus')
      · simp only [List.length_append, List.length_singleton]; congr 1; omega
      rcases lt_or_ge i d.length with lt | ge
      · exact old r hr al x (ls ▸ hx) i π (by rwa [List.getElem?_append_left lt] at z)
      obtain ⟨rfl, z'⟩ : i = d.length ∧ pickOn H k' v.list (v.picks.length + d.length) y = some π := by
        rw [List.getElem?_append_right ge, List.getElem?_singleton] at z; split_ifs at z with w
        exact ⟨by omega, Option.some.inj z⟩
      obtain ⟨κ, ps, x₁, x₂, x₃, x₄, -⟩ := h''.some n r hr
      cases x₂.symm.trans hx
      have es : e = r.seeds := Option.some.inj (he.symm.trans (hs.seeds_of (op.coin ▸ hr) al (hs.seeded _ _ _ ht.list ht.seeds)))
      have lt : v.picks.length + d.length < v.list.positions.length := by have := ht.room; omega
      have lt' : v.picks.length + d.length < ps.length := by rw [x₃, al]; exact lt
      obtain ⟨y', c, d'⟩ := x₄ _ _ (List.getElem?_eq_getElem lt') (v.list.at _) (by rw [al]; exact Listing.get_at lt)
      rw [al, sh κ (by rw [← ts, es, ← al]; exact x₁)] at c; cases c
      rw [List.getElem?_eq_getElem lt', d', al]; exact congrArg some (pick_chal z')
    · refine h'.next hs ok hG (.step (s := ⟨numbers, picks, said⟩) ht a b g) (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]) (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks])
        (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]) (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]) fun m r j' v' i π hr w al z => ?_
      rcases stepped_called.1 w with ⟨rfl, rfl⟩ | w
      swap; · exact .inl ⟨v', w, al, z⟩
      rw [View.next_picks] at z
      rcases lt_or_ge i v.picks.length with lt | ge
      · exact .inl ⟨v, op.called (View.steps_ne lt), al, by rwa [List.getElem?_append_left lt] at z⟩
      · obtain rfl : m = n := by rw [← (hs.records m r hr).coin, ← al]; exact op.coin
        rw [List.getElem?_append_right ge] at z
        refine .inr fun x hx => ?_
        have := new r hr al.symm x hx (i - v.picks.length) π (by rw [List.nil_append, ← ec, List.getElem?_map, z]; rfl)
        rwa [Nat.add_sub_cancel' ge] at this
  number n r i π _ hr a := by
    obtain ⟨lt, fit, nl⟩ := hs.masking hr a
    obtain ⟨κ, ps, -, x₂, -⟩ := h.some n r hr
    obtain rfl := (hs.records n r hr).coin
    refine ⟨⟨fit, h.masks.next hs ok hr a, ⟨r.list.inner, ps, r.asked, r.passed⟩, i, (h.home _ r i _ hr (Listing.at_kit lt)).resolve_right fun e => nl e.2, x₂,
      _, Listing.get_at lt, rfl, rfl⟩, fun D _ ⟨_, _, e⟩ => e ▸ h.note hs ok hG (.number hr a) hr ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun m => ?_)
      (h.masks.number hs ok hr a)⟩
    show u.2.lists m = _
    split_ifs with w
    · rw [w, x₂]; rfl
    · rfl
  ask r v y _ hr hy a := by
    have F := hs.records _ r hr
    have lt := (hs.within hr hy).1
    obtain ⟨κ, ps, -, x₂, -, -, x₅⟩ := h.some _ r hr
    have hm : u.2.home (r.list.at r.asked).kit = some (named v.list.coin, r.asked) :=
      (h.home _ r _ _ hr (Listing.at_kit lt)).resolve_right fun e => hs.alive hr (.inl a.2.2.2.1) e.1
    obtain ⟨j, m⟩ := (hs.sized F.complete).2.1
    obtain ⟨v', b₁, b₂, b₃⟩ := F.numbers _ y hy j m
    refine ⟨⟨h.masks.value _ r _ y hr hy, ⟨r.list.inner, ps, r.asked, r.passed⟩, ⟨hm.trans (by rw [← F.coin]; rfl), by rw [← F.coin] at x₂; exact x₂, _,
      Listing.get_at lt, rfl, rfl⟩, a.2.2.2.1, x₅ j v' b₁ b₂ _ _ b₃⟩, fun z s' ⟨o, _, e⟩ => ?_⟩
    refine h.note hs ok hG (.ask (b := (z.map (· + (u.1.sums (r.list.at r.asked).attempt).getD 0)).isSome) hr a) hr ⟨rfl, rfl⟩
      (e ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun m => ?_) (e ▸ h.masks.note (n := r.list.coin) rfl (.inr ⟨r, F.coin ▸ hr, rfl, rfl⟩))
    subst e
    by_cases w : m = named v.list.coin
    · cases z <;> simp [Seen.note, Seen.after, LargeTables.Ask.use, LargeTables.Ask.up, hm, w, x₂]
    · simp [Seen.note, Seen.after, LargeTables.Ask.use, LargeTables.Ask.up, hm, w, Ne.symm w]

theorem stepKeeps : StepKeeps := fun p C Cs Q A H k ok => Abides.keeps (P := fun _ _ => True) <| (Abides.map_iff _ _ _).2 <| abides_of (u := ({}, {})) <|
  around_runs ok behind_mono (fun B u => Linked Cs H k B u.1 u.2) (fun _ _ _ h _ _ => h) (fun _ _ _ g hs => asks_strong ok g hs) A
    ⟨by simp, by simp, by simp, by simp, by simp, ⟨∅, by simp, rfl⟩, by simp, by simp, ⟨by simp, by simp⟩, by simp⟩

end LargeFew
