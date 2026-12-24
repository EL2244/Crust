import OutsideTables.Proof.Use.Back

/-! # What holds of the book under the gates of the functionality -/
noncomputable section
namespace OutsideTables
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position Fp)
variable {p : Profile}
namespace Book
variable (Cs : Finset p.Holder) (B : Book p)

/-- An earlier position of the complete list has passed. -/
def Dead (l : Listing p) (i : ℕ) : Prop := ∃ r, B.records l.coin = some r ∧ r.list = l ∧ ∃ k < i, r.verdicts k = some true
def Made : Item → Prop | .attempt a => a ∈ B.committed | .kit κ => .kit κ ∈ B.made | .coin _ => True
/-- The record of a complete list. -/
structure Filed (n : Name) (r : Record p) : Prop where
  (coin : r.list.coin = n) (one : ∃ j, .list r.list ∈ B.called j) (agreed : B.Agreed Cs r.list (.list r.list))
  masks : ∀ i y, r.masks i = some y → B.Agreed Cs r.list (.mask r.list i y.1)
  verdicts : ∀ i, r.verdicts i ≠ none → ∃ y, r.masks i = some y ∧ B.Agreed Cs r.list (.answer r.list i y.1 y.2)
structure Sound : Prop extends Local Cs B where
  committed : ∀ a ∈ B.committed, .attempt a ∈ B.made
  stock : ∀ j y, B.mark j y ≠ .spent → B.Made y
  stocked : ∀ j l, .list l ∈ B.called j → ∀ y ∈ l.items, B.Made y
  held : ∀ j l i y, .list l ∈ B.called j → l.At i y → B.mark j y = .spent ∨ B.In j l.coin y ∨ B.Dead l i
  records : ∀ n r, B.records n = some r → B.Filed Cs n r
  seeds : ∀ j n o e, B.lists j n = some o → o.seeds = some e → ∃ r, B.records n = some r ∧ r.list = o.list ∧ r.named ∧ r.seeds = e
  refused : ∀ j n o, B.lists j n = some o → ∀ i ∈ o.refused, ∃ r, B.records n = some r ∧ r.list = o.list ∧ r.verdicts i = some false
  filed : ∀ j l i π, .mask l i π ∈ B.called j → ∃ r, B.records l.coin = some r ∧ r.list = l ∧ r.named
  ordered : ∀ j l i π v, .answer l i π v ∈ B.called j → ∀ k < i, ∃ r, B.records l.coin = some r ∧ r.verdicts k = some false
  signed : ∀ m ∈ B.signed, ∃ l j, l.msg = m ∧ .list l ∈ B.called j ∧ B.Agreed Cs l (.list l)
/-- A record keeps what it holds. -/
def _root_.OutsideTables.Record.Le (r r' : Record p) : Prop := r'.list = r.list ∧ r'.named = r.named ∧ r'.seeds = r.seeds ∧
  (∀ i b, r.verdicts i = some b → r'.verdicts i = some b) ∧ ∀ i y, r.masks i = some y → r'.masks i = some y
structure Grows (B' : Book p) : Prop where
  (made : B.made ⊆ B'.made) (committed : B.committed ⊆ B'.committed) (records : ∀ n r, B.records n = some r → ∃ r', B'.records n = some r' ∧ r.Le r')

variable {Cs B} {Q : ℕ} {G : Call p → Prop} {B' : Book p} {j k : p.Holder} {n m : Name} {o : Open p} {y : Item} {l : Listing p} {r : Record p} {i : ℕ}
theorem _root_.OutsideTables.Record.Le.rfl : r.Le r := ⟨.refl _, .refl _, .refl _, fun _ _ => id, fun _ _ => id⟩
theorem Grows.note {r'} (a : B.made ⊆ B'.made) (b : B.committed ⊆ B'.committed) (e : B'.records = update B.records n (some r'))
    (h : ∀ r, B.records n = some r → r.Le r') : B.Grows B' := ⟨a, b, fun m r z => by
  rw [e, update_apply]; split_ifs with x
  exacts [⟨r', rfl, h r (x ▸ z)⟩, ⟨r, z, .rfl⟩]⟩
theorem Made.grows (a : B.Made y) (g : B.Grows B') : B'.Made y := by cases y; exacts [g.committed a, g.made a, trivial]
theorem Dead.grows (a : B.Dead l i) (g : B.Grows B') : B'.Dead l i :=
  let ⟨r, b, c, k, d, e⟩ := a; let ⟨r', u, v⟩ := g.records _ r b; ⟨r', u, v.1.trans c, k, d, v.2.2.2.1 _ _ e⟩
theorem Filed.stays (a : B.Filed Cs n r) (s : B.Stays Cs B') : B'.Filed Cs n r :=
  ⟨a.coin, a.one.imp fun _ => s.called _ _, s.agreed a.agreed, fun i y e => s.agreed (a.masks i y e),
    fun i e => (a.verdicts i e).imp fun _ z => ⟨z.1, s.agreed z.2⟩⟩
theorem Quiet.rest (q : Quiet Cs G B B') : B'.records = B.records ∧ B'.made = B.made ∧ B'.committed = B.committed ∧ B'.tries = B.tries ∧
    B'.key = B.key ∧ B'.keyed = B.keyed ∧ B'.signed = B.signed := by cases q <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace Sound
variable (h : B.Sound Cs)
include h
theorem valid (hr : B.records n = some r) : r.list.Valid ∧ #r.list.signers = p.T ∧ (r.list.signers \ Cs).Nonempty :=
  let ⟨j, a⟩ := (h.records n r hr).one; let b := h.listed j _ a; ⟨b.valid, b.signs.2, j, b.signs.1⟩
/-- A signer that holds an item of a complete list has called on this list. -/
theorem member (hr : B.records n = some r) (a : B.Held Cs j y) (e : y ∈ r.list.items ∨ y = .coin n) : j ∈ r.list.signers \ Cs :=
  let ⟨k, b⟩ := (h.records n r hr).one; (h.listed k _ b).common a (e.imp id fun e => by rw [e, (h.records n r hr).coin])
/-- The coin of a list that a signer may join has no record. -/
theorem untossed (t : B.Lists j l) : B.records l.coin = none := by
  by_contra e; obtain ⟨r, e⟩ := Option.ne_none_iff_exists'.1 e
  exact h.toLocal.fresh t ((h.records _ r e).agreed j (h.member e (h.marks j _ (by simp [t.coin])) (.inr rfl))) (h.records _ r e).coin
/-- A free item is dead in each complete list, has no verdict there, and no mask if it is the kit. -/
theorem earlier (f : B.mark j y = .free) (hr : B.records n = some r) (a : r.list.At i y) :
    B.Dead r.list i ∧ r.verdicts i = none ∧ (∀ κ, y = .kit κ → r.masks i = none) ∧ Left Cs B y r.list i := by
  have F := h.records n r hr
  have s := h.member hr (h.marks j y (by simp [f])) (.inl a.mem)
  have c := F.agreed j s
  have na (π v) : .answer r.list i π v ∉ B.called j := fun e => by have := (h.answered _ _ _ _ _ e).2; have := a.2; grind
  have nm (κ) (e : y = .kit κ) (π) : .mask r.list i π ∉ B.called j := fun z => by have := (h.masked _ _ _ _ z).2.2; have := a.2; grind
  refine ⟨by simpa [f, In] using h.held j _ i y c a, by_contra fun e => ?_, fun κ e => by_contra fun z => ?_, j, s, c, by_contra fun e => ?_, na, nm⟩
  · obtain ⟨y, -, z⟩ := F.verdicts i e; exact na _ _ (z j s)
  · obtain ⟨y, z⟩ := Option.ne_none_iff_exists'.1 z; exact nm κ e _ (F.masks i y z j s)
  · obtain ⟨o, e⟩ := Option.ne_none_iff_exists'.1 e
    have b := h.opened _ _ o e
    have := b.bound (y := y) (by rw [h.once j _ _ b.called c b.coin]; exact a.mem)
    simp [In, f] at this
/-- The kit that is masked next has no mask in a record. -/
theorem unmasked (ho : B.lists j n = some o) (lt : o.picks.length < o.list.positions.length) (hr : B.records m = some r)
    (a : r.list.At i (.kit (o.list.at o.picks.length).kit)) : r.masks i = none := by_contra fun z => by
  obtain ⟨y, z⟩ := Option.ne_none_iff_exists'.1 z
  have nx := (h.opened _ _ _ ho).next lt
  have := (h.masked _ _ _ _ ((h.records m r hr).masks i y z j (h.member hr (h.marks j _ (by simp [nx])) (.inl a.mem)))).2.2
  have := a.2; grind
theorem aligned (ho : B.lists j n = some o) (hs : o.seeds ≠ none) (hr : B.records n = some r) : r.list = o.list ∧ r.named := by
  obtain ⟨e, hs⟩ := Option.ne_none_iff_exists'.1 hs
  obtain ⟨r', a, b, c, -⟩ := h.seeds j n o e ho hs
  cases hr.symm.trans a; exact ⟨b, c⟩
/-- The position of a release lies in its list, after refusals, and its attempt has no verdict in any record. -/
theorem asked {π v} (hr : B.records n = some r) (hv : r.verdicts i = none) (ag : B.Agreed Cs r.list (.answer r.list i π v)) :
    i < r.list.positions.length ∧ r.named ∧ (∀ k < i, r.verdicts k = some false) ∧ (∀ y, ¬ Left Cs B y r.list i) ∧
    ∀ m r' i', B.records m = some r' → r'.list.At i' (.attempt (r.list.at i).attempt) → r'.verdicts i' = none := by
  obtain ⟨j, s⟩ := (h.valid hr).2.2
  have c := (h.records n r hr).coin
  have a := ag j s; have b := (h.answered _ _ _ _ _ a).1; have d := h.masked _ _ _ _ b
  refine ⟨d.2.1, ?_, fun k lt => ?_, fun y ⟨k, s, _, _, u, _⟩ => u _ _ (ag k s), fun m r' i' e x => by_contra fun z => ?_⟩
  · obtain ⟨r', e, -, u⟩ := h.filed _ _ _ _ b
    rw [c, hr] at e; cases e; exact u
  · obtain ⟨r', e, u⟩ := h.ordered _ _ _ _ _ a k lt
    rw [c, hr] at e; cases e; exact u
  · obtain ⟨y, -, w⟩ := (h.records m r' e).verdicts i' z
    have := h.oneAnswer j _ _ _ _ _ _ _ _ a (w j (h.member e ((h.listed j _ d.1).items _ (Listing.at_attempt d.2.1).mem).1 (.inl x.mem)))
      (by have := x.2; grind)
    obtain ⟨e₁, rfl, -⟩ := View.answer.inj this
    rw [← (h.records m r' e).coin, ← e₁, c, hr] at e; cases e; exact z hv
theorem grows (q : Next Cs Q G B B') : B.Grows B' := by
  have same {B' : Book p} (a : B.made ⊆ B'.made) (b : B.committed ⊆ B'.committed) (e : B'.records = B.records) : B.Grows B' :=
    ⟨a, b, fun n r z => ⟨r, e ▸ z, .rfl⟩⟩
  cases q with
  | quiet q => exact same q.rest.2.1.ge q.rest.2.2.1.ge q.rest.1
  | key | mask => exact same (fun _ => id) (fun _ => id) rfl
  | made => exact same (Set.subset_insert ..) (fun _ => id) rfl
  | commit => exact same (fun _ => id) (Set.subset_insert ..) rfl
  | @complete j l e named t =>
    exact .note (n := l.coin) (r' := { list := l, seeds := e, named }) (fun _ => id) (fun _ => id) rfl fun r e => by rw [h.untossed t] at e; cases e
  | @masks j n o π r d ho hs lt hr =>
    refine .note (n := n) (r' := { r with masks := update r.masks o.picks.length (some (π, d)) }) (fun _ => id) (fun _ => id) rfl fun r e => ?_
    cases hr.symm.trans e
    refine ⟨rfl, rfl, rfl, fun _ _ => id, fun i y z => (update_of_ne ?_ ..).trans z⟩
    rintro rfl
    rw [h.unmasked ho lt hr (by rw [(h.aligned ho hs hr).1]; exact Listing.at_kit lt)] at z; cases z
  | @ask n i r y b hr _ hv =>
    refine .note (n := n) (r' := { r with verdicts := update r.verdicts i (some b) }) (fun _ => id) (fun _ => id) rfl fun r e => ?_
    cases hr.symm.trans e
    exact ⟨rfl, rfl, rfl, fun i b z => (update_of_ne (by rintro rfl; rw [hv] at z; cases z) ..).trans z, fun _ _ => id⟩

/-- **Each move under the gates of the functionality keeps the invariant.** -/
theorem next (q : Next Cs Q G B B') (hG : ∀ x, G x → B.Lets x) : B'.Sound Cs := by
  obtain ⟨st, loc⟩ := h.toLocal.next q
  have g := h.grows q
  refine ⟨loc, ?_, fun k y e => ?_, fun k l e y hy => ?_, fun k l i y e a => ?_, ?_, fun k m o' e z w => ?_, fun k m o' z i w => ?_, fun k l i π e => ?_,
    fun k l i π v e t lt => ?_, ?_⟩
  · cases q with
    | quiet q => rw [q.rest.2.1, q.rest.2.2.1]; exact h.committed
    | made => exact fun a e => .inr (h.committed a e)
    | commit a => exact fun _ e => e.elim (· ▸ a) (h.committed _)
    | _ => exact h.committed
  · rcases q.unspent h.toLocal e with e | ⟨b, w, s, x, a, c, d⟩
    · exact (h.stock k y e).grows g
    · have := hG _ a x c
      refine Made.grows ?_ g
      cases y; exacts [this.1 _ d, this.2 _ d, trivial]
  · rcases q.called_back e with e | ⟨_, t, ⟨⟩, _⟩ | ⟨_, _, _, _, _, ⟨⟩⟩ | ⟨_, _, _, _, _, _, _, ⟨⟩⟩
    exacts [(h.stocked k l e y hy).grows g, (h.stock k y (by simp [(t.items y hy).1])).grows g]
  · rcases q.called_back e with e | ⟨_, t, ⟨⟩, u⟩ | ⟨_, _, _, _, _, ⟨⟩⟩ | ⟨_, _, _, _, _, _, _, ⟨⟩⟩
    swap; · exact .inr (.inl (.inl (u y a.mem)))
    rcases h.held k l i y e a with b | b | b
    · exact .inl (st.spent _ _ ((h.listed k l e).items y a.mem).1 b)
    · rcases q.keeps h.toLocal b with b | b | ⟨o, i₀, i', ho, c, lt, d⟩
      exacts [.inr (.inl b), .inl b, by
        obtain ⟨r, u, o', v, w, x⟩ := hG _ c
        cases ho.symm.trans v
        have ol : o.list = l := h.once k _ _ (h.opened _ _ _ ho).called e (h.opened _ _ _ ho).coin
        obtain rfl := a.unique (h.listed k l e).valid.2.2 (ol ▸ d)
        exact .inr (.inr (Dead.grows ⟨r, u, w.trans ol, i₀, lt, x⟩ g))]
    · exact .inr (.inr (b.grows g))
  · have old {r'} {n} (e : B'.records = update B.records n (some r')) (a : B'.Filed Cs n r') (m r) (z : B'.records m = some r) : B'.Filed Cs m r := by
      rw [e, update_apply] at z; split_ifs at z with x
      · cases z; exact x ▸ a
      · exact (h.records m r z).stays st
    cases q with
    | quiet q => exact fun m r z => (h.records m r (q.rest.1 ▸ z)).stays st
    | complete t a => exact old rfl ⟨rfl, ⟨_, listed_called.2 (.inl ⟨rfl, rfl⟩)⟩, a, by simp, by simp⟩
    | masks ho hs lt hr a =>
      have F := (h.records _ _ hr).stays st
      have al := (h.aligned ho hs hr).1
      have un := h.unmasked ho lt hr (by rw [al]; exact Listing.at_kit lt)
      refine old rfl ⟨F.coin, F.one, F.agreed, fun i y e => ?_, fun i e => (F.verdicts i e).imp fun y z => ⟨(update_of_ne ?_ ..).trans z.1, z.2⟩⟩
      · simp only [update_apply] at e; split_ifs at e with x
        · cases e; rw [x]; dsimp only; rw [al]; exact a
        · exact F.masks i y e
      · rintro rfl; rw [un] at z; cases z.1
    | ask hr hy _ a =>
      have F := (h.records _ _ hr).stays st
      refine old rfl ⟨F.coin, F.one, F.agreed, F.masks, fun i e => ?_⟩
      simp only [update_apply] at e; split_ifs at e with x
      exacts [by subst x; exact ⟨_, hy, a⟩, F.verdicts i e]
    | _ => exact fun m r z => (h.records m r z).stays st
  · rcases q.lists_back z with ⟨l, -, -, rfl⟩ | ⟨o, ho, a, b, -⟩
    · cases w
    · obtain ⟨r, u, v, x, y⟩ : ∃ r, B.records m = some r ∧ r.list = o.list ∧ r.named ∧ r.seeds = e := (b e w).elim (h.seeds k m o e ho) fun c => by
        obtain ⟨r, u, o', v, w, x, y⟩ := hG _ c
        cases ho.symm.trans v; exact ⟨r, u, w, x, y.symm⟩
      obtain ⟨r', c, d⟩ := g.records m r u
      exact ⟨r', c, by rw [d.1, v, a], d.2.1 ▸ x, d.2.2.1.trans y⟩
  · rcases q.lists_back z with ⟨l, -, -, rfl⟩ | ⟨o, ho, a, -, b⟩
    · cases w
    · obtain ⟨r, u, v, x⟩ : ∃ r, B.records m = some r ∧ r.list = o.list ∧ r.verdicts i = some false := (b i w).elim (h.refused k m o ho i) fun c => by
        obtain ⟨r, u, o', v, w, x⟩ := hG _ c
        cases ho.symm.trans v; exact ⟨r, u, w, x⟩
      obtain ⟨r', c, d⟩ := g.records m r u
      exact ⟨r', c, by rw [d.1, v, a], d.2.2.2.1 _ _ x⟩
  · obtain ⟨r, u, v, x⟩ : ∃ r, B.records l.coin = some r ∧ r.list = l ∧ r.named := by
      rcases q.called_back e with e | ⟨_, _, ⟨⟩, _⟩ | ⟨n, o, _, ho, hs, ⟨⟩⟩ | ⟨_, _, _, _, _, _, _, ⟨⟩⟩
      · exact h.filed k l i π e
      · obtain ⟨e, hs⟩ := Option.ne_none_iff_exists'.1 hs
        obtain ⟨r, a, b, c, -⟩ := h.seeds _ _ _ e ho hs
        exact ⟨r, (h.opened _ _ _ ho).coin ▸ a, b, c⟩
    obtain ⟨r', c, d⟩ := g.records _ r u
    exact ⟨r', c, d.1.trans v, d.2.1 ▸ x⟩
  · obtain ⟨r, u, v⟩ : ∃ r, B.records l.coin = some r ∧ r.verdicts t = some false := by
      rcases q.called_back e with e | ⟨_, _, ⟨⟩, _⟩ | ⟨_, _, _, _, _, ⟨⟩⟩ | ⟨n, o, _, _, _, ho, hs, ⟨⟩⟩
      · exact h.ordered k l i π v e t lt
      · have a := h.opened _ _ _ ho
        have re := hs.resolve_left (by omega)
        rcases (show t < i - 1 ∨ t = i - 1 by omega) with w | rfl
        · have an := a.refused _ re
          obtain ⟨u, e⟩ := Option.ne_none_iff_exists'.1 (a.answered _ an).1
          exact h.ordered k _ _ _ u ((a.answers _ _ u).2 ⟨an, List.getElem?_eq_getElem (a.told _ (by simp [e])), e⟩) t w
        · obtain ⟨r, b, -, c⟩ := h.refused _ _ _ ho _ re
          exact ⟨r, a.coin ▸ b, c⟩
    obtain ⟨r', c, d⟩ := g.records _ r u
    exact ⟨r', c, d.2.2.2.1 _ _ v⟩
  · have old (m) (e : m ∈ B.signed) : ∃ l j, l.msg = m ∧ .list l ∈ B'.called j ∧ B'.Agreed Cs l (.list l) :=
      let ⟨l, j, a, b, c⟩ := h.signed m e; ⟨l, j, a, st.called _ _ b, st.agreed c⟩
    cases q with
    | quiet q => exact fun m e => old m (q.rest.2.2.2.2.2.2 ▸ e)
    | complete t a => exact fun m e => (List.mem_cons.1 e).elim (fun e => ⟨_, _, e.symm, listed_called.2 (.inl ⟨rfl, rfl⟩), a⟩) (old m)
    | _ => exact old
end Sound
theorem Sound.first : Sound Cs ({} : Book p) := by refine ⟨.first, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
end Book

end OutsideTables
