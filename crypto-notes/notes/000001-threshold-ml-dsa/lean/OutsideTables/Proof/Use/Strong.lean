import OutsideTables.Proof.Use.Order
import OutsideTables.Proof.Plan
import MoulinTables.Proof.Use.Strong

/-! # The rules of Frazil's vault hold behind the adapter, under a fixed hash -/
noncomputable section
namespace OutsideTables
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
open MoulinTables (Name Item Position Fp Toss Seen₃ Seen Abides strongUser PickedAt pickAt)
variable {p : Profile} {C : Finset p.Helper} {Cs : Finset p.Holder} {Q : ℕ} {H : Bytes → Out} {k : Public} {B B' : Book p} {G : Call p → Prop}
  {t : Link p} {s : Seen₃ p.helpers}
attribute [local irreducible] pick

/-- The adapter beside the monitor of Frazil's rules. -/
def behind (Q : ℕ) (H : Bytes → Out) (k : Public) : After (Two (fun _ : Bytes => Out) (Ask.Reply (p := p))) (Link p × Seen₃ p.helpers) :=
  fun x u Φ => Abides (strongUser Q H k) (fun r s => Φ r.1 (r.2, s)) (adapt x u.1) u.2
theorem behind_mono : (behind (p := p) Q H k).Mono := fun _ _ _ _ h a => a.mono fun _ _ => h _ _
theorem Runs.abides {α : Type} {Φ} {c : Code p α} {u} (h : Runs (behind Q H k) Φ c u) :
    Abides (strongUser Q H k) (fun _ _ => True) (c.serve adapt u.1) u.2 := by
  induction c generalizing u with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih =>
    have h : Abides (strongUser Q H k) (fun r s => Runs (behind Q H k) Φ (f r.1) (r.2, s)) (adapt x u.1) u.2 := h
    exact (Abides.bind_iff _ _ _).2 (h.mono fun r s a => ih _ (u := (Prod.snd r, s)) a)

/-- The entry of a complete list with no `⊥`. -/
def Entered (H : Bytes → Out) (k : Public) (B : Book p) (t : Link p) (s : Seen₃ p.helpers) (n : Name) (r : Record p) : Prop :=
  ∃ κ picks asked passed, t.tossed r.list = some (r.seeds, κ) ∧ s.lists n = some ⟨r.list.inner, picks, asked, passed⟩ ∧
    picks.length = r.list.positions.length ∧ (∀ i c, picks[i]? = some c → PickedAt H k r.list.inner κ i c s) ∧
    (∀ i, r.verdicts i ≠ none ↔ i < asked) ∧ (∀ i, passed = some i ↔ r.verdicts i = some true) ∧
    ∀ j i π, .mask r.list i π ∈ B.called j → picks[i]? = some (some π.chal)
structure Linked (Cs : Finset p.Holder) (H : Bytes → Out) (k : Public) (B : Book p) (t : Link p) (s : Seen₃ p.helpers) : Prop where
  key : ∀ k', B.key = some k' → k' = k
  covers : ∀ a, s.covers a ≠ none ↔ .attempt a ∈ B.made
  faces : ∀ κ, s.faces κ ≠ none ↔ .kit κ ∈ B.made
  coins : ∀ n ∈ s.coins, B.records n ≠ none
  commits : ∀ a, s.commits a ≠ none ↔ a ∈ B.committed
  tries : s.tries = B.tries
  back : ∀ n e, s.lists n = some e → ∃ r, B.records n = some r ∧ r.named
  some : ∀ n r, B.records n = some r → r.named → Entered H k B t s n r
  masks : Masked B s.masks
  home : ∀ n r i κ, B.records n = .some r → r.named → r.list.At i (.kit κ) → s.home κ = .some (n, i) ∨ Left Cs B (.kit κ) r.list i

theorem at_inner {l : Listing p} {i y} : l.inner.At i y ↔ l.At i y :=
  ⟨fun ⟨_, a, b⟩ => ⟨(Listing.at_of a).1, (Listing.at_of a).2 ▸ b⟩, fun a => ⟨_, Listing.get_at a.1, a.2⟩⟩
namespace Linked
variable (hs : B.Sound Cs) (h : Linked Cs H k B t s)
include h
theorem plus {κ l i y o} (g : s.Gives H k (.plus κ l i) y o) : Linked Cs H k B t (s.note (.plus κ l i) y o) :=
  { h with some := fun n r e m => let ⟨κ', ps, a, b, c, d, e, f, u⟩ := h.some n r e m; ⟨κ', ps, a, b, c, d, e, fun i c' x => (f i c' x).plus g, u⟩ }
theorem shifts {T} : Linked Cs H k B { t with shifts := T } s := { h with }
/-- A call of `H₊`. On the seeds of a complete list it reads the table of the vault. -/
theorem plus' {e l i} : behind Q H k (.inr (.plus e l i)) (t, s) fun y u => Linked Cs H k B u.1 u.2 ∧
    ∀ κ, t.tossed l = .some (e, κ) → u.1.tossed = t.tossed ∧ u.2.shifts (κ, l.inner, i) = .some y := by
  simp only [behind, adapt]
  split
  · next e' κ z =>
    split_ifs with x
    · exact ⟨trivial, fun y _ ⟨_, g, v⟩ => v ▸ ⟨h.plus g, fun κ' w => by cases z.symm.trans w; exact ⟨rfl, update_self ..⟩⟩⟩
    · exact fun _ => ⟨h.shifts, fun κ' w => by cases z.symm.trans w; exact (x rfl).elim⟩
  · next z => exact fun _ => ⟨h.shifts, fun κ' w => by cases z.symm.trans w⟩
include hs
/-- A move that keeps the records and calls no ideal step. -/
theorem next (q : Next Cs Q G B B') (a : B'.records = B.records) (b : B'.made = B.made) (c : B'.committed = B.committed) (d : B'.tries = B.tries)
    (e : B'.key = B.key) (f : ∀ n r j i π, B.records n = .some r → r.named → .mask r.list i π ∈ B'.called j → .mask r.list i π ∈ B.called j ∨
      ∃ x, s.lists n = .some x ∧ x.picks[i]? = .some (.some π.chal)) : Linked Cs H k B' t s := by
  refine ⟨e ▸ h.key, b ▸ h.covers, b ▸ h.faces, a ▸ h.coins, c ▸ h.commits, d ▸ h.tries, a ▸ h.back, fun n r x m => ?_, h.masks.same a,
    fun n r i κ x m y => (h.home n r i κ (a ▸ x) m y).imp id (·.next hs.toLocal q)⟩
  obtain ⟨κ, ps, u, v, x₁, x₂, x₃, x₄, x₅, x₆, x₇⟩ := h.some n r (a ▸ x) m
  refine ⟨κ, ps, u, v, x₁, x₂, x₃, x₄, x₅, x₆, fun j i π z => (f n r j i π (a ▸ x) m z).elim (x₇ j i π) fun ⟨y, w, w'⟩ => ?_⟩
  cases x₂.symm.trans w; exact w'
theorem quiet (q : Quiet Cs G B B') : Linked Cs H k B' t s :=
  h.next hs (Q := 0) (.quiet q) q.rest.1 q.rest.2.1 q.rest.2.2.1 q.rest.2.2.2.1 q.rest.2.2.2.2.1 fun _ _ _ _ _ _ _ e => .inl (Quiet.masks q e)
/-- One record changes, and keeps its list, seeds and name. -/
theorem note {n r r'} {s' : Seen₃ p.helpers} (q : Next Cs Q G B B') (hr : B.records n = .some r) (a : B'.records = update B.records n (.some r'))
    (b : B.made = B'.made ∧ B.committed = B'.committed ∧ B.tries = B'.tries ∧ B.key = B'.key) (c : r'.list = r.list ∧ r'.named = r.named)
    (d : s'.covers = s.covers ∧ s'.faces = s.faces ∧ s'.coins = s.coins ∧ s'.commits = s.commits ∧ s'.tries = s.tries ∧ s'.home = s.home ∧
      s'.shifts = s.shifts) (e : ∀ m, m ≠ n → s'.lists m = s.lists m) (f : r.named) (g : Entered H k B' t s' n r') (u : Masked B' s'.masks)
    (v : ∀ m r j i π, m ≠ n → B.records m = .some r → .mask r.list i π ∈ B'.called j → .mask r.list i π ∈ B.called j) : Linked Cs H k B' t s' := by
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇⟩ := d
  refine ⟨b.2.2.2 ▸ h.key, d₁ ▸ b.1 ▸ h.covers, d₂ ▸ b.1 ▸ h.faces, fun m z => ?_, d₄ ▸ b.2.1 ▸ h.commits, d₅ ▸ b.2.2.1 ▸ h.tries, fun m x z => ?_,
    fun m x z w => ?_, u, fun m x i κ z w y => ?_⟩
  · have := h.coins m (d₃ ▸ z); rw [a, update_apply]; grind
  · rw [a, update_apply]; split_ifs with y
    exacts [⟨r', rfl, c.2 ▸ f⟩, h.back m x (e m y ▸ z)]
  · rw [a, update_apply] at z; split_ifs at z with y
    · cases z; exact y ▸ g
    · obtain ⟨κ, ps, u, v', x₁, x₂, x₃, x₄, x₅, x₆, x₇⟩ := h.some m x z w
      exact ⟨κ, ps, u, v', x₁, (e m y).trans x₂, x₃, fun i c' z => by simpa only [PickedAt, d₇] using x₄ i c' z, x₅, x₆,
        fun j i π w => x₇ j i π (v m x j i π y z w)⟩
  · rw [d₆]; rw [a, update_apply] at z; split_ifs at z with y'
    · cases z; exact c.1 ▸ (h.home m r i κ (y' ▸ hr) f (c.1 ▸ y)).imp id (·.next hs.toLocal q)
    · exact (h.home m x i κ z w y).imp id (·.next hs.toLocal q)

theorem void {j l e} (ht : B.Lists j l) (ag : (B.listed j l).Agreed Cs l (.list l)) : Linked Cs H k (B.completed j l e False) t s := by
  have un := hs.untossed ht
  have q : Next Cs 0 (fun _ => True) B (B.completed j l e False) := .complete ht ag
  have old {m r} (z : (B.completed j l e False).records m = .some r) (w : r.named) : B.records m = .some r := by
    rw [completed_records] at z; split_ifs at z
    exacts [by cases z; exact w.elim, z]
  refine ⟨completed_rest.2.2.2 ▸ h.key, completed_rest.1 ▸ h.covers, completed_rest.1 ▸ h.faces, fun m z => ?_, completed_rest.2.1 ▸ h.commits,
    completed_rest.2.2.1 ▸ h.tries, fun m x z => ?_, fun m r z w => ?_, h.masks.note (n := l.coin) (r' := { list := l, seeds := e, named := False }) rfl
    (.inl ⟨un, rfl⟩), fun m r i κ z w y => (h.home m r i κ (old z w) w y).imp id (·.next hs.toLocal q)⟩
  · have := h.coins m z; rw [completed_records]; grind
  · have := h.back m x z; rw [completed_records]; grind
  · obtain ⟨κ, ps, u, v, x₁, x₂, x₃, x₄, x₅, x₆, x₇⟩ := h.some m r (old z w) w
    exact ⟨κ, ps, u, v, x₁, x₂, x₃, x₄, x₅, x₆, fun j' i π z => x₇ j' i π (by simpa using listed_called.1 z)⟩
theorem complete {j l e nm} (ht : B.Lists j l) (ag : (B.listed j l).Agreed Cs l (.list l)) (hn : nm) :
    Abides (strongUser Q H k) (fun _ s => Abides (strongUser Q H k) (fun (κ : Toss) s =>
      Linked Cs H k (B.completed j l e nm) { t with tossed := update t.tossed l (.some (e, κ)) } s) (MoulinTables.vault (.complete l.inner)) s)
      (MoulinTables.vault (.coin l.coin)) s := by
  have un := hs.untossed ht
  have q : Next Cs 0 (fun _ => True) B (B.completed j l e nm) := .complete ht ag
  refine ⟨fun z => h.coins _ z un, fun _ _ ⟨o₀, _, z⟩ => z ▸ ⟨⟨.inl rfl, by_contra fun z => ?_, ht.valid.2.1, ht.valid.2.2, fun x hx => ?_⟩,
    fun κ _ ⟨o, ⟨len, g⟩, z⟩ => ?_⟩⟩
  · obtain ⟨x, z⟩ := Option.ne_none_iff_exists'.1 z
    obtain ⟨r, a, -⟩ := h.back l.coin x z; rw [un] at a; cases a
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨lt, rfl⟩ := Listing.at_of (l := l) hi
    have f₁ := (ht.items _ (Listing.at_attempt lt).mem).1; have f₂ := (ht.items _ (Listing.at_kit lt).mem).1
    refine ⟨(h.commits _).2 (hs.stock j (.attempt (l.at i).attempt) (by simp [f₁])), (h.faces _).2 (hs.stock j (.kit (l.at i).kit) (by simp [f₂])),
      h.masks.free hs f₂, fun n x i' y z₁ z₂ z₃ => ?_⟩
    obtain ⟨r, hr, nm⟩ := h.back n x z₁
    obtain ⟨κ, ps, u, v, -, w, -, -, -, x₆, -⟩ := h.some n r hr nm
    cases w.symm.trans z₁
    obtain ⟨lt', rfl⟩ := Listing.at_of (l := r.list) z₂
    obtain ⟨r', a, -, i₀, b, c⟩ : B.Dead r.list i' := z₃.elim (fun z => (hs.earlier f₁ hr (z ▸ Listing.at_attempt lt')).1)
      fun z => (hs.earlier f₂ hr (z ▸ Listing.at_kit lt')).1
    rw [(hs.records n r hr).coin, hr] at a; cases a
    exact ⟨i₀, b, (x₆ _).2 c⟩
  · subst z
    have ix {κ} := MoulinTables.idx_kit (l := l.inner) ht.valid.2.2 (κ := κ)
    refine ⟨completed_rest.2.2.2 ▸ h.key, completed_rest.1 ▸ h.covers, completed_rest.1 ▸ h.faces, fun m z => ?_, completed_rest.2.1 ▸ h.commits,
      completed_rest.2.2.1 ▸ h.tries, fun m x z => ?_, fun m r z w => ?_, h.masks.note (n := l.coin) (r' := { list := l, seeds := e, named := nm }) rfl
      (.inl ⟨un, rfl⟩), fun m r i κ' z w y => ?_⟩
    · rw [completed_records]; split_ifs with a
      exacts [nofun, h.coins m (z.resolve_left a)]
    · rw [completed_records]; split_ifs with a
      exacts [⟨_, rfl, hn⟩, h.back m x ((update_of_ne a ..).symm.trans z)]
    · rw [completed_records] at z; split_ifs at z with a
      · cases z
        refine ⟨κ, o.map (·.2), 0, none, by simp, by rw [a]; exact update_self .., (List.length_map ..).trans len, fun i c w x hx => ?_, by simp, by simp, fun j' i π z => ?_⟩
        · obtain ⟨d, u, rfl⟩ : ∃ d, o[i]? = .some d ∧ d.2 = c := by simpa using w
          exact ⟨d.1, by simp [Seen.note, Seen.after, MoulinTables.Ask.use, MoulinTables.Ask.up, u], (g i x d hx u).1⟩
        · obtain ⟨r, b, -⟩ := hs.filed j' l i π (by simpa using listed_called.1 z)
          rw [un] at b; cases b
      · obtain ⟨κ', ps, u, v, x₁, x₂, x₃, x₄, x₅, x₆, x₇⟩ := h.some m r z w
        have ne : r.list.coin ≠ l.coin := (hs.records m r z).coin ▸ a
        refine ⟨κ', ps, u, v, by simpa [show r.list ≠ l from fun e => ne (congrArg _ e)] using x₁, (update_of_ne a ..).trans x₂, x₃, fun i c w x hx => ?_, x₅, x₆,
          fun j' i π z => x₇ j' i π (by simpa using listed_called.1 z)⟩
        obtain ⟨y, b₁, b₂⟩ := x₄ i c w x hx
        exact ⟨y, (if_neg fun u => ne (congrArg MoulinTables.Listing.coin u.2)).trans b₁, b₂⟩
    · show ((l.inner.positions.map (·.kit)).idxOf? κ').elim (s.home κ') (fun i => Option.some (l.coin, i)) = _ ∨ _
      rw [completed_records] at z; split_ifs at z with a
      · cases z; exact .inl (by rw [ix.1 i (at_inner.2 y), a]; rfl)
      · by_cases b : .kit κ' ∈ l.items
        · exact .inr ((hs.earlier (ht.items _ b).1 z y).2.2.2.next hs.toLocal q)
        · rw [ix.2 b]
          exact (h.home m r i κ' z w y).imp id (·.next hs.toLocal q)
end Linked

theorem pick_chal {l : Listing p} {i y π} (h : pickOn H k l i y = some π) : pickAt (p := p.helpers) H k l.msg (l.at i).commit y = some π.chal :=
  picked h fun _ => by dsimp only
theorem asks_strong (ok : Bounded C Cs) (hs : B.Sound Cs) {u} (h : Linked Cs H k B u.1 u.2) :
    Asks C Cs Q G (behind Q H k) (fun B u => Linked Cs H k B u.1 u.2) B u where
  quiet _ q := h.quiet hs q
  key _ _ := ⟨trivial, fun r _ ⟨_, g, e⟩ => e ▸ { h with
    key := fun k' z => g.elim (fun g => by cases g.symm.trans z) fun g => Option.some.inj (z.symm.trans g), masks := h.masks.same rfl }⟩
  nonce a _ _ m := ⟨by_contra fun z => m ((h.covers a).1 z), fun _ _ ⟨_, _, e⟩ => e ▸ { h with
    covers := fun a' => by have := h.covers a'; by_cases z : a' = a <;> simp_all [Seen.note, Seen.after, MoulinTables.Ask.use]
    faces := fun _ => (h.faces _).trans (by simp), masks := h.masks.same rfl }⟩
  kit κ _ _ m := ⟨by_contra fun z => m ((h.faces κ).1 z), fun _ _ ⟨_, _, e⟩ => e ▸ { h with
    faces := fun a' => by have := h.faces a'; by_cases z : a' = κ <;> simp_all [Seen.note, Seen.after, MoulinTables.Ask.use]
    covers := fun _ => (h.covers _).trans (by simp), masks := h.masks.same rfl }⟩
  commit a split _ m e lt sums := ⟨⟨(h.covers a).2 m, by_contra fun z => e ((h.commits a).1 z), h.tries ▸ lt, ⟨ok.2.1, sums⟩,
    MoulinTables.wide ok.1.base ok.2.1 split a⟩, fun _ _ ⟨_, _, e⟩ => e ▸ { h with
      commits := fun a' => by have := h.commits a'; by_cases z : a' = a <;> simp_all [Seen.note, Seen.after, MoulinTables.Ask.use]
      tries := congrArg (· + 1) h.tries, masks := h.masks.same rfl }⟩
  plus _ _ _ := behind_mono _ _ _ _ (fun _ _ => And.left) h.plus'
  complete j l named _ ht ag := fun e => by
    rcases named with _ | named
    · have := h.void hs (e := l.mix C none e) ht ag
      simp only [Option.isSome_none, Bool.false_eq_true, if_true]; exact this
    · simp only [reduceCtorEq, if_false]
      exact (Abides.seq_iff _ _ _).2 ((h.complete hs (e := l.mix C (some named) e) ht ag (show (some named).isSome from rfl)).mono fun _ _ a =>
        (Abides.seq_iff _ _ _).2 a)
  mask k' j n o e hk ho he lt := by
    obtain rfl := h.key k' hk
    have hn : o.seeds ≠ none := by simp [he]
    obtain ⟨r, hr, al, nm, rfl⟩ := hs.seeds _ _ _ _ ho he
    refine pick_fixed behind_mono (fun _ _ _ a _ e => e ▸ a) (behind_mono _ _ _ _ (fun y u' ⟨h', sh⟩ => ?_) h.plus')
    obtain ⟨κ₀, -, -, -, t₀, -⟩ := h.some n r hr nm
    obtain ⟨same, sh⟩ := sh κ₀ (al ▸ t₀)
    obtain ⟨κ, ps, a, b, x₁, x₂, x₃, x₄, x₅, x₆, x₇⟩ := h'.some n r hr nm
    obtain rfl : κ = κ₀ := by rw [same, t₀] at x₁; cases x₁; rfl
    generalize z : pickOn H k' o.list o.picks.length y = c
    rcases c with _ | π
    · exact h'.quiet hs (G := G) .close
    have lt' : o.picks.length < ps.length := by rw [x₃, al]; exact lt
    have pk : ps[o.picks.length]? = some (some π.chal) := by
      obtain ⟨y', c, d⟩ := x₄ _ _ (List.getElem?_eq_getElem lt') (o.list.at o.picks.length) (by rw [al]; exact Listing.get_at lt)
      rw [al, sh] at c; cases c
      rw [List.getElem?_eq_getElem lt', d, al]; exact congrArg some (pick_chal z)
    have new {j' i} {π' : Pick} (w : .mask r.list i π' ∈ (B.masked j n o π).called j') : ps[i]? = some (some π'.chal) := by
      rcases masked_called.1 w with ⟨-, w⟩ | w
      exacts [by cases (View.mask.inj w).2.1; cases (View.mask.inj w).2.2; exact pk, x₇ _ _ _ w]
    have other {m r' j' i π'} (ne : m ≠ n) (v : B.records m = some r') (w : .mask r'.list i π' ∈ (B.masked j n o π).called j') :
        .mask r'.list i π' ∈ B.called j' := (masked_called.1 w).resolve_left fun x =>
      ne (by rw [← (hs.records m r' v).coin, (View.mask.inj x.2).1, (hs.opened _ _ _ ho).coin])
    refine ⟨fun v => h'.next hs (Q := Q) (G := G) (.mask ho hn lt v) rfl rfl rfl rfl rfl fun m r' j' i π' w _ x => ?_, fun r' hr' ag => ?_⟩
    · by_cases y : m = n
      · subst y; cases hr.symm.trans w; exact .inr ⟨_, x₂, new x⟩
      · exact .inl (other y w x)
    cases hr.symm.trans hr'
    have q {d} : Next Cs Q G B _ := .masks (d := d) ho hn lt hr ag
    have kit : r.list.At o.picks.length (.kit (o.list.at o.picks.length).kit) := by rw [al]; exact Listing.at_kit lt
    obtain rfl := (hs.records n r hr).coin
    refine ⟨⟨MoulinTables.fit_first (pick_chal z), h'.masks.next hs ho lt, ⟨r.list.inner, ps, a, b⟩, o.picks.length, ?_, x₂, o.list.at o.picks.length,
      show r.list.positions[o.picks.length]? = _ by rw [al]; exact Listing.get_at lt, rfl, rfl⟩, fun d _ ⟨_, _, e⟩ => e ▸ h'.note hs q hr rfl masked_rest ⟨rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ => rfl) nm ⟨κ, ps, a, b, x₁, x₂, x₃, x₄, x₅, x₆, fun _ _ _ => new⟩
      (h'.masks.mask hs ho hn lt hr rfl) fun _ _ _ _ _ => other⟩
    refine (h'.home _ r _ _ hr nm kit).resolve_right fun v => ?_
    obtain ⟨s, a, -, -, -, b⟩ := v.next hs.toLocal (q (d := 0))
    exact b _ rfl π (al ▸ ag s (al ▸ a))
  ask n i r y hr hy hv ag := by
    obtain ⟨lt, nm, before, nl, -⟩ := hs.asked hr hv ag
    obtain ⟨κ, ps, a, b, x₁, x₂, x₃, x₄, x₅, x₆, x₇⟩ := h.some n r hr nm
    have rc := (hs.records n r hr).coin
    obtain rfl : a = i := le_antisymm (not_lt.1 fun z => (x₅ i).2 z hv) (not_lt.1 fun z => lt_irrefl _ ((x₅ a).1 (by simp [before a z])))
    obtain rfl : b = none := by
      rcases b with _ | b; · rfl
      have := (x₆ b).1 rfl
      rw [before b ((x₅ b).1 (by simp [this]))] at this; cases this
    have hm : u.2.home (r.list.at a).kit = some (n, a) := (h.home n r _ _ hr nm (Listing.at_kit lt)).resolve_right (nl _)
    obtain ⟨j, s⟩ := (hs.valid hr).2.2
    refine ⟨⟨h.masks.value n r a y hr hy, ⟨r.list.inner, ps, a, none⟩, ⟨hm.trans (by rw [← rc]; rfl), by rw [← rc] at x₂; exact x₂, _, Listing.get_at lt, rfl, rfl⟩, rfl,
      x₇ j a y.1 (hs.answered _ _ _ _ _ (ag j s)).1⟩, fun z s' ⟨o, _, e⟩ => ?_⟩
    have ls (m) : s'.lists m = if m = n then some ⟨r.list.inner, ps, a + 1, z.map fun _ => a⟩ else u.2.lists m := by
      subst e
      by_cases w : m = n
      · simp [Seen.note, Seen.after, MoulinTables.Ask.use, MoulinTables.Ask.up, hm, w, x₂]
      · simp [Seen.note, Seen.after, MoulinTables.Ask.use, MoulinTables.Ask.up, hm, w, Ne.symm w]
    refine h.note hs (Q := Q) (G := G) (.ask (b := (z.map (· + u.1.sums (r.list.at a).attempt)).isSome) hr hy hv ag) hr rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
      (e ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun m w => (ls m).trans (if_neg w)) nm ⟨κ, ps, a + 1, _, x₁, (ls n).trans (if_pos rfl), x₃,
      fun i c w => e ▸ x₄ i c w, fun i => ?_, fun i => ?_, x₇⟩ (e ▸ h.masks.note (n := n) rfl (.inr ⟨r, hr, rfl, rfl⟩)) fun _ _ _ _ _ _ _ => id
    · have := x₅ i; simp only [update_apply]; grind
    · have := x₆ i; simp only [update_apply]
      split_ifs with w
      · subst w; cases z <;> simp
      · rw [← this]; cases z <;> simp [Ne.symm w]

theorem stepKeeps : StepKeeps := fun p C Cs Q A H k ok => Abides.keeps (P := fun _ _ => True) <| (Abides.map_iff _ _ _).2 <| Runs.abides (u := ({}, {})) <|
  around_runs behind_mono (fun B u => Linked Cs H k B u.1 u.2) (fun _ _ _ h _ _ => h) (fun _ _ _ _ hs => asks_strong ok hs) A
    ⟨by simp, by simp, by simp, by simp, by simp, rfl, by simp, by simp, ⟨by simp, by simp⟩, by simp⟩

end OutsideTables
