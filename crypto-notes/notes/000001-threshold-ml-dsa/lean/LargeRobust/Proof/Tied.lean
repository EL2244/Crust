import LargeRobust.Proof.Used
import LargeTables.Proof.Signer.Fixed

/-! # The book keeps the rules on the calls of the vault -/
noncomputable section
namespace LargeRobust
open Common Common.KeyOnly Finset Function Classical Book
open scoped Polynomial
open MoulinCores (Chal)
open MoulinTables (Name Item Position Fit Plus pickAt)
open LargeTables (Profile Listing Long)
open OutsideTables (After Runs)
variable {p : Profile} {W : Wires p} {C C' : Finset p.Party} {Q : ℕ} {H : Bytes → Out} {k : Public} {B B' : Book W} {u u' : Used W} {α : Type}
attribute [local irreducible] pick sampleInBall w1Encode MoulinTables.firstAdmitted

def Used.pairs (u : Used W) (κ : Name) : Option (Name × Chal) := (u.values κ).map fun z => (z.1, z.2.1)
variable (C' H k u)
def Picked (v : View W) : Prop := ∀ t ∈ v.toss, ∃ s, u.shifts (t, v.list, 0) = some s ∧ v.chal = pickAt (p := p.base) H k v.list.msg (head v.list).commit s
def Pointed (j : p.Party) (v : View W) : Prop :=
  ∀ P ∈ v.poly, P.natDegree ≤ p.f ∧ ∃ z, u.values v.kit = some z ∧ P.eval (W.pts.x j) = W.pts.fill W.slot C' z.2.2.1 0 j
def Voted (j : p.Party) : Vote W → Prop
  | .burn v => Pointed C' u j v
  | .pass v R => ∃ z, u.verdicts v.attempt = some z ∧ R.eval (W.ptsE.x j) = W.ptsE.fill W.slotE C' (if z ≠ none then 1 else 0) 0 j
  | .unlock _ => True
structure Entered (n : Name) (r : Record W) : Prop where
  (coin : u.coins n = some r.toss) (own : n ∈ u.own → ¬ r.live)
  numbered : ∀ y ∈ r.numbered, ∃ c d, y.1.chal = some c ∧ u.values y.1.kit = some (y.1.attempt, c, y.2, d) ∧ (r.live → d = true)
  passed : ∀ b ∈ r.passed, ∃ z, u.verdicts (head r.list).attempt = some z ∧ b = z.isSome
structure Tied (B : Book W) (u : Used W) : Prop where
  (tidy : u.Tidy (H := H) (k := k)) (key : ∀ k', B.key = some k' → k' = k) (made : u.made = B.made) (committed : u.committed = B.committed) (tries : u.tries = B.tries)
  (lists : ∀ n, u.lists n = (B.records n).map (·.list)) (records : ∀ n r, B.records n = some r → Entered u n r)
  (own : ∀ n ∈ u.own, ∃ v ∈ B.opened, v.list.coin = n) (tossed : ∀ v ∈ B.opened, u.coins v.list.coin ≠ none) (valued : Valued B u.pairs)
  (called : ∀ j, ∀ v ∈ B.called j, Picked H k u v ∧ Pointed C' u j v) (votes : ∀ j, ∀ x ∈ B.votes j, Voted C' u j x)
  told : ∀ j, ∀ v ∈ B.told j, u.verdicts v.attempt ≠ none
variable {C' H k u}
theorem Picked.up {v} (h : Picked H k u v) (le : u.Le u') : Picked H k u' v := fun t e => let ⟨s, a, b⟩ := h t e; ⟨s, le.shifts _ _ a, b⟩
theorem Pointed.up {j v} (h : Pointed C' u j v) (le : u.Le u') : Pointed C' u' j v := fun P e => let ⟨a, z, b, c⟩ := h P e; ⟨a, z, le.values _ _ b, c⟩
theorem Voted.up {j x} (h : Voted C' u j x) (le : u.Le u') : Voted C' u' j x := by
  cases x with
  | burn => exact Pointed.up h le
  | pass => obtain ⟨z, a, b⟩ := h; exact ⟨z, le.verdicts _ _ a, b⟩
  | unlock => trivial
theorem Entered.up {n r} (h : Entered u n r) (le : u.Le u') : Entered u' n r :=
  ⟨le.coins _ _ h.coin, fun z => h.own (le.own _ (by simp [h.coin]) z), fun y e => let ⟨c, d, a, b, f⟩ := h.numbered y e; ⟨c, d, a, le.values _ _ b, f⟩,
    fun b e => let ⟨z, a, c⟩ := h.passed b e; ⟨z, le.verdicts _ _ a, c⟩⟩
theorem some_up {X Y : Type} {f g : X → Option Y} (h : ∀ x y, f x = some y → g x = some y) {x} (e : f x ≠ none) : g x ≠ none := by
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 e; simp [h x y e]
namespace Tied
variable (hs : B.Sound C) (ok : Bounded W C C') (h : Tied C' H k B u)
include h
theorem next (le : u.Le u') (tidy : u'.Tidy (H := H) (k := k)) (key : ∀ k', B'.key = some k' → k' = k) (made : u'.made = B'.made)
    (committed : u'.committed = B'.committed) (tries : u'.tries = B'.tries) (lists : ∀ n, u'.lists n = (B'.records n).map (·.list))
    (records : ∀ n r, B'.records n = some r → B.records n = some r ∨ Entered u' n r) (own : ∀ n ∈ u'.own, n ∈ u.own ∨ ∃ v ∈ B'.opened, v.list.coin = n)
    (grow : B.opened ⊆ B'.opened) (tossed : ∀ v ∈ B'.opened, v ∈ B.opened ∨ u'.coins v.list.coin ≠ none) (valued : Valued B' u'.pairs)
    (called : ∀ j, ∀ v ∈ B'.called j, v ∈ B.called j ∨ Picked H k u' v ∧ Pointed C' u' j v) (votes : ∀ j, ∀ x ∈ B'.votes j, x ∈ B.votes j ∨ Voted C' u' j x)
    (told : ∀ j, ∀ v ∈ B'.told j, v ∈ B.told j ∨ u'.verdicts v.attempt ≠ none) : Tied C' H k B' u' :=
  ⟨tidy, key, made, committed, tries, lists, fun n r e => (records n r e).elim (fun z => (h.records n r z).up le) id,
    fun n e => (own n e).elim (fun z => let ⟨v, a, b⟩ := h.own n z; ⟨v, grow a, b⟩) id, fun v e => (tossed v e).elim (fun z => some_up le.coins (h.tossed v z)) id,
    valued, fun j v e => (called j v e).elim (fun z => (h.called j v z).imp (·.up le) (·.up le)) id, fun j x e => (votes j x e).elim (fun z => (h.votes j x z).up le) id,
    fun j v e => (told j v e).elim (fun z => some_up le.verdicts (h.told j v z)) id⟩
/-- A move that keeps records, opened views and values. -/
theorem plain (le : u.Le u') (tidy : u'.Tidy (H := H) (k := k)) (key : B'.key = B.key) (made : u'.made = B'.made) (committed : u'.committed = B'.committed)
    (tries : u'.tries = B'.tries) (a : B'.records = B.records) (b : B'.opened = B.opened) (c : u'.lists = u.lists) (d : u'.own = u.own) (e : u'.values = u.values)
    (called : ∀ j, ∀ v ∈ B'.called j, v ∈ B.called j ∨ Picked H k u' v ∧ Pointed C' u' j v) (votes : ∀ j, ∀ x ∈ B'.votes j, x ∈ B.votes j ∨ Voted C' u' j x)
    (told : ∀ j, ∀ v ∈ B'.told j, v ∈ B.told j ∨ u'.verdicts v.attempt ≠ none) : Tied C' H k B' u' :=
  h.next le tidy (key ▸ h.key) made committed tries (a ▸ c ▸ h.lists) (fun _ _ z => .inl (a ▸ z)) (fun _ z => .inl (d ▸ z)) b.ge (fun _ z => .inl (b ▸ z))
    (by unfold Used.pairs; rw [e]; exact h.valued.same fun _ _ => showed_congr a b) called votes told
theorem still (key : B'.key = B.key) (made : B'.made = B.made) (committed : B'.committed = B.committed) (tries : B'.tries = B.tries) (a : B'.records = B.records)
    (b : B'.opened = B.opened) (t : B'.told = B.told) (called : ∀ j, ∀ v ∈ B'.called j, v ∈ B.called j ∨ Picked H k u v ∧ Pointed C' u j v)
    (votes : ∀ j, ∀ x ∈ B'.votes j, x ∈ B.votes j ∨ Voted C' u j x) : Tied C' H k B' u :=
  h.plain .refl h.tidy key (made ▸ h.made) (committed ▸ h.committed) (tries ▸ h.tries) a b rfl rfl rfl called votes fun _ _ z => .inl (t ▸ z)
theorem shown {v c} (a : B.Showed v) (hc : v.chal = some c) : ∃ y d, u.values v.kit = some (v.attempt, c, y, d) := by
  obtain ⟨⟨_, _, y, d⟩, e, z⟩ := Option.map_eq_some_iff.1 (h.valued.sink v c a hc); cases z; exact ⟨y, d, e⟩
include hs ok
theorem sized_made {l} (s : B.Sized l) : .attempt (head l).attempt ∈ u.made ∧ .kit (head l).kit ∈ u.made :=
  h.made ▸ ⟨s.made _ (attempt_mem s.one), s.made _ (kit_mem s.one)⟩
theorem live {n r v y c} (hr : B.records n = some r) (hy : r.numbered = some (v, y)) (lv : r.live) (hc : v.chal = some c) : u.Live H k v.attempt v.kit c (W.tr y) := by
  have F := hs.records n r hr; have E := h.records n r hr
  obtain ⟨x₁, x₂, -⟩ := F.numbered _ hy
  obtain ⟨c', d, e₁, e₂, e₃⟩ := E.numbered _ hy
  obtain ⟨_, z, t⟩ := F.live lv; cases hy.symm.trans z
  obtain ⟨i, m⟩ := hs.signer ok (l := v.list) (x₁ ▸ F.sized.card)
  obtain ⟨s, a, b⟩ := (h.called i v (x₂ i m)).1 _ t
  cases hc.symm.trans e₁; cases e₃ lv
  have cn : v.list.coin = n := x₁ ▸ F.coin
  exact ⟨v.list, r.toss, y, s, ⟨by rw [h.lists, cn, hr]; exact congrArg some x₁.symm, fun z => E.own (cn ▸ z) lv, rfl, rfl⟩, cn ▸ E.coin, e₂, rfl, a, b.symm.trans hc⟩
/-- (c), in the record of the calls. -/
theorem true_burn {v} (q : B.Quorum C (.burn v)) (w : v.poly ≠ none) : ∃ r y c P, B.records v.list.coin = some r ∧ r.list = v.list ∧ r.numbered = some (v.second, y) ∧
    v.toss = some r.toss ∧ v.chal = some c ∧ v.poly = some P ∧ u.values v.kit = some (v.attempt, c, y, true) ∧ P.eval W.slot = y ∧
    (∀ j, P.eval (W.pts.x j) = W.pts.fill W.slot C' y 0 j) ∧ u.Live H k v.attempt v.kit c v.number := by
  obtain ⟨r, y, a, b, c, d, e⟩ := hs.live_of_quorum ok q w
  obtain ⟨c', d', x₁, x₂, x₃⟩ := (h.records _ r a).numbered _ c
  cases x₃ d
  obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.1 w
  obtain ⟨G, g₁, g₂⟩ := q
  have big : p.f < #(G \ C) := by have := le_card_sdiff C G; have := ok.few; have := ok.ok.quorum; omega
  obtain ⟨i, m⟩ := card_pos.1 (Nat.zero_lt_of_lt big)
  have := true_of_points W.pts ok.ok.slot.1 ok.card big (h.votes i _ (g₂ i m) P hP).1 (v := y) fun j m => by
    obtain ⟨-, z, e₁, e₂⟩ := h.votes j _ (g₂ j m) P hP
    cases x₂.symm.trans e₁; exact e₂
  refine ⟨r, y, c', P, a, b, c, e, x₁, hP, x₂, this.1, this.2, ?_⟩
  rw [View.number, hP, Option.getD_some, this.1]; exact h.live (v := v.second) hs ok a c d x₁
/-- (d), in the record of the calls. -/
theorem only_passes {v} (a : (∃ R, B.Quorum C (.pass v R)) ∨ ∃ i, .unlock v ∈ B.votes i) : ∃ r y c z, B.records v.list.coin = some r ∧ r.list = v.list ∧
    r.numbered = some (v.second, y) ∧ v.toss = some r.toss ∧ v.chal = some c ∧ u.Live H k v.attempt v.kit c (W.tr y) ∧ u.verdicts v.attempt = some (some z) := by
  rcases a with ⟨R, G, g₁, g₂⟩ | ⟨i, a⟩
  · have big : p.f < #(G \ C) := by have := le_card_sdiff C G; have := ok.few; have := ok.ok.quorum; omega
    obtain ⟨i, m⟩ := card_pos.1 (Nat.zero_lt_of_lt big)
    obtain ⟨t₁, t₂, t₃⟩ := hs.passes i v R (g₂ i m)
    obtain ⟨r, y, c, P, x₁, x₂, x₃, x₄, x₅, x₆, -, x₈, -, x₉⟩ := h.true_burn hs ok (hs.told i v t₁).1 (hs.told i v t₁).2
    obtain ⟨z, e, -⟩ := h.votes i _ (g₂ i m)
    have := (true_of_points W.ptsE ok.ok.slot.2 ok.card big t₂ (v := if z ≠ none then 1 else 0) fun j m => by
      obtain ⟨z', e₁, e₂⟩ := h.votes j _ (g₂ j m)
      cases e.symm.trans e₁; exact e₂).1
    rw [View.number, x₆, Option.getD_some, x₈] at x₉
    rcases z with _ | z
    · simp [t₃] at this
    · exact ⟨r, y, c, z, x₁, x₂, x₃, x₄, x₅, x₉, e⟩
  · obtain ⟨r, y, x₁, x₂, x₃, x₄, x₅, x₆⟩ := hs.live_of_unlock ok a
    obtain ⟨c, -, e, -⟩ := (h.records _ r x₁).numbered _ x₃
    obtain ⟨z, e₁, e₂⟩ := (h.records _ r x₁).passed _ x₆
    obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.1 e₂.symm
    exact ⟨r, y, c, z, x₁, x₂, x₃, x₅, e, h.live (v := v.second) hs ok x₁ x₃ x₄ e, by rw [x₂] at e₁; exact e₁⟩
omit hs ok in
theorem valued' {v c y d} (hs' : B'.Sound C) (ok : Bounded W C C') (hc : v.chal = some c) (e : ∀ x, B'.Showed x ↔ x = v ∨ B.Showed x) :
    (∀ z ∈ u.values v.kit, z.1 = v.attempt ∧ z.2.1 = c) ∧ Valued B' (u.valued v.attempt v.kit c y d).pairs := by
  obtain ⟨a, b⟩ := h.valued.show hs' ok hc e
  have a' (z) (e : z ∈ u.values v.kit) : (z.1, z.2.1) = (v.attempt, c) := a _ (Option.map_eq_some_iff.2 ⟨z, e, rfl⟩)
  refine ⟨fun z e => Prod.mk.inj (a' z e), ?_⟩
  convert b using 1
  funext κ
  simp only [Used.pairs, Used.valued, update_apply]
  split_ifs
  · rcases e : u.values v.kit with _ | z; exacts [rfl, congrArg some (a' z e)]
  · rfl
theorem asks : Asks C C' Q (ruled W Q H k) (Tied C' H k) B u := by
  have old {X : Type} {f : p.Party → Set X} {P : p.Party → X → Prop} (j) (x) (e : x ∈ f j) : x ∈ f j ∨ P j x := .inl e
  have step {x r u'} (a : u.Allows Q H k x) (g : u.Gives k x r u') := And.intro (g.le a) (h.tidy.next a g)
  have send {j v} {B₀ : Book W} {u'} (e : B₀.called = B.called) (z : Picked H k u' v ∧ Pointed C' u' j v) (i) (x) (a : x ∈ (B₀.send j v).called i) :
      x ∈ B.called i ∨ Picked H k u' x ∧ Pointed C' u' i x := (send_called.1 a).symm.imp (e ▸ id) (by rintro ⟨rfl, rfl⟩; exact z)
  have vote {j y} {B₀ : Book W} (e : B₀.votes = B.votes) (z : Voted C' u j y) (i) (x) (a : x ∈ (B₀.vote j y).votes i) : x ∈ B.votes i ∨ Voted C' u i x :=
    (vote_votes.1 a).symm.imp (e ▸ id) (by rintro ⟨rfl, rfl⟩; exact z)
  have ite {t : Prop} {B' : Book W} (z : t → Tied C' H k B' u) : Tied C' H k (if t then B' else B) u := by split_ifs with e; exacts [z e, h]
  have made {y} {x : Ask W} {r} (a : u.Allows Q H k x) (g : u.Gives k x r { u with made := insert y u.made }) :
      Tied C' H k { B with made := insert y B.made } { u with made := insert y u.made } :=
    h.plain (step a g).1 (step a g).2 rfl (congrArg (insert y) h.made) h.committed h.tries rfl rfl rfl rfl rfl old old old
  have point {j} {v : View W} {c P} (sh : B.Showed v.second) (hc : v.chal = some c) (d : P.natDegree ≤ p.f) {B'} (z : Pointed C' u j (v.third P) → Tied C' H k B' u) :
      ruled W Q H k (.inr (.onP j v.attempt v.kit c C' P)) u fun ok s => Tied C' H k (if ok then B' else B) s := by
    obtain ⟨y, d', e⟩ := h.shown sh hc
    exact ⟨⟨y, d', e⟩, by rintro r _ ⟨g, rfl⟩; exact ite fun a => z (by rintro _ ⟨⟩; exact ⟨d, _, e, (g _ e).1 a⟩)⟩
  refine ⟨fun B' q => ?_, fun e => ⟨trivial, ?_⟩, fun a m => ⟨fun z => m (h.made ▸ z), ?_⟩, fun a m => ⟨fun z => m (h.made ▸ z), ?_⟩, fun a m => ⟨fun z => m (h.made ▸ z), ?_⟩, fun a s m₁ m₂ m₃ => ?_,
    fun t l i => ⟨trivial, ?_⟩, fun j l a b => ?_, fun k' j n v t hk a => ?_, fun j n v c P a d => ?_, fun n r y c a b d e f => ?_, fun j v G c P a d => ?_,
    fun j v G a b d => ?_, fun j v G a b d => ?_, fun j v R a => ?_, fun j v R G a b => ?_, fun j v G a => ?_⟩
  · have r := q.rest
    refine h.still r.2.2.2.2.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.1 r.2.1 r.2.2.2.2.2.2.1 ?_ ?_
    · cases q with
      | list => exact send rfl ⟨nofun, nofun⟩
      | _ => exact old
    · cases q with
      | burn a => exact vote rfl (a.elim (fun a => (h.called _ _ (hs.held _ _ _ a.2.1).2.1).2) fun a P e => by rw [a.1] at e; cases e)
      | unlock => exact vote rfl trivial
      | _ => exact old
  · rintro r _ ⟨g, rfl⟩
    exact { h with key := fun k' z => g.elim (fun g => by cases g.symm.trans z) fun g => Option.some.inj (z.symm.trans g), valued := h.valued.same fun _ _ => .rfl }
  · rintro r _ rfl; exact made (x := .nonce a) (r := r) (fun z => m (h.made ▸ z)) rfl
  · rintro r _ rfl; exact made (x := .kit a) (r := r) (fun z => m (h.made ▸ z)) rfl
  · rintro r _ rfl; exact made (x := .coin a) (r := r) (fun z => m (h.made ▸ z)) rfl
  · have al : u.Allows Q H k (.commit a C (s.fixed C a)) := ⟨h.made ▸ m₁, h.committed ▸ m₂, h.tries ▸ m₃, ok.few, LargeTables.Split.fixed_sums ok.ok.base ok.few s a⟩
    exact ⟨al, fun r _ g => by
      cases id g; exact h.plain (step al g).1 (step al g).2 rfl h.made (congrArg (insert a) h.committed) (congrArg (· + 1) h.tries) rfl rfl rfl rfl rfl old old old⟩
  · rintro y _ g
    cases id g.2; exact h.plain (step (x := .plus t l i) trivial g).1 (step (x := .plus t l i) trivial g).2 rfl h.made h.committed h.tries rfl rfl rfl rfl rfl old old old
  · have un := hs.untossed ok a b
    have sz := hs.sized_free a.2.1 a.2.2
    have al : u.Allows Q H k (.complete l) := by
      refine ⟨by rw [h.lists, un]; rfl, sz.one, h.made ▸ sz.made, h.committed ▸ sz.committed, fun z => by_contra fun w => ?_, fun n l' e => ?_⟩
      · obtain ⟨x, w⟩ := Option.ne_none_iff_exists'.1 w
        obtain ⟨v, (v₁ | ⟨n, r, y, v₁, v₂⟩), v₃, -⟩ := h.valued.source _ x.1 x.2.1 (Option.map_eq_some_iff.2 ⟨x, w, rfl⟩)
        · have q : Next C B (B.completed j l default) := .complete a b
          have := (hs.next ok q).burn_list ok ((hs.opened v v₁).1.up q.grows) (n := l.coin) (r := { list := l, toss := default })
            ((note_records (B := B.listed j l)).trans (if_pos rfl)) ⟨_, kit_mem (hs.showed_sized ok (.inl v₁)).one, (show (head v.list).kit = _ from v₃) ▸ kit_mem sz.one⟩
          exact h.tossed v v₁ ((show l = v.list from this) ▸ z)
        · have F := hs.records n r v₁
          exact hs.joins_new ok a b v₁ ⟨_, kit_mem sz.one, by rw [← v₃, ← (F.numbered _ v₂).1]; exact kit_mem ((F.numbered _ v₂).1 ▸ F.sized.one)⟩
      · rw [h.lists] at e; obtain ⟨r, e', rfl⟩ := Option.map_eq_some_iff.1 e; exact hs.joins_new ok a b e'
    refine ⟨al, fun t _ g => ?_⟩
    cases id g.2
    have rc (m) : (B.completed j l t).records m = if m = l.coin then some { list := l, toss := t } else B.records m := note_records (B := B.listed j l)
    refine h.next (step al g).1 (step al g).2 h.key h.made h.committed h.tries (fun m => ?_) (fun m r e => ?_) (fun _ => .inl) subset_rfl (fun _ => .inl)
      (h.valued.same fun x _ => showed_complete un x) (send rfl ⟨nofun, nofun⟩) old old
    · rw [rc]; simp only [Used.completed, update_apply]; split_ifs; exacts [rfl, h.lists m]
    · rw [rc] at e; split_ifs at e with w
      · cases e; exact .inr ⟨w ▸ update_self .., fun _ => id, nofun, nofun⟩
      · exact .inl e
  · obtain rfl := h.key k' hk
    refine pick_runs ruled_mono (fun x r => r = H x) (fun _ _ _ a => a _ rfl) ⟨trivial, fun s u₁ g a' b' o o' ha hb ho fit => ?_⟩
    have h₁ : Tied C' H k' B u₁ := by
      cases id g.2; exact h.plain (step (x := .plus t v.list 0) trivial g).1 (step (x := .plus t v.list 0) trivial g).2 rfl h.made h.committed h.tries rfl rfl rfl rfl rfl old old old
    have pk : Picked H k' u₁ (v.tossed t (MoulinTables.firstAdmitted fun i => sampleInBall (o' i))) := by
      rintro _ ⟨⟩
      refine ⟨s, by rw [g.2]; exact update_self .., ?_⟩
      subst ha hb; obtain rfl := funext fun i => (ho i).1; obtain rfl := funext fun i => (ho i).2; rfl
    have np {c} : (v.tossed t c).poly = none := by rw [hs.numbers_base a]; rfl
    have pt {c u'} : Pointed C' u' j (v.tossed t c) := fun P e => by rw [np] at e; cases e
    refine ⟨fun _ => h₁.still rfl rfl rfl rfl rfl rfl rfl (send rfl ⟨pk, pt⟩) fun _ _ => .inl, fun r c e hr ag => ?_⟩
    rw [e] at fit ag pk ⊢
    obtain ⟨e₁, e₂⟩ := hs.aligned ok a hr ag
    have F := hs.records n r hr
    have q (y) : Next C B (B.numbered j (v.tossed t (some c)) r t y) := .numbered a (fit c rfl) hr ag
    have val (y) := h₁.valued' (v := v.tossed t (some c)) (y := y) (d := true) (hs.next ok (q y)) ok rfl (showed_numbered hr F.coin e₂)
    have cn : v.list.coin = n := e₁ ▸ F.coin
    have opened {x} (a : x ∈ B.opened) (s : Shares x.list v.list) : x = v.tossed t (some c) := by
      have hs' := hs.next ok (q 0)
      exact hs'.showed_one ok ((showed_numbered hr F.coin e₂ _).2 (.inl rfl)) (.inl a) s.symm
    have sz : B.Sized v.list := e₁ ▸ F.sized
    have al : u₁.Allows Q H k' (.number v.attempt v.kit c true) := by
      refine ⟨(h₁.sized_made hs ok sz).1, (h₁.sized_made hs ok sz).2, (val 0).1, fun z _ => ⟨fit c rfl, v.list, by rw [h₁.lists, cn, hr, ← e₁]; rfl, fun w => ?_, rfl, rfl⟩⟩
      obtain ⟨x, x₁, x₂⟩ := h₁.own _ w
      obtain rfl := opened x₁ ⟨_, coin_mem _, x₂ ▸ coin_mem _⟩
      obtain ⟨_, _, w⟩ := h₁.shown (.inl x₁) rfl
      cases z.symm.trans w
    refine ⟨al, fun y _ g => ?_⟩
    cases id g.2
    have le := g.le al
    have rc (m) : (B.numbered j (v.tossed t (some c)) r t y).records m = if m = n then some _ else B.records m :=
      (note_records (B := B.send j _)).trans (by rw [← F.coin]; rfl)
    refine h₁.next le (h₁.tidy.next al g) h₁.key h₁.made h₁.committed h₁.tries (fun m => ?_) (fun m x e => ?_) (fun _ => .inl) subset_rfl (fun _ => .inl) (val y).2
      (send rfl ⟨pk.up le, pt⟩) (fun _ _ => .inl) fun _ _ => .inl
    · rw [rc]; split_ifs with w; exacts [(h₁.lists m).trans (by rw [w, hr]; rfl), h₁.lists m]
    · rw [rc] at e; split_ifs at e with w
      swap; · exact .inl e
      cases e; subst w
      have E := (h₁.records m r hr).up le
      refine .inr ⟨E.coin, fun w z => ?_, ?_, E.passed⟩
      · obtain ⟨x, x₁, x₂⟩ := h₁.own _ w
        exact z.2 (opened x₁ ⟨_, coin_mem _, by rw [x₂, ← cn]; exact coin_mem _⟩ ▸ x₁)
      · rintro _ ⟨⟩
        rcases w : u₁.values v.kit with _ | z
        · exact ⟨c, true, rfl, (update_self ..).trans (by rw [w]; rfl), fun _ => rfl⟩
        · obtain ⟨z₁, z₂, z₃, z₄⟩ := z
          obtain ⟨rfl, rfl⟩ := al.2.2.1 _ w; cases g.1 _ w
          refine ⟨_, z₄, rfl, le.values _ _ w, fun lv => (lv.2 ?_).elim⟩
          obtain ⟨x, (x₁ | ⟨n', r', y', x₁, x₂⟩), x₃, -⟩ := h₁.valued.source _ _ _ (Option.map_eq_some_iff.2 ⟨_, w, rfl⟩)
          · exact opened x₁ ⟨_, kit_mem (hs.showed_sized ok (.inl x₁)).one, (show (head x.list).kit = _ from x₃) ▸ kit_mem sz.one⟩ ▸ x₁
          · have F' := hs.records n' r' x₁
            have := hs.one_list ok F.complete F.sized.card x₁ ⟨_, kit_mem F.sized.one, by
              rw [e₁, show (head v.list).kit = (head x.list).kit from x₃.symm, ← (F'.numbered _ x₂).1]; exact kit_mem ((F'.numbered _ x₂).1 ▸ F'.sized.one)⟩
            rw [← F'.coin, this, F.coin, hr] at x₁; cases x₁; rw [e₂] at x₂; cases x₂
  · refine (point (by rw [View.second_eq a.poly]; exact a.keyed.showed) a.chal d fun z => ?_)
    exact h.still rfl rfl rfl rfl rfl rfl rfl (send rfl ⟨(h.called j v (hs.held j n v a.list).2.1).1, z⟩) old
  · have F := hs.records n r a
    have al : u.Allows Q H k (.verdict y.1.attempt y.1.kit c (W.tr y.2)) := h.live hs ok a b e d
    refine ⟨al, fun z _ g => ?_⟩
    cases id g.2
    have rc (m) : (B.note { r with passed := some z.isSome }).records m = if m = n then some _ else B.records m := note_records.trans (by rw [F.coin])
    refine h.next (step al g).1 (step al g).2 h.key h.made h.committed h.tries (fun m => ?_) (fun m x e => ?_) (fun _ => .inl) subset_rfl (fun _ => .inl)
      (h.valued.same fun x _ => showed_ask a F.coin x) old old old
    · rw [rc]; split_ifs with w; exacts [(h.lists m).trans (by rw [w, a]; rfl), h.lists m]
    · rw [rc] at e; split_ifs at e with w
      swap; · exact .inl e
      cases e; subst w
      have E := (h.records m r a).up (step al g).1
      exact .inr ⟨E.coin, E.own, E.numbered, by rintro _ ⟨⟩; exact ⟨z, by rw [← (F.numbered y b).1]; exact update_self .., rfl⟩⟩
  · refine (point (hs.joined_showed ok a) a.chal d fun z => ?_)
    exact h.still rfl rfl rfl rfl rfl rfl rfl old (vote rfl fun P' e => z P' (by rw [a.poly] at e; exact e))
  · have sz := (hs.quorum_sized ok ⟨_, b⟩).1
    have q : Next C B { B with opened := insert v B.opened } := .opens a b d
    have al : u.Allows Q H k (.toss v.list.coin) := h.made.ge (sz.made _ (coin_mem _))
    refine ⟨al, fun t _ g => ?_⟩
    cases id g.2
    have last {u₂} (le : (u.tossed v.list.coin t).Le u₂) (tidy : u₂.Tidy (H := H) (k := k)) (e₁ : u₂.made = u.made) (e₂ : u₂.committed = u.committed)
        (e₃ : u₂.tries = u.tries) (e₄ : u₂.lists = u.lists) (e₅ : u₂.own = (u.tossed v.list.coin t).own) (le' : u.Le u₂)
        (val : Valued { B with opened := insert v B.opened } u₂.pairs) : Tied C' H k { B with opened := insert v B.opened } u₂ := by
      refine h.next le' tidy h.key (e₁ ▸ h.made) (e₂ ▸ h.committed) (e₃ ▸ h.tries) (e₄ ▸ h.lists) (fun _ _ => .inl) (fun n z => ?_) (Set.subset_insert ..)
        (fun x z => z.symm.imp_right ?_) val old old old
      · rw [e₅] at z; simp only [Used.tossed] at z; split_ifs at z
        exacts [z.symm.imp_right fun w => ⟨v, .inl rfl, w.symm⟩, .inl z]
      · rintro rfl; rw [le.coins _ t (update_self ..)]; nofun
    refine ⟨fun e => last .refl (step al g).2 rfl rfl rfl rfl rfl (step al g).1 (h.valued.same fun x w => (showed_opens x).trans (or_iff_right fun z => w (z ▸ e))),
      fun c e => ?_⟩
    have val (y) := h.valued' (y := y) (d := false) (hs.next ok q) ok e showed_opens
    have al₂ : (u.tossed v.list.coin t).Allows Q H k (.number v.attempt v.kit c false) := ⟨(h.sized_made hs ok sz).1, (h.sized_made hs ok sz).2, (val 0).1, fun _ => nofun⟩
    refine ⟨al₂, fun y _ g₂ => ?_⟩
    cases id g₂.2
    exact last Used.le_valued ((step al g).2.next al₂ g₂) rfl rfl rfl rfl rfl
      { (step al g).1 with values := Used.le_valued.values } (val y).2
  · obtain ⟨_, _, c, _, -, -, -, -, x₅, -, -, -, -, x₉⟩ := h.true_burn hs ok ⟨_, b⟩ d
    have al : u.Allows Q H k (.bit v.attempt v.kit (v.chal.getD 0) v.number) := by rw [x₅]; exact x₉
    refine ⟨al, fun t _ g => ?_⟩
    obtain ⟨z, -, -, rfl⟩ := id g
    refine h.plain (step al g).1 (step al g).2 rfl h.made h.committed h.tries rfl rfl rfl rfl rfl old old fun i x e => ?_
    by_cases w : i = j
    · subst w; simp only [update_self] at e; exact e.symm.imp_right (by rintro rfl; simp [Used.judged])
    · exact .inl (by simpa [w] using e)
  · obtain ⟨_, _, c, _, -, -, -, -, -, -, -, -, -, x₉⟩ := h.true_burn hs ok (hs.told j v a.told).1 (hs.told j v a.told).2
    obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 (h.told j v a.told)
    refine ⟨⟨⟨c, x₉⟩, h.told j v a.told⟩, ?_⟩
    rintro r _ ⟨g, rfl⟩
    exact ite fun t => h.still rfl rfl rfl rfl rfl rfl rfl old (vote rfl ⟨z, e, (g z e).1 t⟩)
  · obtain ⟨_, y, c, z, -, -, -, -, x₅, x₆, x₇⟩ := h.only_passes hs ok (.inl ⟨R, G, b⟩)
    exact ⟨⟨_, _, z, by rw [x₅]; exact x₆, x₇⟩, by rintro _ _ rfl; exact h.still rfl rfl rfl rfl rfl rfl rfl old old⟩
  · obtain ⟨i, m⟩ := honest_one ok.few a.votes.1
    obtain ⟨_, y, c, z, -, -, -, -, x₅, x₆, x₇⟩ := h.only_passes hs ok (.inr ⟨i, a.votes.2 i m⟩)
    exact ⟨⟨_, _, z, by rw [x₅]; exact x₆, x₇⟩, by rintro _ _ rfl; exact h.still rfl rfl rfl rfl rfl rfl rfl old old⟩
end Tied
/-- **The rules hold,** and the book is tied to the record of the calls at each end. -/
theorem around_ruled (ok : Bounded W C C') (A : Adversary W α) : Runs (ruled W Q H k) (fun r u => r.2.Sound C ∧ Tied C' H k r.2 u) (around C C' Q A) {} :=
  around_runs ok ruled_mono (Tied C' H k) (fun _ _ _ h => h) (fun _ _ hs h => h.asks hs ok) A
    ⟨.first, nofun, rfl, rfl, rfl, fun _ => rfl, nofun, nofun, nofun, ⟨nofun, by simp [Showed]⟩, nofun, nofun, nofun⟩

end LargeRobust
