import LargeRobust.Proof.Local

/-! # Records, quorums and the invariant that holds on all replies -/
noncomputable section
namespace LargeRobust
open Common Common.KeyOnly Finset Function Classical
open scoped Polynomial
open MoulinCores (Chal)
open MoulinTables (Name Item Position Fit)
open LargeTables (Profile Listing Long)
variable {p : Profile} {W : Wires p}

theorem honest_common {C A G : Finset p.Party} (hC : #C ≤ p.f) (h : p.N + p.f < #A + #G) : ∃ i, i ∈ A \ C ∧ i ∈ G \ C := by
  have a := card_union_add_card_inter A G
  have b : #(A ∪ G) ≤ p.N := (card_le_univ _).trans_eq (Fintype.card_fin _)
  obtain ⟨i, hi, e⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := A ∩ G) (by omega)
  exact ⟨i, mem_sdiff.2 ⟨(mem_inter.1 hi).1, e⟩, mem_sdiff.2 ⟨(mem_inter.1 hi).2, e⟩⟩
theorem honest_one {C G : Finset p.Party} (hC : #C ≤ p.f) (h : p.f + 1 ≤ #G) : ∃ i, i ∈ G \ C := by
  obtain ⟨i, hi, e⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := G) (by omega); exact ⟨i, mem_sdiff.2 ⟨hi, e⟩⟩
theorem Bounded.few {C C' : Finset p.Party} (h : Bounded W C C') : #C ≤ p.f := (card_le_card h.sub).trans h.card.le

namespace Book
variable (C : Finset p.Party) (B : Book W)
structure Filed (n : Name) (r : Record W) : Prop where
  (coin : r.list.coin = n) (complete : B.Agreed C (base W r.list)) (sized : B.Sized r.list)
  numbered : ∀ y ∈ r.numbered, y.1.list = r.list ∧ B.Agreed C y.1 ∧ y.1.poly = none ∧ y.1.chal ≠ none ∧ y.1.toss ≠ none
  live : r.live → ∃ y ∈ r.numbered, y.1.toss = some r.toss
  lively : ∀ y ∈ r.numbered, y.1.toss = some r.toss → y.1 ∉ B.opened → r.live
  passed : r.passed ≠ none → r.live
structure Sound : Prop extends Local C B where
  records : ∀ n r, B.records n = some r → B.Filed C n r
  first : ∀ j v, .burn v ∈ B.votes j → v.poly ≠ none → ∃ i, v ∈ B.called i
  keyed : ∀ j, ∀ v ∈ B.called j, v.poly ≠ none → B.Keyed v.list.coin v.second
  opened : ∀ v ∈ B.opened, B.Quorum C (.burn v) ∧ v.poly = none
  told : ∀ j, ∀ v ∈ B.told j, B.Quorum C (.burn v) ∧ v.poly ≠ none
  passes : ∀ j v R, .pass v R ∈ B.votes j → v ∈ B.told j ∧ R.natDegree ≤ p.f ∧ R.eval W.slotE = 1
  unlocks : ∀ j v, .unlock v ∈ B.votes j → v ∈ B.called j ∧ v.poly ≠ none ∧ ∃ r, B.records v.list.coin = some r ∧ r.list = v.list ∧ r.passed = some true
  released : ∀ v ∈ B.released, (∃ R, B.Quorum C (.pass v R)) ∨ ∃ i, .unlock v ∈ B.votes i
/-- A record keeps what it holds. -/
structure _root_.LargeRobust.Record.Le (r r' : Record W) : Prop where
  (list : r'.list = r.list) (toss : r'.toss = r.toss) (numbered : ∀ y ∈ r.numbered, y ∈ r'.numbered) (live : r.numbered ≠ none → (r'.live ↔ r.live))
  passed : ∀ b ∈ r.passed, b ∈ r'.passed
/-- What only grows. -/
structure Grows (B B' : Book W) : Prop where
  (called : ∀ k, B.called k ⊆ B'.called k) (votes : ∀ k, B.votes k ⊆ B'.votes k) (told : ∀ k, B.told k ⊆ B'.told k) (opened : B.opened ⊆ B'.opened)
  (made : B.made ⊆ B'.made) (committed : B.committed ⊆ B'.committed)

variable {C B} {C' : Finset p.Party} {B' : Book W} {j k : p.Party} {l l' : Listing p} {v o : View W} {n m : Name} {r : Record W}
theorem Next.grows (q : Next C B B') : Grows B B' := by
  have s {j v} (B₀ : Book W) (k) : B₀.called k ⊆ (B₀.send j v).called k := fun _ e => send_called.2 (.inr e)
  have t {j x} (B₀ : Book W) (k) : B₀.votes k ⊆ (B₀.vote j x).votes k := fun _ e => vote_votes.2 (.inr e)
  have r {α : Type} (f : p.Party → Set α) (k) : f k ⊆ f k := subset_rfl
  cases q with
  | quiet q =>
    cases q with
    | list => exact ⟨s _, r _, r _, subset_rfl, subset_rfl, subset_rfl⟩
    | burn | unlock => exact ⟨r _, t _, r _, subset_rfl, subset_rfl, subset_rfl⟩
    | _ => exact ⟨r _, r _, r _, subset_rfl, subset_rfl, subset_rfl⟩
  | made => exact ⟨r _, r _, r _, subset_rfl, Set.subset_insert .., subset_rfl⟩
  | commit => exact ⟨r _, r _, r _, subset_rfl, subset_rfl, Set.subset_insert ..⟩
  | complete | number | numbered | release => exact ⟨s _, r _, r _, subset_rfl, subset_rfl, subset_rfl⟩
  | joined | pass => exact ⟨r _, t _, r _, subset_rfl, subset_rfl, subset_rfl⟩
  | opens => exact ⟨r _, r _, r _, Set.subset_insert .., subset_rfl, subset_rfl⟩
  | @tells j => exact ⟨r _, r _, fun k x e => by by_cases z : k = j <;> simp [z] <;> simp_all, subset_rfl, subset_rfl, subset_rfl⟩
  | _ => exact ⟨r _, r _, r _, subset_rfl, subset_rfl, subset_rfl⟩
theorem Agreed.up (h : B.Agreed C v) (g : Grows B B') : B'.Agreed C v := fun j e => g.called j (h j e)
theorem Quorum.up {x} (h : B.Quorum C x) (g : Grows B B') : B'.Quorum C x := let ⟨G, a, b⟩ := h; ⟨G, a, fun i e => g.votes i (b i e)⟩
theorem Next.called_back (q : Next C B B') (e : v ∈ B'.called k) : v ∈ B.called k ∨ (B.Joins k v.list ∧ v = base W v.list) ∨
    (∃ n o t c, B.Numbers k n o ∧ v = o.tossed t c) ∨ ∃ n o c P, B.Releases k n o c ∧ v = o.third P := by
  cases q with
  | quiet q =>
    cases q with
    | list a => rcases send_called.1 e with ⟨rfl, rfl⟩ | e; exacts [.inr (.inl ⟨a, rfl⟩), .inl e]
    | _ => exact .inl e
  | complete a => rcases send_called.1 e with ⟨rfl, rfl⟩ | e; exacts [.inr (.inl ⟨a, rfl⟩), .inl e]
  | number a | numbered a => rcases send_called.1 e with ⟨rfl, rfl⟩ | e; exacts [.inr (.inr (.inl ⟨_, _, _, _, a, rfl⟩)), .inl e]
  | release a => rcases send_called.1 e with ⟨rfl, rfl⟩ | e; exacts [.inr (.inr (.inr ⟨_, _, _, _, a, rfl⟩)), .inl e]
  | _ => exact .inl e
theorem Next.votes_back (q : Next C B B') {x} (e : x ∈ B'.votes k) : x ∈ B.votes k ∨ (∃ v, x = .burn v ∧ (B.Burns k v ∨ ∃ G c P, B.Joined C k v G c P)) ∨
    (∃ v R, x = .pass v R ∧ B.Passes k v R) ∨ ∃ n v r, x = .unlock v ∧ B.lists k n = some v ∧ v.poly ≠ none ∧ B.records n = some r ∧ r.list = v.list ∧ r.passed = some true := by
  cases q with
  | quiet q =>
    cases q with
    | burn a => rcases vote_votes.1 e with ⟨rfl, rfl⟩ | e; exacts [.inr (.inl ⟨_, rfl, .inl a⟩), .inl e]
    | unlock a b c d f => rcases vote_votes.1 e with ⟨rfl, rfl⟩ | e; exacts [.inr (.inr (.inr ⟨_, _, _, rfl, a, b, c, d, f⟩)), .inl e]
    | _ => exact .inl e
  | joined a => rcases vote_votes.1 e with ⟨rfl, rfl⟩ | e; exacts [.inr (.inl ⟨_, rfl, .inr ⟨_, _, _, a⟩⟩), .inl e]
  | pass a => rcases vote_votes.1 e with ⟨rfl, rfl⟩ | e; exacts [.inr (.inr (.inl ⟨_, _, rfl, a⟩)), .inl e]
  | _ => exact .inl e
theorem Next.sets_back (q : Next C B B') : (∀ v ∈ B'.opened, v ∈ B.opened ∨ B.Quorum C (.burn v) ∧ v.poly = none) ∧
    (∀ k, ∀ v ∈ B'.told k, v ∈ B.told k ∨ B.Quorum C (.burn v) ∧ v.poly ≠ none) ∧
    ∀ v ∈ B'.released, v ∈ B.released ∨ (∃ R, B.Quorum C (.pass v R)) ∨ ∃ G, B.Counts C G (p.f + 1) (.unlock v) := by
  cases q with
  | quiet q => cases q <;> exact ⟨fun _ => .inl, fun _ _ => .inl, fun _ => .inl⟩
  | opens _ a b => exact ⟨fun v e => e.symm.imp_right (by rintro rfl; exact ⟨⟨_, a⟩, b⟩), fun _ _ => .inl, fun _ => .inl⟩
  | @tells j v G _ a b =>
    refine ⟨fun _ => .inl, fun k u e => ?_, fun _ => .inl⟩
    by_cases z : k = j
    · subst z; simp only [update_self] at e; exact e.symm.imp_right (by rintro rfl; exact ⟨⟨_, a⟩, b⟩)
    · exact .inl (by simpa [z] using e)
  | finish _ a => exact ⟨fun _ => .inl, fun _ _ => .inl, fun v e => e.symm.imp_right (by rintro rfl; exact .inl ⟨_, _, a⟩)⟩
  | help a => exact ⟨fun _ => .inl, fun _ _ => .inl, fun v e => e.symm.imp_right (by rintro rfl; exact .inr ⟨_, a.votes⟩)⟩
  | _ => exact ⟨fun _ => .inl, fun _ _ => .inl, fun _ => .inl⟩

namespace Sound
variable (h : B.Sound C) (ok : Bounded W C C')
include h ok
theorem signer (s : #l.signers = p.T) : ∃ i, i ∈ l.signers \ C := honest_one ok.few (by have := ok.ok.quorum; omega)
theorem voter {x} (q : B.Quorum C x) : ∃ i, x ∈ B.votes i :=
  let ⟨_, a, b⟩ := q; let ⟨i, e⟩ := honest_one ok.few (le_trans (by have := ok.ok.quorum; omega) a); ⟨i, b i e⟩
theorem member {x} (q : B.Quorum C x) (s : #l.signers = p.T) : ∃ i ∈ l.signers \ C, x ∈ B.votes i :=
  let ⟨G, a, b⟩ := q; let ⟨i, e, e'⟩ := honest_common (A := l.signers) (G := G) ok.few (by have := ok.ok.quorum; omega); ⟨i, e, b i e'⟩
theorem quorum_sized (q : B.Quorum C (.burn v)) : B.Sized v.list ∧ v.toss ≠ none := let ⟨i, e⟩ := h.voter ok q; ⟨h.sized i _ (.inr ⟨v, e, rfl⟩), (h.burnt i v e).1⟩
/-- (a), first half. -/
theorem one_burn {v'} (q : B.Quorum C (.burn v)) (q' : B.Quorum C (.burn v')) (s : Shares v.list v'.list) : v' = v := by
  obtain ⟨G, a, b⟩ := q; obtain ⟨G', a', b'⟩ := q'
  obtain ⟨i, e, e'⟩ := honest_common (A := G) (G := G') ok.few (by have := ok.ok.quorum; omega)
  exact (h.single i v v' (b i e) (b' i e') s).symm
/-- (a), second half. -/
theorem burn_list (q : B.Quorum C (.burn v)) (hr : B.records n = some r) (s : Shares v.list r.list) : r.list = v.list :=
  let F := h.records n r hr; let ⟨i, e, b⟩ := h.member ok q F.sized.card
  (h.once i _ _ (.inr ⟨v, b, rfl⟩) (.inl (F.complete i e)) s).symm
theorem one_list (a : B.Agreed C (base W l)) (s : #l.signers = p.T) (hr : B.records n = some r) (e : Shares l r.list) : r.list = l :=
  let F := h.records n r hr
  let ⟨i, x, y⟩ := honest_common (A := l.signers) (G := r.list.signers) ok.few (by have := ok.ok.base.overlap; have := F.sized.card; omega)
  (h.once i _ _ (.inl (a i x)) (.inl (F.complete i y)) e).symm
/-- A list that j may join shares no item with a complete list, if it is complete with j. -/
theorem joins_new (t : B.Joins j l) (a : (B.listed j l).Agreed C (base W l)) (hr : B.records n = some r) : ¬ Shares l r.list := fun e => by
  have F := h.records n r hr
  obtain ⟨i, x, y⟩ := honest_common (A := l.signers) (G := r.list.signers) ok.few (by have := ok.ok.base.overlap; have := F.sized.card; have := t.2.1.1; omega)
  rcases send_called.1 (a i x) with ⟨rfl, -⟩ | z
  · exact h.fresh t.2.2 (.inl (F.complete i y)) e
  · have := h.once i _ _ (.inl z) (.inl (F.complete i y)) e
    have hj := (h.honest j _ (t.2.2 _ (coin_mem l) ▸ Option.some_ne_none _)).1
    exact h.fresh t.2.2 (.inl (F.complete j (mem_sdiff.2 ⟨this ▸ t.1, hj⟩))) e
theorem untossed (t : B.Joins j l) (a : (B.listed j l).Agreed C (base W l)) : B.records l.coin = none := by_contra fun z => by
  obtain ⟨r, z⟩ := Option.ne_none_iff_exists'.1 z
  exact h.joins_new ok t a z ⟨_, coin_mem l, (h.records _ r z).coin ▸ coin_mem _⟩
omit ok in
theorem same_second {u u' : View W} (a : u ∈ B.called j) (b : u' ∈ B.called j) (e : u.list = u'.list) (t : u.toss ≠ none) (t' : u'.toss ≠ none) : u.second = u'.second := by
  rcases h.chain j u a u' b e with (x | x | x) | (x | x | x)
  exacts [(t (x ▸ rfl)).elim, by rw [x]; rfl, by rw [x], (t' (x ▸ rfl)).elim, by rw [x]; rfl, by rw [x]]
/-- At a Number that completes, the record is that of the list and has no number. -/
theorem aligned {t c} (a : B.Numbers j n o) (hr : B.records n = some r) (ag : (B.send j (o.tossed t c)).Agreed C (o.tossed t c)) : r.list = o.list ∧ r.numbered = none := by
  obtain ⟨x₁, x₂, x₃⟩ := h.held j n o a.list
  have e : r.list = o.list := by
    refine h.one_list ok (fun i hi => ?_) (h.sized j _ (h.touched x₂)).card hr ⟨_, coin_mem _, by rw [x₁, ← (h.records n r hr).coin]; exact coin_mem _⟩
    rcases send_called.1 (ag i hi) with ⟨rfl, -⟩ | z
    exacts [(h.views _ o x₂).2.1, (h.views i _ z).2.1]
  refine ⟨e, by_contra fun z => ?_⟩
  obtain ⟨y, z⟩ := Option.ne_none_iff_exists'.1 z
  obtain ⟨y₁, y₂, -, -, y₅⟩ := (h.records n r hr).numbered y z
  have hj := (h.honest j _ (a.holds.2 _ (coin_mem _) ▸ Option.some_ne_none _)).1
  have := x₃ _ (y₂ j (mem_sdiff.2 ⟨by rw [y₁, e]; exact (h.views j o x₂).1, hj⟩)) (y₁.trans e)
  rcases this with w | w | w <;> exact y₅ (by rw [w] <;> exact a.toss)
theorem records_up (q : Next C B B') (hr : B.records n = some r) : ∃ r', B'.records n = some r' ∧ r.Le r' := by
  have same : ∃ r', B.records n = some r' ∧ r.Le r' := ⟨r, hr, rfl, rfl, fun _ => id, fun _ => .rfl, fun _ => id⟩
  have note {r₀ r' : Record W} {m} {B₀ : Book W} (e : B₀.records = B.records) (h₀ : B.records m = some r₀) (c : r'.list = r₀.list) (le : r₀.Le r') :
      ∃ r'', (B₀.note r').records n = some r'' ∧ r.Le r'' := by
    rw [note_records, c, (h.records m r₀ h₀).coin, e]; split_ifs with z
    · subst z; cases hr.symm.trans h₀; exact ⟨_, rfl, le⟩
    · exact same
  cases q with
  | quiet q => cases q <;> exact same
  | @complete j l t a b =>
    refine ⟨r, (note_records (B := B.listed j l)).trans ((if_neg ?_).trans hr), rfl, rfl, fun _ => id, fun _ => .rfl, fun _ => id⟩
    rintro rfl; rw [h.untossed ok a b] at hr; cases hr
  | numbered a _ b c =>
    have := (h.aligned ok a b c).2
    exact note rfl b rfl ⟨rfl, rfl, by simp [this], fun z => (z this).elim, fun _ => id⟩
  | ask a _ b => exact note rfl a rfl ⟨rfl, rfl, fun _ => id, fun _ => .rfl, by simp [b]⟩
  | _ => exact same
theorem keyed_up (q : Next C B B') (a : B.Keyed n v) : B'.Keyed n v := a.imp (q.grows.opened ·) fun ⟨r, b, y, c, d⟩ =>
  let ⟨r', e, le⟩ := h.records_up ok q b; ⟨r', e, y, le.numbered y c, d.1, le.toss ▸ d.2⟩
omit h ok in
theorem _root_.LargeRobust.Book.Filed.up (F : B.Filed C n r) (g : Grows B B') : B'.Filed C n r :=
  ⟨F.coin, F.complete.up g, F.sized.mono g.made g.committed, fun y e => let ⟨a, b, c⟩ := F.numbered y e; ⟨a, b.up g, c⟩, F.live,
    fun y e a b => F.lively y e a fun z => b (g.opened z), F.passed⟩
theorem next (q : Next C B B') : B'.Sound C := by
  have g := q.grows
  refine ⟨h.toLocal.next q, fun m x z => ?_, fun k v e w => ?_, fun k v e w => ?_, fun v e => ?_, fun k v e => ?_, fun k v R e => ?_, fun k v e => ?_, fun v e => ?_⟩
  · have old (z : B.records m = some x) := (h.records m x z).up g
    have note {r' : Record W} {B₀ : Book W} (e : B₀.records = B.records) (z : (B₀.note r').records m = some x) (F : B'.Filed C r'.list.coin r') : B'.Filed C m x := by
      rw [note_records, e] at z; split_ifs at z with u
      · cases z; exact u ▸ F
      · exact old z
    cases q with
    | quiet q => cases q <;> exact old z
    | @complete j l t a b =>
      exact note (B₀ := B.listed j l) rfl z ⟨rfl, b, (h.sized_free a.2.1 a.2.2).mono g.made g.committed, nofun, nofun, nofun, fun z => (z rfl).elim⟩
    | @numbered j n o t c r y a _ b d =>
      have F := (h.records n r b).up g
      obtain ⟨e₁, e₂⟩ := h.aligned ok a b d
      refine note (B₀ := B.send j _) rfl z ⟨rfl, F.complete, F.sized, ?_, fun u => ⟨_, rfl, congrArg some u.1⟩, ?_, fun u => ?_⟩
      · rintro _ ⟨⟩; exact ⟨e₁.symm, d, by rw [h.numbers_base a]; rfl, nofun, nofun⟩
      · rintro _ ⟨⟩ u w; exact ⟨Option.some.inj u, w⟩
      · obtain ⟨y, w, -⟩ := F.live (F.passed u); rw [e₂] at w; cases w
    | ask a b =>
      have F := (h.records _ _ a).up g
      exact note rfl z ⟨rfl, F.complete, F.sized, F.numbered, F.live, F.lively, fun _ => b⟩
    | _ => exact old z
  · have up (a : ∃ i, v ∈ B.called i) : ∃ i, v ∈ B'.called i := a.imp fun i => (g.called i ·)
    rcases q.votes_back e with e | ⟨_, ⟨⟩, (a | a) | ⟨G, c, P, a⟩⟩ | ⟨_, _, ⟨⟩, -⟩ | ⟨_, _, _, ⟨⟩, -⟩
    · exact up (h.first k v e w)
    · exact up ⟨k, (h.held k _ v a.2.1).2.1⟩
    · exact (w a.1).elim
    · obtain ⟨i, b⟩ := honest_one ok.few a.votes.1; exact up (h.first i v (a.votes.2 i b) w)
  · rcases q.called_back e with e | ⟨-, a⟩ | ⟨n, o, t, c, a, rfl⟩ | ⟨n, o, c, P, a, rfl⟩
    · exact h.keyed_up ok q (h.keyed k v e w)
    · exact (w (a ▸ rfl)).elim
    · exact (w (by rw [h.numbers_base a]; rfl)).elim
    · refine h.keyed_up ok q ?_
      rw [show (o.third P).second = o from View.second_eq a.poly, show (o.third P).list.coin = n from (h.held k n o a.list).1]; exact a.keyed
  · exact ((q.sets_back.1 v e).elim (h.opened v) id).imp_left (·.up g)
  · exact ((q.sets_back.2.1 k v e).elim (h.told k v) id).imp_left (·.up g)
  · rcases q.votes_back e with e | ⟨_, ⟨⟩, -⟩ | ⟨_, _, ⟨⟩, a⟩ | ⟨_, _, _, ⟨⟩, -⟩
    exacts [(h.passes k v R e).imp_left (g.told k ·), ⟨g.told k a.told, a.deg, a.one⟩]
  · have up (a : v ∈ B.called k ∧ v.poly ≠ none ∧ ∃ r, B.records v.list.coin = some r ∧ r.list = v.list ∧ r.passed = some true) :
        v ∈ B'.called k ∧ v.poly ≠ none ∧ ∃ r, B'.records v.list.coin = some r ∧ r.list = v.list ∧ r.passed = some true :=
      let ⟨a, b, r, c, d, e⟩ := a; let ⟨r', x, le⟩ := h.records_up ok q c; ⟨g.called k a, b, r', x, le.list.trans d, le.passed _ e⟩
    rcases q.votes_back e with e | ⟨_, ⟨⟩, -⟩ | ⟨_, _, ⟨⟩, -⟩ | ⟨n, _, r, ⟨⟩, a, b, c, d, f⟩
    exacts [up (h.unlocks k v e), up ⟨(h.held k n v a).2.1, b, r, (h.held k n v a).1 ▸ c, d, f⟩]
  · rcases q.sets_back.2.2 v e with e | ⟨R, e⟩ | ⟨G, e⟩
    · exact (h.released v e).imp (·.imp fun _ a => a.up g) (·.imp fun i => (g.votes i ·))
    · exact .inl ⟨R, e.up g⟩
    · obtain ⟨i, b⟩ := honest_one ok.few e.1; exact .inr ⟨i, g.votes i (e.2 i b)⟩
/-- (b). -/
theorem no_release (q : B.Quorum C (.burn v)) (w : v.poly = none) {u : View W} (e : u.list = v.list) (z : u.poly ≠ none) : ¬ B.Agreed C u := fun a =>
  let ⟨i, x, b⟩ := h.member ok q (h.quorum_sized ok q).1.card
  have c := a i (e ▸ x)
  z ((h.how i v b (e ▸ (h.views i u c).2.1)).2 w u c e)
/-- A view that an honest signer has released on, and whose d₂ is not opened, lies on a live record. -/
theorem live_of (e : v ∈ B.called j) (w : v.poly ≠ none) (no : v.second ∉ B.opened) :
    ∃ r y, B.records v.list.coin = some r ∧ r.list = v.list ∧ r.numbered = some (v.second, y) ∧ r.live ∧ v.toss = some r.toss := by
  obtain ⟨r, a, y, b, c, d⟩ := (h.keyed j v e w).resolve_left no
  have F := h.records _ r a
  obtain ⟨y₁, y₂⟩ := y; cases c
  exact ⟨r, y₂, a, (F.numbered _ b).1.symm, b, F.lively _ b d no, d⟩
theorem live_of_quorum (q : B.Quorum C (.burn v)) (w : v.poly ≠ none) :
    ∃ r y, B.records v.list.coin = some r ∧ r.list = v.list ∧ r.numbered = some (v.second, y) ∧ r.live ∧ v.toss = some r.toss := by
  obtain ⟨i, e⟩ := h.voter ok q
  obtain ⟨i', e'⟩ := h.first i v e w
  exact h.live_of ok e' w fun z => w (congrArg View.poly (h.one_burn ok q (h.opened _ z).1 (.refl _))).symm
theorem live_of_unlock (e : .unlock v ∈ B.votes j) : ∃ r y, B.records v.list.coin = some r ∧ r.list = v.list ∧ r.numbered = some (v.second, y) ∧ r.live ∧
    v.toss = some r.toss ∧ r.passed = some true := by
  obtain ⟨a, b, r, c, d, f⟩ := h.unlocks j v e
  have F := h.records _ r c
  have lv := F.passed (by simp [f])
  obtain ⟨y, x, t⟩ := F.live lv
  obtain ⟨y₁, y₂, y₃, -, y₅⟩ := F.numbered y x
  have hj := (h.honest j _ fun z => by have := h.gone j _ (h.touched a) _ (coin_mem _); rw [z] at this; exact this).1
  have := h.same_second (y₂ j (mem_sdiff.2 ⟨by rw [y₁, d]; exact (h.views j v a).1, hj⟩)) a (y₁.trans d) y₅ ((h.views j v a).2.2.1.third b).1
  rw [View.second_eq y₃] at this
  exact ⟨r, y.2, c, d, this ▸ x, lv, (congrArg View.toss this).symm.trans t, f⟩
/-- A view with a quorum on d₂ is the view of a complete Number on its list. -/
theorem opened_numbered (q : B.Quorum C (.burn v)) (w : v.poly = none) {u : View W} (e : u.list = v.list) (a : B.Agreed C u) (z : u.poly = none) (t : u.toss ≠ none) : u = v := by
  obtain ⟨i, x, b⟩ := h.member ok q (h.quorum_sized ok q).1.card
  have c := a i (e ▸ x)
  have := h.same_second c (h.how i v b (e ▸ (h.views i u c).2.1)).1 e t (h.quorum_sized ok q).2
  rwa [View.second_eq z, View.second_eq rfl, View.second_eq w] at this
end Sound
theorem Sound.first' : Sound C ({} : Book W) := by
  refine ⟨.first, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
end Book

end LargeRobust
