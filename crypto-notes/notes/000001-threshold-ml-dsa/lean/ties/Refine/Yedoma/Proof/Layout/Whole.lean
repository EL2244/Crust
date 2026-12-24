import Refine.Yedoma.Proof.Layout.Slots
import Refine.Yedoma.Proof.Layout.Gates
import Refine.Yedoma.Proof.Pieces
import Refine.Yedoma.Proof.Deal.Built
/-! # The whole program of a batch returns -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Builder Program Deal Classical
open _root_.seed_engine.program (Wire Public Picks Ring Family Parties)
open _root_.ExactSeeds.Lines (Bit bit num agree fold NonceFits payNumber)
open profile (Kind)
variable [X : Engine] {E : Sight} {V : Values} {u : Built} {n : Net} {p : Profile} {o : Order} {U : U32} {carried : List New}
  {L : Layout} {l : Slot} {s : ℕ} {counts : List (List ℕ)} {ok : Prop}

abbrev Layout.Done (L : Layout) (V : Values) (n : Net) (ok : Prop) (U : U32) (carried : List New) (counts : List (List ℕ)) :=
  Yedoma.Done V n ok L.profile L.order U (turns L.order carried) L.dealing L.rounds[0]! L.rounds[1]! L.rounds[2]! counts
theorem last_lot (h : l.lots.map Lot.bare = (lotsIn p o s).1) {x₀} (m : x₀ ∈ (lotsIn p o s).1.getLast?) : ∃ x ∈ l.lots.getLast?, x.bare = x₀ :=
  Option.map_eq_some_iff.1 (by rw [← List.getLast?_map, h]; exact m)
theorem Layout.Done.formed (h : L.Done V n ok U carried counts s l) (hp : L.profile.Valid) (ho : L.order.Formed)
    (hf : L.order.Fits L.profile carried) : l.Formed L.profile ∧
      ∀ x ∈ l.lots, x.first + x.count ≤ [L.order.kept.length, L.order.fresh.length, L.order.attempts.length][side x.kind]! := by
  have S := h.sourced
  obtain ⟨z, -, h8⟩ := h.lots
  refine ⟨⟨S.small ho, ⟨S.pools.2.1, S.pools.2.2.1, fun k m => ?_⟩, S.pools.2.2.2.2⟩, fun x m => ?_⟩
  · obtain ⟨g1, g2⟩ := (noncePools_spec (s := s) hp ho hf).2.2.2.2 k (S.pools.1 ▸ m)
    refine ⟨g1, fun y m' => ?_⟩
    obtain ⟨e1, e2, e3⟩ := g2 y m'
    rw [← S.lots] at e1 e2 e3
    have lt : y.1 < l.lots.length := by simpa using e1
    rw [getElem!_pos (l.lots.map Lot.bare) y.1 e1, List.getElem_map] at e2 e3
    rw [getElem!_pos l.lots y.1 lt]
    have := (h8 _ (List.getElem_mem lt)).1
    rw [if_neg (show ¬ l.lots[y.1].kind = _ from e2)] at this
    obtain ⟨q, e, -⟩ := this
    exact ⟨lt, by rw [e]; nofun, e3⟩
  · have e : (x.first, x.count) = share L.profile _ s := (lotsIn_mem (of_bare S.lots m)).2.2.2.2
    have := (share_le (p := L.profile) (s := s) (count := [L.order.kept.length, L.order.fresh.length, L.order.attempts.length][side x.kind]!)).1
    simp only [Lot.bare] at e
    rw [← e] at this; exact this
theorem Layout.Done.holds (h : L.Done V n ok U carried counts s l) (hp : L.profile.Valid) (hU : n.parties.preparers = U) :
    L.Holds n (turns L.order carried) (fun r b => (counts[r]!)[b]!) s l := by
  have S := h.sourced
  obtain ⟨z, -, h8⟩ := h.lots
  have len : l.maskOf.length = (lotsIn L.profile L.order s).2 := by rw [S.masks.2, maskOf_length]
  have kinds : (∃ x ∈ (lotsIn L.profile L.order s).1, x.kind ≠ .Low) ↔ ∃ x ∈ l.lots, x.kind ≠ .Low := by rw [← S.lots]; simp [Lot.bare]
  refine ⟨⟨S.lots, fun x m => ?_⟩, ⟨S.covers.1, S.covers.2.1, S.covers.2.2, S.long.1, by simp [S.long.2.1], by simp [S.long.2.2], ?_⟩,
    ⟨S.pools.2.2.2.1.trans kinds, h.nonces⟩, ⟨h.digits.1, h.digits.2.1, h.digits.2.2.1⟩,
    ⟨fun e x m => S.rounding.1 e x.bare (of_bare S.lots m), fun r m => ?_⟩,
    ⟨len, by rw [S.masks.2]; exact maskOf_lt hp.slots.1 S.masks.1, h.tables.1, h.tables.2.1, len ▸ h.tables.2.2⟩,
    by rw [S.masks.2]; exact maskOf_nodup hp.slots.1 S.masks.1⟩
  · obtain ⟨e1, ⟨y, ⟨e2, e3, e4, -⟩, -⟩, e5⟩ := h8 x m
    exact ⟨e1, e2, e3, fun i hi => ⟨(e4 i hi).1, (e4 i hi).2.1, (e4 i hi).2.2, e5 i hi⟩⟩
  · rw [S.pools.1, ← S.lots, noncePools_bare (lots := l.lots) (by rw [List.map_map]; rfl)]
  · obtain ⟨x₀, m', k, g1, g2, g3, g4⟩ := S.rounding.2 r m
    obtain ⟨x, e, rfl⟩ := last_lot S.lots m'
    have sh : x.count = (share L.profile L.order.attempts.length s).2 := congrArg Prod.snd (low_share S.lots (List.mem_of_getLast? e) k)
    have d := h.differs r m
    have t := h.tops r m
    rw [← sh] at d t
    refine ⟨x, e, k, ⟨g1, g2, g3, ?_⟩, t.1, t.2.1⟩
    rw [hU]
    split
    · rw [if_pos ‹_›] at d g4; exact ⟨d, g4⟩
    · rw [if_neg ‹_›] at d g4; exact ⟨g4.1, d, g4.2⟩
theorem Layout.Done.true (h : L.Done V n ok U carried counts s l) (g : ok) : l.True L V := by
  have S := h.sourced
  obtain ⟨z, h7, h8⟩ := h.lots
  refine ⟨z, h7 g, h.digits.2.2.2 g, fun r m x e => ?_, fun x m a ha j hj => ?_⟩
  · obtain ⟨x₀, m', k, -⟩ := S.rounding.2 r m
    obtain ⟨y, e', rfl⟩ := last_lot S.lots m'
    cases Option.mem_unique e e'
    rw [show x.count = _ from congrArg Prod.snd (low_share S.lots (List.mem_of_getLast? e) k)]
    exact (h.tops r m).2.2 g
  · obtain ⟨-, ⟨y, e1, e2⟩, -⟩ := h8 x m
    obtain ⟨φ, place, got, pay, f1, f2, f3, f4, f5, f6, f7⟩ := e1.2.2.2.2.2 g a ha j hj
    have hl : j * x.count + a < x.lanes := by
      have := Nat.mul_le_mul_right x.count (Nat.succ_le_of_lt hj); rw [Nat.succ_mul] at this; exact lt_of_lt_of_le (Nat.add_lt_add_left ha _) this
    have := e2 g _ hl
    have pn : payNumber (V.row y.1 (j * x.count + a)) = payNumber got := by
      unfold payNumber num
      refine Finset.sum_congr rfl fun i m => ?_
      dsimp only
      rw [f6 10 (by omega) (by omega)]
      split
      · rw [f6 i (by omega) (by omega)]
      · rfl
    have b9 : (1 + V.row y.1 (j * x.count + a) 9).val = if x.kind = .Low then (1 + got 9).val else 0 := by
      rw [f7]; split <;> rfl
    simp only [pn, b9, f5] at this
    exact ⟨φ, place, got, pay, f1, f2, f3, f4, this⟩

omit X in
/-- The price of opening the early and the late entries. -/
theorem open_both (D : Dealing) : (D.entries.map fun e => if e.late = false then 2305 + 25 * e.count else 0).sum +
    (D.entries.map fun e => if e.late = true then 2305 + 25 * e.count else 0).sum = 2305 * D.entries.length + 25 * D.load := by
  unfold Dealing.load
  induction D.entries with
  | nil => simp
  | cons e l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; cases e.late <;> simp <;> omega
theorem whole_gives (H : Below E) (hp : p.Valid) (ho : o.Formed) (hf : o.Fits p carried) (hc : ∀ x ∈ carried, x.turn < lanes)
    (ht : p.Fits u.net.terms) (hU : u.net.parties.preparers = U) (hm : card U = p.m) (h0 : u.net.parties.outsiders = 0#u32)
    (hr : (u.net.run, u.net.guards) = (false, p.guarding (guardsOf o.online U))) : (loose E V).Gives 1000000000 u (Program.whole p o carried) fun r u' => ∀ L ∈ r,
      L.profile = p ∧ L.order = o ∧ L.Stands u'.net U carried ∧ L.lists = u'.state.lists ∧ L.Links u'.net ∧
        (Ok V u' → (∀ l ∈ L.slots, l.2.True L V) ∧ ∀ x ∈ L.powers, ∀ l ∈ x, V.Raised u'.net l) := by
  have C := H.C (V := V)
  have c1 := (perSlot_le hp).1
  have c3 : p.slots * slotCost p ≤ 12620000 := (on_slots hp le_rfl _ _).trans (by omega)
  have sz := hp.sizes
  have n31 : u.net.terms.n.val ≤ 31 := by rw [ht.2.1]; omega
  unfold Program.whole
  refine loose_sound fun s _ _ => get_bind ?_
  rw [s.sets.1, hU]
  have start := (H.deal E V H.B u).1 _ hp.known s n31
  rw [s.sets.1, hU] at start
  refine C.bind ((H.allSources hp ho hf (turns_lt hf hp hc) ⟨start, ⟨⟨nofun, nofun⟩, nofun, nofun⟩, ⟨rfl, rfl⟩, ht.2.2.2,
    by simp [Dealing.new, Dealing.load]; omega⟩ rfl).more c3) (by omega) ?_
  rintro ⟨all, D₁⟩ u₁ a₁ ⟨o₁, f₁, s₁, l₁⟩
  dsimp only at *
  have both := open_both D₁
  have := o₁.size
  clear c3
  refine C.bind (loosen (((H.deal E V H.B u₁).2 D₁ o₁.dealt).2.1 false 1 o₁.shut.1 le_rfl (by omega) (by omega))) (by omega) ?_
  rintro D₂ u₂ a₂ ⟨d₂, p₂, e₂, n₂, t₂, -, b₂, -⟩
  have w₂ := a₁.grows.trans a₂.grows
  refine C.bind (gateRuns_gives H.B C sz.2.1 ho.counts.2.2.2.1 (w₂.within.terms ▸ n31) (by rw [w₂.within.terms, ht.2.2.2]; exact hp.slots.1))
    (by omega) fun gates u₃ a₃ g₃ => ?_
  have w₃ := w₂.trans a₃.grows
  have k₂ : D₂.code = p.codeOf := e₂.1.trans o₁.code.1
  have lt : ∀ l ∈ all, l.1 < p.slots := fun l m => by
    have : l.1 ∈ filled p o p.slots := f₁ ▸ List.mem_map_of_mem m
    exact List.mem_range.1 (List.mem_of_mem_filter this)
  have len : all.length ≤ p.slots := by
    have := congrArg List.length f₁
    have := List.length_filter_le (fun s => decide ((lotsIn p o s).1 ≠ [])) (List.range p.slots)
    simp [filled] at *; omega
  have T := Proof.dealLasts.1
  refine C.bind ((allDrawn_gives H (U := U) (turns := turns o carried) ho ((T _ _ _ a₃.grows.within a₃.grows.calls).1 d₂) k₂
    ((T _ _ _ a₃.grows.within a₃.grows.calls).2 _ _ p₂) fun l m => ⟨by rw [w₃.within.terms, ht.2.2.2]; exact lt l m,
      (s₁ l m).1.extend e₂, (s₁ l m).2.1, (s₁ l m).2.2.1⟩).more (on_slots hp len _ _)) (by omega) ?_
  rintro ⟨all₂, x⟩ u₄ a₄ ⟨x1, x2, x3, x4, x5, x6⟩
  dsimp only at *
  split
  swap
  · exact C.pure nofun
  rename_i steady
  generalize ea : (if NamesNew o then x.nonces else 0) = after
  have al : after ≤ u₄.net.last := by rw [← ea]; split <;> omega
  have w₄ := w₃.trans a₄.grows
  have back₂ : ∀ j (h : j < all₂.length), all₂[j].1 = (all[j]'(x1 ▸ h)).1 ∧ (all[j]'(x1 ▸ h)).2.Like all₂[j].2 ∧
      all₂[j].2.rounding = (all[j]'(x1 ▸ h)).2.rounding := fun j h => by
    obtain ⟨l, e, g⟩ := (x6 j h).1
    rw [List.getElem?_eq_getElem (x1 ▸ h)] at e; cases e; exact g
  refine C.bind (differences_gives H hp ho al fun l m => ?_) (by omega) fun all₃ u₅ a₅ y₅ => ?_
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
    obtain ⟨b1, -, b3⟩ := back₂ j hj
    rw [b1, b3, w₄.within.terms, ht.2.2.2]
    exact ⟨lt _ (List.getElem_mem _), (s₁ _ (List.getElem_mem _)).2.2.2⟩
  have w₂₅ := (a₃.grows.trans a₄.grows).trans a₅.grows
  have cnt₂ : (D₂.entries.map fun e => if e.late = true then 2305 + 25 * e.count else 0) =
      D₁.entries.map fun e => if e.late = true then 2305 + 25 * e.count else 0 := List.ext_getElem (by simpa) fun i h1 h2 => by
    simp only [List.length_map] at h1 h2
    obtain ⟨-, g1, -, g2, -⟩ := e₂.at h2
    rw [getElem!_pos D₂.entries i h1, getElem!_pos D₁.entries i h2] at g1 g2
    simp only [List.getElem_map, g1, g2]
  have d₅ := (T _ _ _ w₂₅.within w₂₅.calls).1 d₂
  have al₅ := al.trans a₅.grows.within.last
  refine C.bind ((loosen (((H.deal E V H.B u₅).2 D₂ d₅).2.1 true _ (t₂ o₁.shut.2) (by omega) (by split <;> omega)
    (by rw [k₂]; split; exacts [.inl (by omega), .inr (Nat.eq_zero_of_not_pos ‹_›)]))).also fun _ _ _ e => open_same d₅ e) (by rw [cnt₂]; omega) ?_
  rw [cnt₂]
  rintro D₃ u₆ a₆ ⟨⟨d₆, p₆, e₆, n₆, -, q₆, b₆, c₆⟩, same⟩
  have p₆' := q₆ 1 ((T _ _ _ w₂₅.within w₂₅.calls).2 _ _ p₂)
  have k₃ : D₃.code = p.codeOf := e₆.1.trans k₂
  have e₁₃ := Proof.dealLasts.2.2.1 _ _ _ e₂ e₆
  have w₆ := (w₄.trans a₅.grows).trans a₆.grows
  have back₃ : ∀ j (h : j < all₃.length), all₃[j] = ((all₂[j]'(y₅.1 ▸ h)).1, { (all₂[j]'(y₅.1 ▸ h)).2 with rounding := all₃[j].2.rounding }) ∧
      (all₂[j]'(y₅.1 ▸ h)).2.Like all₃[j].2 := fun j h => by
    obtain ⟨l, e, g⟩ := (y₅.2 j h).1
    rw [List.getElem?_eq_getElem (y₅.1 ▸ h)] at e; cases e; exact g
  have len₃ : all₃.length ≤ p.slots := by have := y₅.1; omega
  refine C.bind ((allSlots_gives H (U := U) (turns := turns o carried) (r0 := x.nonces) (r1 := after) (r2 := x.digits) hp ho d₆ k₃
    (fun late => by cases late; exacts [⟨_, p₆'⟩, ⟨_, p₆⟩]) (by omega) (by omega) fun j hj => ?_).more (on_slots hp len₃ _ _))
    (by omega) ?_
  · obtain ⟨b1, b2⟩ := back₃ j hj
    obtain ⟨b3, b4, -⟩ := back₂ j (y₅.1 ▸ hj)
    have m := List.getElem_mem (x1 ▸ y₅.1 ▸ hj : j < all.length)
    have e : all₃[j].1 = (all[j]'(x1 ▸ y₅.1 ▸ hj)).1 := by rw [b1]; exact b3
    have dr := (((x6 j (y₅.1 ▸ hj)).2 steady).grow (a₅.grows.trans a₆.grows) (.inr rfl)).same (((s₁ _ m).1.extend e₂).like b4) same
    refine ⟨by rw [e, w₆.within.terms, ht.2.2.2]; exact lt _ m, e ▸ ((s₁ _ m).1.extend e₁₃).like (b4.trans b2), ?_,
      (y₅.2 j hj).2.grow a₆.grows.within⟩
    rw [b1]; exact ⟨dr.1, dr.2, dr.3, dr.4, dr.5⟩
  rintro ⟨all₄, counts⟩ u₇ a₇ ⟨z1, z2, z3, z4⟩
  dsimp only at *
  have w₇ := w₆.trans a₇.grows
  have x5' := x5.trans ((a₅.grows.trans a₆.grows).trans a₇.grows).within.last
  refine C.bind (allPowers_gives H.B C (by rw [z2.1, w₇.within.terms, ht.2.2.2]) (fun r b => (z3 r b).trans (on_slots hp len₃ 116 0))
    (by omega)) (by have := z2.1; omega) fun powers u₈ a₈ g₈ => ?_
  refine loose_sound fun s₈ _ _ => get_bind (C.pure ?_)
  rintro _ ⟨⟩
  have w := w₇.trans a₈.grows
  have all' : ∀ j (h : j < all.length), ∃ l ∈ all₄[j]?, l.1 = all[j].1 ∧ all[j].2.Like l.2 := fun j h => by
    have h₄ : j < all₄.length := by have := y₅.1; omega
    obtain ⟨l, e, g1, g2⟩ := (z4 j h₄).1
    have h₃ : j < all₃.length := by omega
    rw [List.getElem?_eq_getElem h₃] at e; cases e
    obtain ⟨b1, b2⟩ := back₃ j h₃
    obtain ⟨b3, b4, -⟩ := back₂ j (x1 ▸ h)
    exact ⟨_, List.getElem?_eq_getElem h₄, by rw [g1, b1]; exact b3, (b4.trans b2).trans g2⟩
  generalize eL : (⟨p, o, D₃, all₄, powers, gates, u₈.state.lists, [x.nonces, after, x.digits, x.digits + 1]⟩ : Layout) = L
  have done : ∀ l ∈ all₄, L.Done V u₈.net (Ok V u₈) U carried counts l.1 l.2 := fun l m => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
    subst eL
    exact (z4 j hj).2.grow a₈.grows.within (·.back a₈.grows) (k := 0) fun _ _ => ⟨le_rfl, le_rfl⟩
  subst eL
  have last := T D₃ _ _ (a₇.grows.trans a₈.grows).within (a₇.grows.trans a₈.grows).calls
  have g₃₈ := (((a₄.grows.trans a₅.grows).trans a₆.grows).trans a₇.grows).trans a₈.grows
  refine ⟨rfl, rfl, ⟨⟨⟨hp, ho, fun l m => (done l m).formed hp ho hf⟩, w.within.terms ▸ ht, hf, hm, w.within.parties ▸ hU,
    w.within.parties ▸ h0, w.within.run ▸ (Prod.mk.inj hr).1⟩, ⟨rfl, ea.symm, rfl, x4.trans (((a₅.grows.trans a₆.grows).trans a₇.grows).trans a₈.grows).within.last,
      x5'.trans a₈.grows.within.last, by have := s₈.last_lt; omega⟩, ⟨last.1 d₆, k₃, last.2 _ _ p₆', last.2 _ _ p₆, fun i hi late => ?_⟩,
    fun y m => ⟨⟨(s₈.lists y m).1, (s₈.lists y m).2.1⟩, (s₈.lists y m).2⟩, ?_, ⟨?_, _, fun l m => (done l m).holds hp (w.within.parties ▸ hU),
      g₈.1.trans z2.1, fun r hr => ⟨(g₈.2 r (z2.1 ▸ hr)).1, fun b hb => ((g₈.2 r (z2.1 ▸ hr)).2 b hb).1⟩⟩, w.within.guards.trans (Prod.mk.inj hr).2⟩, rfl,
    ⟨⟨(c₆ (b₂.within w₂₅.within)).within (a₇.grows.trans a₈.grows).within, b₆.within (a₇.grows.trans a₈.grows).within⟩, fun g m => ?_,
      fun l m => have S := (done l m).sourced; ⟨S.apart.1, S.apart.2, S.early⟩⟩, fun ok => ⟨fun l m => (done l m).true ok, fun y m l m' => ?_⟩⟩
  · have hi' : i < D₁.entries.length := by dsimp only at hi; omega
    obtain ⟨l, m, r, m', g⟩ := l₁ i hi' ((e₁₃.at hi').2.2.2.1 ▸ late)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
    obtain ⟨l', e, -, b⟩ := all' j hj
    obtain ⟨r', m'', e1, e2⟩ := b.on m'
    exact ⟨l', List.mem_of_getElem? e, r', m'', by simpa only [Under, e1, e2] using g⟩
  · rw [w₂.within.parties, hU, hm] at g₃
    exact ⟨g₃.1, fun t h => (g₃.2 t h).1.grow g₃₈.within⟩
  · refine Eq.trans (List.ext_getElem (by have := y₅.1; simp; omega) fun j h1 h2 => ?_) f₁
    obtain ⟨l, e, g, -⟩ := all' j (by simpa using h2)
    simp only [List.getElem_map]
    rw [List.getElem?_eq_getElem (by simpa using h1)] at e; cases e; exact g
  · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem m
    exact (g₃.2 t ht).2.grow g₃₈.within
  · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem m
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem m'
    have := g₈.2 r (g₈.1 ▸ hr)
    rw [getElem!_pos powers r hr] at this
    have := this.2 b (this.1 ▸ hb)
    rw [getElem!_pos powers[r] b hb] at this
    exact this.raised ok.1

/-- Both claims at once. -/
theorem new_gives (H : Below E) (B : Begins E) (V : Values) (p t U) (o : Order) (carried) (ho : o.Formed) (hc : ∀ x ∈ carried, x.turn < lanes) :
    ∃ r ∈ Layout.new p t U o carried, ∀ a ∈ r.toOption, ∃ n R, E.Plans a.2 n R ∧ a.1.profile = p ∧ a.1.order = o ∧ n.terms = t ∧
      a.1.Stands n U carried ∧ a.1.Links n ∧ (V.Agree n → (∀ x ∈ a.1.lists, ∀ i < x.2.length, V.list x.1 i = x.2[i]!) →
        (∀ l ∈ a.1.slots, l.2.True a.1 V) ∧ ∀ x ∈ a.1.powers, ∀ l ∈ x, V.Raised n l) := by
  unfold Layout.new
  split
  swap
  · exact ⟨_, rfl, nofun⟩
  obtain ⟨hp, ht, hm, hf⟩ : _ ∧ _ ∧ _ ∧ _ := ‹_›
  obtain ⟨b, e, u, h, rfl, u2, u3, u4, u5⟩ := holds_begin (V := V) (U := U) (G := guardsOf o.online U) B hp ht (by have := hp.sizes; omega)
  obtain ⟨r, b', u', e', h', a, g⟩ := whole_gives (V := V) (u := u) H hp ho hf hc ht (by rw [u2]; rfl) hm (by rw [u2]; rfl) u3 b ⟨h, u4⟩
    (show 1000000000 ≤ room - u.size by simp only [room]; omega)
  simp only [Option.mem_def.1 e, e', Option.bind_eq_bind, Option.bind_some]
  cases r with
  | none => exact ⟨_, rfl, nofun⟩
  | some L =>
    obtain ⟨g1, g2, g3, g4, g6, g5⟩ := g L rfl
    obtain ⟨x, e, k⟩ := H.B.finish _ _ _ h'.1.2.1
    refine ⟨x.map (L, ·), by simp [show Build.finish _ = some x from e], fun y m => ?_⟩
    cases x with
    | error => cases m
    | ok P =>
      cases m
      obtain ⟨R, k⟩ := k P rfl
      exact ⟨_, R, k, g1, g2, a.grows.within.terms, g3, g6, fun v l => g5 ⟨v, g4 ▸ l⟩⟩
omit X in
theorem Proof.layoutReturns : LayoutReturns := fun E L p t U o carried ho hc => by
  obtain ⟨r, e, h⟩ := new_gives ⟨L.builds, L.serves, Proof.dealBuilt, Proof.piecesReturn⟩ L.builds ⟨0, 0, 0, 0, 0, 0, 0⟩ p t U o carried ho hc
  exact ⟨r, e, fun x m => by obtain ⟨n, R, h1, h2, h3, h4, h5, -⟩ := h x m; exact ⟨n, R, h1, h2, h3, h4, h5⟩⟩
omit X in
theorem Proof.layoutTrue : LayoutTrue := fun E V L p t U o carried ho hc => by
  obtain ⟨r, e, h⟩ := new_gives ⟨L.builds, L.serves, Proof.dealBuilt, Proof.piecesReturn⟩ L.builds V p t U o carried ho hc
  exact ⟨r, e, fun x m => by obtain ⟨n, R, h1, -, -, -, h5⟩ := h x m; exact ⟨n, R, h1, h5⟩⟩

end Refine.Yedoma
