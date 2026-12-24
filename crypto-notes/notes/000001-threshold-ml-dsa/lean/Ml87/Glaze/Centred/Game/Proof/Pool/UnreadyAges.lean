import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadySeats
-- A copy of `Glaze.Centred.Game.Proof.Pool.UnreadyAges` at the constants of ML-DSA-87.
/-! # How a seat ages -/
noncomputable section
namespace Glaze.Game.Hybrid.Links
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type} (C : Finset (Party Γ.ρ))
variable {C}

/-- A seat at a later time. -/
structure Ages (q q' : Seat Γ) : Prop where
  step : q.step ≤ q'.step
  set : q'.set = q.set
  order : q'.order = q.order
  own : 1 ≤ q.step → q'.own = q.own
  lines : 2 ≤ q.step → q'.lines = q.lines
  seed : 3 ≤ q.step → q'.seed = q.seed
  lam : 3 ≤ q.step → q'.lam = q.lam
  links : 4 ≤ q.step → q'.links = q.links
  commits : 6 ≤ q.step → q'.commits = q.commits
theorem Ages.size {q q' : Seat Γ} (h : Ages q q') : q'.size = q.size := congrArg Order.size h.order
/-- A seat before and after the call `x`. -/
structure Turn (x : Mid Γ) (s s' : St Γ) (i : Party Γ.ρ) (id : B32) (q q' : Seat Γ) : Prop extends Ages q q' where
  next : q.step < 6 → q'.step ≤ q.step + 1
  two : q.step = 1 → q'.step = 2 → ∃ tr id' lines, x = .pool i tr id (.pool2 id' lines)
  three : q.step = 2 → q'.step = 3 → ∃ (sd : Party Γ.ρ → B32) (tr : Bytes), s'.1.tr = some tr ∧
    (∀ l ∈ q'.set, s'.2.sec.table ((0, id, l), 0, sd l) = some (q'.lines l).2.1) ∧
    s'.2.toss.table (.toss tr q'.order.sn id (onSet q'.set fun l => ((q'.lines l).1, (q'.lines l).2.1, sd l))) = some q'.seed
  five : q.step = 4 → q'.step = 5 → ∃ tr id' sd seed, x = .pool i tr id (.pool5 id' sd) ∧
    (∀ l ∈ q.set, s'.2.sec.table ((1, id, l), 0, sd l) = some (q.lines l).2.2) ∧
    s'.2.toss.table (.checkSeed id q.seed (onSet q.set fun l => ((q.lines l).2.2, sd l))) = some seed ∧
    (∀ n < q.size, s'.2.toss.table (.weights seed n) ≠ none) ∧
    s'.2.toss.table (.view q.seed seed ((List.range q.size).map q.links)) ≠ none
  six : q.step = 5 → q'.step = 6 → ∃ tr id' a, x = .pool i tr id (.pool6 id' q'.commits) ∧ q'.commits i = q.commit ∧
    s'.2 = s.2.withName (2, id, i) q.share q.commit a
theorem Ages.refl (q : Seat Γ) : Ages q q :=
  ⟨le_rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem Turn.refl {x : Mid Γ} {s s' : St Γ} {i : Party Γ.ρ} {id : B32} (q : Seat Γ) : Turn x s s' i id q q :=
  ⟨.refl q, fun _ => Nat.le_succ _, by omega, by omega, by omega, by omega⟩
variable {Qr : ℕ} {x : Mid Γ} {s s' : St Γ}
theorem Step.moved (hs : Seated C s) (h : Step C Qr x s s') : s'.1.seats = s.1.seats ∨ ∃ i id p', s'.1.seats = (s.1.sit i id p').seats ∧
    (s.1.seats i id = none ∧ p'.step = 0 ∨ ∃ p ∈ s.1.seats i id, Turn x s s' i id p p') := by
  cases h
  case idle a _ => exact .inl a.seats
  case make | take => exact .inl rfl
  case join id P i v known t' hi hP mem new hv _ k pads =>
    refine .inr ⟨_, _, _, rfl, .inl ⟨Option.eq_none_iff_forall_ne_some.2 fun p e => ?_, rfl⟩⟩
    obtain ⟨P', hP', S⟩ := hs.seat i id p e
    cases hP.symm.trans hP'; exact new S.taken
  case enter hp st a => exact .inr ⟨_, _, _, a.seats, .inr ⟨_, hp, ⟨⟨by simp [st], rfl, rfl, by omega, by omega, by omega, by omega,
    by omega, by omega⟩, by simp [st], by omega, by omega, by omega, by omega⟩⟩⟩
  case pool2 hp st _ a => exact .inr ⟨_, _, _, a.seats, .inr ⟨_, hp, ⟨⟨by simp [st], rfl, rfl, fun _ => rfl, by omega, by omega, by omega,
    by omega, by omega⟩, by simp [st], fun _ _ => ⟨_, _, _, rfl⟩, by omega, by omega, by omega⟩⟩⟩
  case pool3 hp st tr a _ b c _ _ => exact .inr ⟨_, _, _, a.seats, .inr ⟨_, hp, ⟨⟨by simp [st], rfl, rfl, fun _ => rfl, fun _ => rfl,
    by omega, by omega, by omega, by omega⟩, by simp [st], by omega, fun _ _ => ⟨_, _, tr, b, c⟩, by omega, by omega⟩⟩⟩
  case pool4 hp st a => exact .inr ⟨_, _, _, a.seats, .inr ⟨_, hp, ⟨⟨by simp [st], rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, by omega, by omega⟩, by simp [st], by omega, by omega, by omega, by omega⟩⟩⟩
  case pool5 hp st a _ b c d e => exact .inr ⟨_, _, _, a.seats, .inr ⟨_, hp, ⟨⟨by simp [st], rfl, rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, by omega⟩, by simp [st], by omega, by omega, fun _ _ => ⟨_, _, _, _, rfl, b, c, d, e⟩,
    by omega⟩⟩⟩
  case pool6 hp st b a => exact .inr ⟨_, _, _, a.seats, .inr ⟨_, hp, ⟨⟨by simp [st], rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, by omega⟩, by simp [st], by omega, by omega, by omega, fun _ _ => ⟨_, _, _, rfl, b, rfl⟩⟩⟩⟩
  case pool7 hp st k a _ _ => exact .inr ⟨_, _, _, a.seats, .inr ⟨_, hp, ⟨⟨by dsimp only; omega, rfl, rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, by omega, by omega, by omega, by omega, by omega⟩⟩⟩
theorem Step.forth (hs : Seated C s) (h : Step C Qr x s s') {l id q} (hq : s.1.seats l id = some q) :
    ∃ q' ∈ s'.1.seats l id, Ages q q' := by
  rcases h.moved hs with e | ⟨i, id', p', e, k⟩
  · exact ⟨q, e ▸ hq, .refl q⟩
  by_cases c : id = id' ∧ l = i
  · obtain ⟨rfl, rfl⟩ := c
    rcases k with ⟨k, -⟩ | ⟨p, hp, k⟩
    · cases k.symm.trans hq
    · cases hq.symm.trans hp; exact ⟨p', e ▸ sit_self .., k.toAges⟩
  · exact ⟨q, by rw [e, sit_ne _ _ c]; exact hq, .refl q⟩
theorem Step.back (hs : Seated C s) (h : Step C Qr x s s') {l id q'} (hq : s'.1.seats l id = some q') (st : 1 ≤ q'.step) :
    ∃ q ∈ s.1.seats l id, Turn x s s' l id q q' := by
  rcases h.moved hs with e | ⟨i, id', p', e, k⟩
  · exact ⟨q', e ▸ hq, .refl q'⟩
  by_cases c : id = id' ∧ l = i
  · obtain ⟨rfl, rfl⟩ := c
    rw [e, sit_self] at hq; cases hq
    exact k.resolve_left fun k => by omega
  · exact ⟨q', by rwa [e, sit_ne _ _ c] at hq, .refl q'⟩
theorem Step.hold (hs : Seated C s) (h : Step C Qr x s s') {id S L} (k : Hold C s.1 id S L) : Hold C s'.1 id S L := fun l hl => by
  obtain ⟨q, hq, st, e⟩ := k l hl
  obtain ⟨q', hq', a⟩ := h.forth hs hq
  exact ⟨q', hq', st.trans a.step, a.lines st ▸ e⟩
/-- A list that all honest members hold was held before, or this call is the last second step. -/
theorem Step.held (hs : Seated C s) (h : Step C Qr x s s') {id S L} (k : Hold C s'.1 id S L) : Hold C s.1 id S L ∨
    ∃ m ∈ S \ C, ∃ q ∈ s.1.seats m id, q.step = 1 ∧ ∃ q' ∈ s'.1.seats m id, q'.step = 2 ∧ q'.own = q.own ∧
      (∃ tr id' lines, x = .pool m tr id (.pool2 id' lines)) ∧ ∀ l ≠ m, s'.1.seats l id = s.1.seats l id := by
  by_contra n
  obtain ⟨n₁, n₂⟩ := not_or.1 n
  refine n₁ fun l hl => ?_
  obtain ⟨q', hq', st, e⟩ := k l hl
  obtain ⟨q, hq, a⟩ := h.back hs hq' (by omega)
  by_cases c : 2 ≤ q.step
  · exact ⟨q, hq, c, a.lines c ▸ e⟩
  have := a.next (by omega)
  refine absurd ⟨l, hl, q, hq, by omega, q', hq', by omega, a.own (by omega), a.two (by omega) (by omega), fun m hm => ?_⟩ n₂
  rcases h.moved hs with e | ⟨i, id', p', e, -⟩
  · rw [e]
  · rw [e, sit_ne _ _ fun c' => ?_]
    rw [e, sit_ne _ _ fun c'' => hm (c'.2.trans c''.2.symm)] at hq'
    cases hq.symm.trans hq'; omega
theorem Step.same (h : Step C Qr x s s') : s'.1.lists = s.1.lists ∧ (∀ tr, s.1.tr = some tr → s'.1.tr = some tr) ∧
    s'.2.toss.tags = s.2.toss.tags ∧ ∀ z v, s.2.toss.table z = some v → s'.2.toss.table z = some v := by
  cases h
  case idle a b => exact ⟨a.lists, a.tr, b.tags, b.toss⟩
  case make | take => exact ⟨rfl, fun _ => id, rfl, fun _ _ => id⟩
  case join b _ => exact ⟨rfl, fun _ => id, b.tags, b.toss⟩
  case enter a | pool2 a | pool4 a | pool6 a => exact ⟨a.lists, a.tr, rfl, fun _ _ => id⟩
  case pool3 a b _ _ _ _ | pool5 a b _ _ _ _ | pool7 a b _ => exact ⟨a.lists, a.tr, b.tags, b.toss⟩
theorem Step.unready (h : Step C Qr x s s') (un : s'.2.toss.unready) : s.2.toss.unready ∨ ∃ i id, ∃ p ∈ s.1.seats i id, p.step = 6 ∧
    ¬ (s.1.Sound C id p (named C s.2.1 id) ∧ s.2.toss.tags id = some p.seed) ∧
    ∃ o : Party Γ.ρ → Ext × B32, (∀ l ∈ p.set, s'.2.sec.table ((2, id, l), o l) = some (p.commits l)) ∧ ∑ l ∈ p.set, (o l).1 = 0 := by
  cases h
  case idle b | join b _ | pool3 b _ _ _ _ | pool5 b _ _ _ _ => exact .inl (b.unready un)
  case pool7 hp st _ _ _ b => exact (b un).imp_right fun k => ⟨_, _, _, hp, st, k⟩
  all_goals exact .inl un
theorem Closes.same (h : Closes C x s s') : s'.1.seats = s.1.seats ∧ s'.1.tr = s.1.tr ∧ s'.2.1 = s.2.1 ∧ s'.2.sec = s.2.sec ∧
    (s'.2.toss.unready → s.2.toss.unready) := by
  cases h
  case met a => exact ⟨rfl, rfl, rfl, rfl, a⟩
  all_goals exact ⟨rfl, rfl, rfl, rfl, id⟩

/-! ## The records -/
theorem note_hit {T} {g : Ghost Γ} (h : g.hit) : (note C x s T g).hit := by
  unfold note; split
  · rcases s.1.seats _ _ with _ | p
    · exact h
    · dsimp only [Option.elim]; split <;> exact h
  · exact .inl h
  · exact h
theorem note_keeps {T} (g : Ghost Γ) {l id q} (hq : s.1.seats l id = some q) (st : q.step ≠ 4) : (note C x s T g).seed l id = g.seed l id ∧
    (note C x s T g).view l id = g.view l id ∧ (note C x s T g).weights l id = g.weights l id := by
  unfold note; split
  · rename_i i _ id' _ _
    rcases e : s.1.seats i id' with _ | p
    · exact ⟨rfl, rfl, rfl⟩
    · dsimp only [Option.elim]; split
      · by_cases a : l = i
        · subst a
          have b : id ≠ id' := fun b => by subst b; cases hq.symm.trans e; contradiction
          simp [update_of_ne b]
        · simp [update_of_ne a]
      · exact ⟨rfl, rfl, rfl⟩
  all_goals exact ⟨rfl, rfl, rfl⟩
theorem note_five {T} (g : Ghost Γ) {i tr id id' sd p seed} (hp : s.1.seats i id = some p) (st : p.step = 4)
    (e : T (.checkSeed id p.seed (onSet p.set fun l => ((p.lines l).2.2, sd l))) = some seed) :
    let g' := note C (.pool i tr id (.pool5 id' sd)) s T g
    g'.seed i id = seed ∧ g'.view i id = (T (.view p.seed seed ((List.range p.size).map p.links))).getD 0 ∧
      g'.weights i id = fun n => (T (.weights seed n)).getD 0 := by
  unfold note
  dsimp only
  rw [hp]
  dsimp only [Option.elim]
  rw [if_pos st, e]
  simp only [update_self, Option.getD_some, and_self]

end Glaze.Game.Hybrid.Links
