import Consensus.Receipts.Proof.Holders
/-! # On a timely chain each honest post counts -/
namespace Consensus.Receipts
open Finset
variable {N w : ℕ} {honest : Finset (Fin N)}

/-- The entry of member j for the running stage is in. -/
def Done (b : Board N) (j : Fin N) : Prop :=
  match b.stage with
  | .posts => j ∈ b.now.senders
  | .heads => j ∈ b.now.readers
  | .shows => j ∈ b.now.shown
  | .bundles => j ∈ b.now.lateReaders

def Stage.rank : Stage → ℕ
  | .posts => 0
  | .heads => 1
  | .shows => 2
  | .bundles => 3

structure Good (w : ℕ) (honest : Finset (Fin N)) (b : Board N) : Prop where
  part : honest ⊆ b.now.participants
  send : b.stage ≠ .posts → honest ⊆ b.now.senders
  noFirst : b.stage = .posts → ∀ j, b.now.first j = none
  noSecond : b.stage ≠ .bundles → ∀ j, b.now.second j = none
  fair : ∀ j ∈ honest, ∀ x ∈ b.now.first j, honest ∩ b.now.senders ⊆ x.1 ∧
    (b.now.Bound → honest ∩ b.now.boundSenders ⊆ x.2)
  fairLate : ∀ j ∈ honest, ∀ x ∈ b.now.second j, honest ∩ b.now.shown ⊆ x
  late : 2 ≤ b.stage.rank → b.now.Bound ∧ honest ⊆ b.now.readers
  shown : b.stage = .bundles → honest ∩ b.now.owing (quorum N) ⊆ b.now.shown
  time : b.since ≤ b.start + b.stage.rank * w

/-- A round that has just opened. -/
theorem Good.fresh {r k : ℕ} {P : Finset (Fin N)} {l : List (Closed N)} (h : honest ⊆ P) :
    Good w honest ⟨r, k, .posts, k, { participants := P }, l⟩ :=
  ⟨h, fun x => absurd rfl x, fun _ _ => rfl, fun _ _ => rfl, fun j _ x hx => by simp at hx,
    fun j _ x hx => by simp at hx, fun x => by simp [Stage.rank] at x, fun x => by simp at x, by simp⟩

theorem bound_parts {R : Round N} (h : R.Bound) : R.HasParts := by
  refine lt_of_lt_of_le h (card_le_card fun s hs => ?_)
  simp only [Round.boundSenders, Round.partedSenders, mem_filter, mem_univ, true_and] at hs ⊢
  obtain ⟨p, hp, hk⟩ := hs
  exact ⟨p, hp, by rw [hk]; decide⟩

theorem owed_bound {R : Round N} {s : Fin N} (h : R.owed s ≠ ∅) : R.Bound := by
  by_contra hb
  exact h (by simp [Round.owed, hb])

theorem Good.disjoint {b : Board N} (h : Good w honest b) : ∀ s ∈ honest, Disjoint (b.now.owed s) honest := by
  intro s hs
  refine disjoint_left.2 fun j hj hh => ?_
  unfold Round.owed at hj
  split at hj
  · rename_i hb
    simp only [mem_filter, mem_univ, true_and] at hj
    obtain ⟨x, hx, hn⟩ := hj
    exact hn ((h.fair j hh x hx).2 hb.1 (mem_inter.2 ⟨hs, hb.2⟩))
  · simp at hj

theorem Good.standing {b : Board N} (h : Good w honest b) (hf : #honestᶜ ≤ faults N) (hs : b.stage ≠ .posts)
    (hr : honest ⊆ b.now.readers ∨ ∀ s ∈ b.now.senders, quorum N ≤ #(b.now.named s)) :
    honest ⊆ b.now.standing (quorum N) := by
  intro s hh
  refine mem_filter.2 ⟨h.send hs hh, ?_, le_trans (card_le_card ?_) hf⟩
  · rcases hr with hr | hr
    · refine le_trans (card_honest hf) (card_le_card fun j hj => ?_)
      have := hr hj
      simp only [Round.readers, Round.named, mem_filter, mem_univ, true_and] at this ⊢
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 this
      exact ⟨x, hx, (h.fair j hj x hx).1 (mem_inter.2 ⟨hh, h.send hs hh⟩)⟩
    · exact hr s (h.send hs hh)
  · intro j hj
    exact mem_compl.2 (disjoint_left.1 (h.disjoint s hh) hj)

theorem Good.close {b : Board N} (h : Good w honest b) {k : ℕ} (hk : k ≤ b.since + w)
    (hc : honest ⊆ b.now.counted (quorum N)) (hp : b.now.HasParts → honest ⊆ b.now.readers) :
    Served (quorum N) w honest ⟨b.round, b.start, k, b.now⟩ := by
  have ht := h.time
  refine ⟨hc, h.disjoint, hp, ?_⟩
  show k ≤ b.start + (if b.now.Bound then 4 else 2) * w
  split
  · have : b.stage.rank * w ≤ 3 * w := Nat.mul_le_mul_right _ (by cases b.stage <;> decide)
    omega
  · rename_i hb
    have : b.stage.rank ≤ 1 := by
      by_contra hx
      exact hb (h.late (by omega)).1
    have : b.stage.rank * w ≤ 1 * w := Nat.mul_le_mul_right _ this
    omega

theorem Good.enter {b : Board N} (h : Good w honest b) {k : ℕ} (hk : k ≤ b.since + w) {s : Stage}
    (hs : s.rank = b.stage.rank + 1) (h1 : honest ⊆ b.now.senders)
    (h2 : 2 ≤ s.rank → b.now.Bound ∧ honest ⊆ b.now.readers)
    (h3 : s = .bundles → honest ∩ b.now.owing (quorum N) ⊆ b.now.shown) : Good w honest (b.enter s k) := by
  have hb : b.stage ≠ .bundles := by
    intro x
    rw [x] at hs
    cases s <;> simp [Stage.rank] at hs
  refine ⟨h.part, fun _ => h1, fun x => ?_, fun _ => h.noSecond hb, h.fair, h.fairLate, h2, h3, ?_⟩
  · have : s = .posts := x
    rw [this] at hs
    simp [Stage.rank] at hs
  · have := h.time
    show k ≤ b.start + s.rank * w
    rw [hs, Nat.add_mul]
    omega

/-- What the end of a block can do: nothing, a new stage, or a close that serves the honest members. -/
inductive Ends (w : ℕ) (honest : Finset (Fin N)) (b : Board N) (k : ℕ) : Board N → Prop
  | stays : k < b.since + w → Ends w honest b k b
  | enters (s : Stage) : Good w honest (b.enter s k) → Ends w honest b k (b.enter s k)
  | closes : Served (quorum N) w honest ⟨b.round, b.start, k, b.now⟩ → Ends w honest b k (b.close (quorum N) k)

theorem Good.advance {b : Board N} (h : Good w honest b) (hf : #honestᶜ ≤ faults N) {k : ℕ} (hk : k ≤ b.since + w)
    (hd : b.since + w ≤ k → ∀ j ∈ honest, (b.stage = .shows → j ∈ b.now.owing (quorum N)) → Done b j) :
    Ends w honest b k (b.advance (quorum N) w k) := by
  unfold Board.advance
  cases hs : b.stage <;> simp only []
  · have all : b.since + w ≤ k → honest ⊆ b.now.senders := fun x j hj => by
      simpa [Done, hs] using hd x j hj (by simp [hs])
    split
    · rename_i hc
      refine .enters _ (h.enter hk (by simp [hs, Stage.rank]) ?_ (by simp [Stage.rank]) (by simp))
      exact hc.2.elim all fun x => h.part.trans x
    · rename_i hc
      refine .stays ?_
      by_contra hx
      exact hc ⟨le_trans (card_honest hf) (card_le_card (all (by omega))), .inl (by omega)⟩
  · have hne : b.stage ≠ .posts := by simp [hs]
    have all : b.since + w ≤ k → honest ⊆ b.now.readers := fun x j hj => by
      simpa [Done, hs] using hd x j hj (by simp [hs])
    split
    · rename_i hc
      have hp : b.now.HasParts → honest ⊆ b.now.readers := fun x =>
        hc.elim all fun y => y.elim (fun z => (h.send hne).trans z) fun z => absurd x z.1
      have hst := h.standing hf hne
        (hc.elim (fun x => .inl (all x)) fun y => y.elim (fun z => .inl ((h.send hne).trans z)) fun z => .inr z.2)
      split
      · rename_i ho
        refine .closes (h.close hk (fun s hh => mem_filter.2 ⟨hst hh, .inl ?_⟩) hp)
        by_contra hx
        have : s ∈ b.now.owing (quorum N) := mem_filter.2 ⟨hst hh, hx⟩
        simp [ho] at this
      · rename_i ho
        obtain ⟨s, hs'⟩ := nonempty_iff_ne_empty.2 ho
        have hb := owed_bound (mem_filter.1 hs').2
        exact .enters _
          (h.enter hk (by simp [hs, Stage.rank]) (h.send hne) (fun _ => ⟨hb, hp (bound_parts hb)⟩) (by simp))
    · rename_i hc
      exact .stays (by by_contra hx; exact hc (.inl (by omega)))
  · have hne : b.stage ≠ .posts := by simp [hs]
    have hl := h.late (by simp [hs, Stage.rank])
    have hst := h.standing hf hne (.inl hl.2)
    split
    · rename_i hc
      have all : honest ∩ b.now.owing (quorum N) ⊆ b.now.shown := fun j hj =>
        hc.elim (fun x => by simpa [Done, hs] using hd x j (mem_inter.1 hj).1 fun _ => (mem_inter.1 hj).2)
          fun x => x (mem_inter.1 hj).2
      split
      · rename_i ho
        refine .closes (h.close hk (fun s hh => mem_filter.2 ⟨hst hh, .inl ?_⟩) fun _ => hl.2)
        by_contra hx
        have := all (mem_inter.2 ⟨hh, mem_filter.2 ⟨hst hh, hx⟩⟩)
        simp [ho] at this
      · exact .enters _ (h.enter hk (by simp [hs, Stage.rank]) (h.send hne) (fun _ => hl) fun _ => all)
    · rename_i hc
      exact .stays (by by_contra hx; exact hc (.inl (by omega)))
  · have hne : b.stage ≠ .posts := by simp [hs]
    have hl := h.late (by simp [hs, Stage.rank])
    have hst := h.standing hf hne (.inl hl.2)
    split
    · rename_i hc
      refine .closes (h.close hk (fun s hh => mem_filter.2 ⟨hst hh, ?_⟩) fun _ => hl.2)
      by_cases hx : b.now.owed s = ∅
      · exact .inl hx
      have hsh := h.shown hs (mem_inter.2 ⟨hh, mem_filter.2 ⟨hst hh, hx⟩⟩)
      have byAll : honest ⊆ b.now.lateReaders → quorum N ≤ #(b.now.namedBundle s) := fun hr => by
        refine le_trans (card_honest hf) (card_le_card fun j hj => ?_)
        have := hr hj
        simp only [Round.lateReaders, Round.namedBundle, mem_filter, mem_univ, true_and] at this ⊢
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 this
        exact ⟨x, hx, h.fairLate j hj x hx (mem_inter.2 ⟨hh, hsh⟩)⟩
      refine .inr (hc.elim (fun x => byAll fun j hj => ?_) fun y =>
        y.elim (fun z => byAll (hst.trans z)) fun z => z s hsh)
      simpa [Done, hs] using hd x j hj (by simp [hs])
    · rename_i hc
      exact .stays (by by_contra hx; exact hc (.inl (by omega)))

theorem mem_put {α : Type} {g : Fin N → Option α} {s j : Fin N} {v : α}
    (h : j ∈ univ.filter fun i => (g i).isSome) : j ∈ univ.filter fun i => (Function.update g s (some v) i).isSome := by
  simp only [mem_filter, mem_univ, true_and] at h ⊢
  by_cases hj : j = s
  · subst hj
    simp
  · rwa [Function.update_of_ne hj]

theorem Done.put {b : Board N} {j : Fin N} (h : Done b j) (e : Entry N) : Done { b with now := b.now.put e } j := by
  unfold Done at h ⊢
  cases hs : b.stage <;> simp only [hs] at h ⊢ <;> cases e <;> first | exact h | exact mem_put h

theorem Done.apply {q : ℕ} {b : Board N} {j : Fin N} (h : Done b j) (e : Entry N) : Done (b.apply q e) j := by
  unfold Board.apply
  split
  · exact h.put e
  · exact h

theorem Done.fold {q : ℕ} {j : Fin N} (l : List (Entry N)) {b : Board N} (h : Done b j) :
    Done (l.foldl (Board.apply q) b) j := by
  induction l generalizing b with
  | nil => exact h
  | cons e l ih => exact ih (h.apply e)

theorem Same.senders {a b : Board N} (h : Same a b) (hs : a.stage ≠ .posts) : b.now.senders = a.now.senders := by
  simp [Round.senders, h.posts hs]

theorem Same.boundSenders {a b : Board N} (h : Same a b) (hs : a.stage ≠ .posts) :
    b.now.boundSenders = a.now.boundSenders := by
  simp [Round.boundSenders, h.posts hs]

theorem Same.bound {a b : Board N} (h : Same a b) (hs : a.stage ≠ .posts) : b.now.Bound = a.now.Bound := by
  simp only [Round.Bound, h.boundSenders hs]

theorem Same.shown {a b : Board N} (h : Same a b) (hs : a.stage ≠ .shows) : b.now.shown = a.now.shown := by
  simp [Round.shown, h.shows hs]

theorem Same.owing {a b : Board N} (h : Same a b) (q : ℕ) (hs : a.stage = .shows) : b.now.owing q = a.now.owing q := by
  have h1 := h.posts (by simp [hs])
  have h2 := h.first (by simp [hs])
  simp only [Round.owing, Round.standing, Round.senders, Round.named, Round.owed, Round.Bound, Round.boundSenders, h1, h2]
  rfl

theorem put_mem {α : Type} (g : Fin N → Option α) (s : Fin N) (v : α) :
    s ∈ univ.filter fun i => (Function.update g s (some v) i).isSome := by simp

theorem of_filled {α : Type} {g : Fin N → Option α} {s : Fin N} (h : g s ≠ none) :
    s ∈ univ.filter fun i => (g i).isSome := by simpa [Option.isSome_iff_ne_none] using h

/-- An honest member's entry for the running stage is taken, or its place is filled already. -/
theorem done_of_due {q : ℕ} {a b : Board N} (hs : Same a b) {j : Fin N} (hj : j ∈ honest)
    (hp : j ∈ a.now.participants) {e : Entry N} (hd : Due a.round a.stage j e) (hfair : Fair honest a e)
    (ho : a.stage = .shows → j ∈ a.now.owing q) : Done (b.apply q e) j := by
  have hp' : j ∈ b.now.participants := hs.part ▸ hp
  unfold Board.apply
  cases e with
  | post r s p =>
    obtain ⟨h1, h2, rfl⟩ := hd
    have hb : b.stage = .posts := hs.stage.trans h1
    split
    · simp only [Done, hb]
      exact put_mem _ _ _
    · rename_i hn
      simp only [Done, hb]
      exact of_filled fun x => hn ⟨h2.trans hs.round.symm, hb, hp', x⟩
  | heads r s H P =>
    obtain ⟨h1, h2, rfl⟩ := hd
    have hb : b.stage = .heads := hs.stage.trans h1
    have hf := hfair hj h2 h1
    split
    · simp only [Done, hb]
      exact put_mem _ _ _
    · rename_i hn
      have hne : a.stage ≠ .posts := by simp [h1]
      simp only [Done, hb]
      exact of_filled fun x =>
        hn ⟨h2.trans hs.round.symm, hb, hp', x, hs.senders hne ▸ hf.1, hs.boundSenders hne ▸ hf.2.1⟩
  | shows r s n =>
    obtain ⟨h1, h2, rfl⟩ := hd
    have hb : b.stage = .shows := hs.stage.trans h1
    split
    · simp only [Done, hb]
      exact put_mem _ _ _
    · rename_i hn
      simp only [Done, hb]
      exact of_filled fun x => hn ⟨h2.trans hs.round.symm, hb, hs.owing q h1 ▸ ho h1, x⟩
  | bundles r s S =>
    obtain ⟨h1, h2, rfl⟩ := hd
    have hb : b.stage = .bundles := hs.stage.trans h1
    have hf := hfair hj h2 h1
    split
    · simp only [Done, hb]
      exact put_mem _ _ _
    · rename_i hn
      simp only [Done, hb]
      exact of_filled fun x =>
        hn ⟨h2.trans hs.round.symm, hb, hp', x, hs.shown (by simp [h1]) ▸ hf.1⟩

theorem done_fold {q : ℕ} {a : Board N} {j : Fin N} (hj : j ∈ honest) (hp : j ∈ a.now.participants) {e : Entry N}
    (hd : Due a.round a.stage j e) (hfair : Fair honest a e) (ho : a.stage = .shows → j ∈ a.now.owing q)
    (l : List (Entry N)) (he : e ∈ l) (b : Board N) (hs : Same a b) : Done (l.foldl (Board.apply q) b) j := by
  induction l generalizing b with
  | nil => cases he
  | cons e' l ih =>
    rcases List.mem_cons.1 he with rfl | he
    · exact (done_of_due hs hj hp hd hfair ho).fold l
    · exact ih he _ (hs.apply e')

theorem Good.put {a b : Board N} (hs : Same a b) (h : Good w honest b) {e : Entry N} (hfair : Fair honest a e)
    (ha : b.Admits (quorum N) e) : Good w honest { b with now := b.now.put e } := by
  cases e with
  | post r s p =>
    have h1 := h.noFirst ha.2.1
    have h2 := h.noSecond (by rw [ha.2.1]; decide)
    refine ⟨h.part, fun x => absurd ha.2.1 x, h.noFirst, h.noSecond, fun j _ x hx => ?_, h.fairLate, fun x => ?_,
      fun x => ?_, h.time⟩
    · have : b.now.first j = some x := hx
      rw [h1 j] at this
      cases this
    · have : 2 ≤ b.stage.rank := x
      simp [ha.2.1, Stage.rank] at this
    · have : b.stage = .bundles := x
      simp [ha.2.1] at this
  | heads r j H P =>
    have hst : a.stage = .heads := hs.stage ▸ ha.2.1
    have hne : a.stage ≠ .posts := by simp [hst]
    refine ⟨h.part, h.send, fun x => ?_, h.noSecond, fun i hi x hx => ?_, h.fairLate, fun x => ?_, fun x => ?_,
      h.time⟩
    · have : b.stage = .posts := x
      simp [ha.2.1] at this
    · have hx' : Function.update b.now.first j (some (H, P)) i = some x := hx
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self] at hx'
        cases hx'
        have hf := hfair hi (hs.round ▸ ha.1) hst
        exact ⟨(hs.senders hne ▸ hf.2.2.1 : honest ∩ b.now.senders ⊆ H),
          fun hB => (hs.boundSenders hne ▸ hf.2.2.2 (hs.bound hne ▸ hB) : honest ∩ b.now.boundSenders ⊆ P)⟩
      · rw [Function.update_of_ne hij] at hx'
        exact h.fair i hi x hx'
    · have : 2 ≤ b.stage.rank := x
      simp [ha.2.1, Stage.rank] at this
    · have : b.stage = .bundles := x
      simp [ha.2.1] at this
  | shows r s n =>
    have h2 := h.noSecond (by rw [ha.2.1]; decide)
    refine ⟨h.part, h.send, h.noFirst, h.noSecond, h.fair, fun j _ x hx => ?_, h.late, fun x => ?_, h.time⟩
    · have : b.now.second j = some x := hx
      rw [h2 j] at this
      cases this
    · have : b.stage = .bundles := x
      simp [ha.2.1] at this
  | bundles r j S =>
    have hst : a.stage = .bundles := hs.stage ▸ ha.2.1
    refine ⟨h.part, h.send, h.noFirst, fun x => absurd ha.2.1 x, h.fair, fun i hi x hx => ?_, h.late, h.shown, h.time⟩
    have hx' : Function.update b.now.second j (some S) i = some x := hx
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self] at hx'
      cases hx'
      exact (hs.shown (by simp [hst]) ▸ (hfair hi (hs.round ▸ ha.1) hst).2 : honest ∩ b.now.shown ⊆ S)
    · rw [Function.update_of_ne hij] at hx'
      exact h.fairLate i hi x hx'

/-- Each entry that an honest member had in a block of the running stage has taken effect. -/
def Seen (honest : Finset (Fin N)) (B : Blocks N) (h : ℕ) (b : Board N) : Prop :=
  ∀ k, b.since < k → k ≤ h → ∀ j ∈ honest, ∀ e ∈ B.entries k, Due b.round b.stage j e →
    (b.stage = .shows → j ∈ b.now.owing (quorum N)) → Done b j

/-- The invariant of a run after height h. -/
structure Inv (w : ℕ) (honest : Finset (Fin N)) (live : ℕ → Bool) (B : Blocks N) (h : ℕ) (b : Board N) : Prop where
  part : honest ⊆ b.now.participants
  closed : ∀ c ∈ b.closed, live c.round → Served (quorum N) w honest c
  now : live b.round → Good w honest b ∧ Seen honest B h b ∧ h < b.since + w

theorem advance_cases (q w : ℕ) (b : Board N) (k : ℕ) :
    b.advance q w k = b ∨ (∃ s, b.advance q w k = b.enter s k) ∨ b.advance q w k = b.close q k := by
  unfold Board.advance
  cases b.stage <;> simp only [] <;> (repeat' split) <;>
    first
      | exact .inl rfl
      | exact .inr (.inr rfl)
      | exact .inr (.inl ⟨_, rfl⟩)

theorem fold_same (q : ℕ) (l : List (Entry N)) (a : Board N) : Same a (l.foldl (Board.apply q) a) :=
  (fold_ind (q := q) (P := fun _ => True) l a (Same.refl a) trivial fun _ _ _ _ _ _ => trivial).1

theorem inv_run {live : ℕ → Bool} (E : ℕ) (B : Blocks N) (hw : 0 < w) (hf : #honestᶜ ≤ faults N) (h1 : live 1)
    (ht : Timely (quorum N) w B E honest live) : ∀ h ≤ E, Inv w honest live B h (run (quorum N) w B h) := by
  intro h
  induction h with
  | zero =>
    intro _
    exact ⟨subset_univ _, fun c hc => by simp [run] at hc,
      fun _ => ⟨Good.fresh (subset_univ _), fun k h1 h2 => by omega, by simpa [run] using hw⟩⟩
  | succ h ih =>
    intro hE
    have hi := ih (by omega)
    set a := before (quorum N) w B h with ha
    have hia : honest ⊆ a.now.participants ∧ (∀ c ∈ a.closed, live c.round → Served (quorum N) w honest c) ∧
        (live a.round → Good w honest a ∧ Seen honest B h a ∧ h < a.since + w) := by
      rw [ha]
      unfold before Board.overtake
      split
      · exact ⟨hi.part, hi.closed, hi.now⟩
      · exact ⟨hi.part, hi.closed, fun _ => ⟨Good.fresh hi.part, fun k h1 h2 => by simp at h1; omega, by simp; omega⟩⟩
    obtain ⟨hpart, hclosed, hnow⟩ := hia
    set b := (B.entries (h + 1)).foldl (Board.apply (quorum N)) a with hb
    have hs : Same a b := fold_same _ _ a
    have hrun : run (quorum N) w B (h + 1) = b.advance (quorum N) w (h + 1) := rfl
    have hpb : honest ⊆ b.now.participants := hs.part ▸ hpart
    have hcb : ∀ c ∈ b.closed, live c.round → Served (quorum N) w honest c := hs.closed ▸ hclosed
    have opened : ∀ P, honest ⊆ P → ∀ r l, (∀ c ∈ l, live c.round → Served (quorum N) w honest c) →
        Inv w honest live B (h + 1) ⟨r, h + 1, .posts, h + 1, { participants := P }, l⟩ := fun P hP r l hl =>
      ⟨hP, hl, fun _ => ⟨Good.fresh hP, fun k h1 h2 => by simp at h1; omega, by simpa using hw⟩⟩
    rw [hrun]
    by_cases hl : live a.round
    · obtain ⟨hg, hseen, hlt⟩ := hnow hl
      obtain ⟨hfair, hdue⟩ := ht h (by omega) hl
      have hgb := (fold_ind (q := quorum N) (P := Good w honest) (B.entries (h + 1)) a (Same.refl a) hg
        fun b hs hb e he had => hb.put hs (hfair e he) had).2
      have seen : Seen honest B (h + 1) b := by
        intro k h1 h2 j hj e he hd ho
        rw [hs.round, hs.stage] at hd
        have ho' : a.stage = .shows → j ∈ a.now.owing (quorum N) := fun x => hs.owing _ x ▸ ho (hs.stage.trans x)
        rcases Nat.lt_or_ge k (h + 1) with hk | hk
        · exact (hseen k (hs.since ▸ h1) (by omega) j hj e he hd ho').fold _
        · have : k = h + 1 := by omega
          subst this
          exact done_fold hj (hg.part hj) hd (hfair e he) ho' _ he a (Same.refl a)
      have hsince := hs.since
      have hend := Good.advance (b := b) hgb hf (k := h + 1) (by omega) fun hl j hj ho => by
        obtain ⟨k, hk, e, he, hd⟩ := hdue (by show a.since + w = h + 1; omega) j hj fun x => hs.owing _ x ▸ ho (hs.stage.trans x)
        exact seen (h + 1 - k) (by omega) (by omega) j hj e he (by rw [hs.round, hs.stage]; exact hd) ho
      generalize b.advance (quorum N) w (h + 1) = d at hend
      cases hend with
      | stays hk => exact ⟨hpb, hcb, fun _ => ⟨hgb, seen, hk⟩⟩
      | enters s hge =>
        exact ⟨hpb, hcb, fun _ => ⟨hge, fun k h1 h2 => by simp [Board.enter] at h1; omega,
          by simpa [Board.enter] using hw⟩⟩
      | closes hserved =>
        refine opened _ ?_ _ _ fun c hc hlc => ?_
        · split
          · exact hserved.1
          · exact hpb
        · rcases List.mem_cons.1 hc with rfl | hc
          · exact hserved
          · exact hcb c hc hlc
    · have hlb : ¬live b.round := hs.round ▸ hl
      rcases advance_cases (quorum N) w b (h + 1) with he | ⟨s, he⟩ | he <;> rw [he]
      · exact ⟨hpb, hcb, fun x => absurd x hlb⟩
      · exact ⟨hpb, hcb, fun x => absurd x hlb⟩
      · refine opened _ ?_ _ _ fun c hc hlc => ?_
        · rw [if_neg fun x => hlb (by rw [x]; exact h1)]
          exact hpb
        · rcases List.mem_cons.1 hc with rfl | hc
          · exact absurd hlc hlb
          · exact hcb c hc hlc

theorem counts_holds : Counts := fun _ _ E B _ _ hw hf h1 ht =>
  have h := inv_run E B hw hf h1 ht E le_rfl
  ⟨h.closed, h.part, fun x => (h.now x).2.2⟩

theorem supplied_holds : Supplied := by
  intro N w E B honest live D hN hw hf h1 htr ht c hc hl s hs
  have hh := (holders_holds N w E B honest D hN hf htr).2 c hc
  obtain ⟨p, hp, hcard, hpart⟩ := hh.2 s hs
  obtain ⟨⟨p', hp', hhead⟩, -⟩ := hh.1 s (mem_filter.1 hs).1
  obtain rfl : p' = p := Option.mem_unique hp' hp
  have hserved := (counts_holds N w E B honest live hw hf h1 ht).1 c hc hl
  refine ⟨p', hp, hhead, fun hB hk j hj => ?_⟩
  refine (hpart hB hk j (mem_inter.2 ⟨hj, hserved.2.2.1 (bound_parts hB) hj⟩)).imp_right fun ho => ⟨ho, ?_⟩
  exact lt_of_lt_of_le (hcard (ne_empty_of_mem ho))
    (card_le_card fun i hi => mem_filter.2 ⟨(mem_filter.1 hi).1, (mem_filter.1 hi).2.2 j ho⟩)

theorem start_le (q w : ℕ) (B : Blocks N) (h : ℕ) : (run q w B h).start ≤ h := by
  induction h with
  | zero => simp [run]
  | succ h ih =>
    have ha : (before q w B h).start ≤ h + 1 := by
      unfold before Board.overtake
      split
      · omega
      · simp
    have hs := (fold_same q (B.entries (h + 1)) (before q w B h)).start
    have hrun : run q w B (h + 1) = ((B.entries (h + 1)).foldl (Board.apply q) (before q w B h)).advance q w (h + 1) :=
      rfl
    rw [hrun]
    rcases advance_cases q w ((B.entries (h + 1)).foldl (Board.apply q) (before q w B h)) (h + 1) with
      he | ⟨s, he⟩ | he <;> rw [he]
    · omega
    · exact hs ▸ ha
    · simp [Board.close]

/-- The count of time from height g, while the k rounds from r run. -/
structure Span (w g r k : ℕ) (b : Board N) : Prop where
  low : r ≤ b.round
  done : ∀ x, r ≤ x → x < r + k → x < b.round → ∃ d ∈ b.closed, d.round = x
  time : b.round < r + k → b.start + 2 * r * w ≤
    g + 2 * (b.round + b.closed.countP fun c => r ≤ c.round ∧ c.round < r + k ∧ c.data.Bound) * w

theorem windows_holds : Windows := by
  intro N w E g k c B honest live hw hf h1 ht r hlive hroot hc hE
  have hgE : g ≤ E := by omega
  have span : ∀ n, g + n ≤ E → Span w g r k (run (quorum N) w B (g + n)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨le_rfl, fun x h1 _ h3 => absurd h3 (not_lt.2 h1), fun _ => ?_⟩
      have := start_le (quorum N) w B g
      show (run (quorum N) w B g).start + 2 * r * w ≤ g + 2 * (r + _) * w
      nlinarith [Nat.zero_le ((List.countP (fun c : Closed N => decide (r ≤ c.round ∧ c.round < r + k ∧ c.data.Bound))
        (run (quorum N) w B g).closed) * w)]
    | succ n ih =>
      intro hn
      have hsp := ih (by omega)
      have hinv := inv_run E B hw hf h1 ht (g + n + 1) hn
      have hspa : Span w g r k (before (quorum N) w B (g + n)) := by
        unfold before Board.overtake
        split
        · exact hsp
        · rename_i hne
          have := hroot (g + n) (by omega) (by omega) hne
          exact ⟨by have := hsp.low; simp; omega, fun x h1 h2 _ => hsp.done x h1 h2 (by omega),
            fun x => by simp at x; omega⟩
      set a := before (quorum N) w B (g + n)
      set b := (B.entries (g + n + 1)).foldl (Board.apply (quorum N)) a with hb
      have hs : Same a b := fold_same _ _ a
      have hspb : Span w g r k b :=
        ⟨hs.round ▸ hspa.low, by rw [hs.round, hs.closed]; exact hspa.done,
          by rw [hs.round, hs.closed, hs.start]; exact hspa.time⟩
      have hrun : run (quorum N) w B (g + (n + 1)) = b.advance (quorum N) w (g + n + 1) := rfl
      have hrun' : run (quorum N) w B (g + n + 1) = b.advance (quorum N) w (g + n + 1) := rfl
      rw [hrun]
      rw [hrun'] at hinv
      rcases advance_cases (quorum N) w b (g + n + 1) with he | ⟨s, he⟩ | he <;> rw [he] at hinv ⊢
      · exact hspb
      · exact ⟨hspb.low, hspb.done, hspb.time⟩
      · have hlow := hspb.low
        refine ⟨by show r ≤ b.round + 1; omega, fun x h1 h2 h3 => ?_, fun hx => ?_⟩
        · by_cases hxb : x = b.round
          · exact ⟨_, List.mem_cons_self, hxb.symm⟩
          · obtain ⟨d, hd, hdx⟩ := hspb.done x h1 h2 (by have : x < b.round + 1 := h3; omega)
            exact ⟨d, List.mem_cons_of_mem _ hd, hdx⟩
        · have hx' : b.round + 1 < r + k := hx
          have hlen := (hinv.closed _ List.mem_cons_self (hlive b.round hlow (by omega))).2.2.2
          have ht := hspb.time (by omega)
          show g + n + 1 + 2 * r * w ≤ g + 2 * (b.round + 1 + List.countP _
            ((⟨b.round, b.start, g + n + 1, b.now⟩ : Closed N) :: b.closed)) * w
          rw [List.countP_cons]
          have hr : b.round < r + k := by omega
          by_cases hB : b.now.Bound
          · simp only [hB, hlow, hr, if_true, and_self, decide_true] at hlen ⊢
            nlinarith
          · simp only [hB, if_false, and_false, decide_false, Bool.false_eq_true] at hlen ⊢
            nlinarith
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hgE
  have hsp := span n le_rfl
  have hinv := inv_run _ B hw hf h1 ht (g + n) le_rfl
  set b := run (quorum N) w B (g + n)
  intro x hx1 hx2
  refine hsp.done x hx1 hx2 ?_
  by_contra hk
  have hr : b.round < r + k := by omega
  have hlow := hsp.low
  obtain ⟨hg, -, hlt⟩ := hinv.now (hlive _ hlow hr)
  have h2 := hg.time
  have h3 := hsp.time hr
  unfold Board.boundIn at hc
  set t := b.closed.countP fun c => decide (r ≤ c.round ∧ c.round < r + k ∧ c.data.Bound)
  by_cases hb : b.now.Bound
  · have : b.stage.rank * w ≤ 3 * w := Nat.mul_le_mul_right _ (by cases b.stage <;> decide)
    simp only [hb, hlow, hr, and_self, if_true] at hc
    have : (b.round + t + 2) * w ≤ (r + k + c) * w := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · have : b.stage.rank ≤ 1 := by
      by_contra hx
      exact hb (hg.late (by omega)).1
    have : b.stage.rank * w ≤ 1 * w := Nat.mul_le_mul_right _ this
    have : (b.round + t + 1) * w ≤ (r + k + c) * w := Nat.mul_le_mul_right _ (by omega)
    nlinarith

end Consensus.Receipts
