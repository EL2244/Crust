import Consensus.Receipts.Main

/-! # Facts on runs of the model: rounds rise, and what a closed round holds -/

namespace Refine.ChainBoard.Proof.Model
open Finset Consensus.Receipts
variable {N q w : ℕ} {B : Blocks N}

/-- The board after the entries of height h + 1. -/
def filled (q w : ℕ) (B : Blocks N) (h : ℕ) : Board N := (B.entries (h + 1)).foldl (Board.apply q) (before q w B h)

theorem run_succ (h : ℕ) : run q w B (h + 1) = (filled q w B h).advance q w (h + 1) := rfl

theorem filled_same (h : ℕ) : Same (before q w B h) (filled q w B h) := fold_same q _ _

theorem before_zero {h : ℕ} (h0 : B.roots (h + 1) = 0) : before q w B h = run q w B h := by
  simp [before, Board.overtake, h0]

theorem before_root {h : ℕ} (h0 : B.roots (h + 1) ≠ 0) : before q w B h =
    ⟨(run q w B h).round + B.roots (h + 1), h + 1, .posts, h + 1, { participants := (run q w B h).now.participants },
      (run q w B h).closed⟩ := by
  simp [before, Board.overtake, h0]

theorem no_root {h : ℕ} (hs : (before q w B h).stage ≠ .posts) : B.roots (h + 1) = 0 := by
  by_contra h0
  exact hs (by rw [before_root h0])

/-- The end of a block. -/
theorem ends (b : Board N) (k : ℕ) : b.advance q w k = b ∨
    (∃ s, b.advance q w k = b.enter s k ∧ s.rank = b.stage.rank + 1) ∨
    (b.advance q w k = b.close q k ∧ b.stage ≠ .posts) := by
  unfold Board.advance
  cases hs : b.stage <;> simp only [] <;> (repeat' split) <;>
    first
      | exact .inl rfl
      | exact .inr (.inr ⟨rfl, by decide⟩)
      | exact .inr (.inl ⟨_, rfl, by decide⟩)

/-- Posts and receipts for heads stay. -/
def Grows (a b : Board N) : Prop :=
  (∀ i p, a.now.posts i = some p → b.now.posts i = some p) ∧ ∀ i, i ∈ a.now.readers → i ∈ b.now.readers

theorem filled_grows (h : ℕ) : Grows (before q w B h) (filled q w B h) := by
  refine (fold_ind (q := q) (P := Grows (before q w B h)) _ _ (Same.refl _) ⟨fun _ _ x => x, fun _ x => x⟩ ?_).2
  intro b _ hb e _ ha
  cases e with
  | post r s p =>
    refine ⟨fun i p' hi => ?_, hb.2⟩
    have := hb.1 i p' hi
    have hne : i ≠ s := fun x => by rw [x, ha.2.2.2] at this; cases this
    show Function.update b.now.posts s (some p) i = some p'
    rwa [Function.update_of_ne hne]
  | heads r j H P => exact ⟨hb.1, fun i hi => mem_put (hb.2 i hi)⟩
  | shows r s n => exact hb
  | bundles r j S => exact hb

theorem round_step (h : ℕ) : (run q w B h).round ≤ (run q w B (h + 1)).round ∧
    ((run q w B h).round = (run q w B (h + 1)).round →
      Grows (run q w B h) (run q w B (h + 1)) ∧ (run q w B (h + 1)).start = (run q w B h).start) ∧
    ∀ d ∈ (run q w B h).closed, d ∈ (run q w B (h + 1)).closed := by
  have hs := filled_same (q := q) (w := w) (B := B) h
  have hg := filled_grows (q := q) (w := w) (B := B) h
  have h1 := hs.round
  have h2 := hs.start
  have h3 := hs.closed
  rw [run_succ]
  by_cases h0 : B.roots (h + 1) = 0
  · rw [before_zero h0] at h1 h2 h3 hg
    rcases ends (q := q) (w := w) (filled q w B h) (h + 1) with he | ⟨s, he, -⟩ | ⟨he, -⟩ <;> rw [he]
    · exact ⟨h1.ge, fun _ => ⟨hg, h2⟩, fun d hd => h3 ▸ hd⟩
    · exact ⟨h1.ge, fun _ => ⟨hg, h2⟩, fun d hd => (h3 ▸ hd : d ∈ (filled q w B h).closed)⟩
    · refine ⟨?_, fun x => ?_, fun d hd => List.mem_cons_of_mem _ (h3 ▸ hd)⟩
      · show _ ≤ (filled q w B h).round + 1
        omega
      · have : (run q w B h).round = (filled q w B h).round + 1 := x
        omega
  · rw [before_root h0] at h1 h3
    simp only at h1 h3
    have hp := Nat.pos_of_ne_zero h0
    rcases ends (q := q) (w := w) (filled q w B h) (h + 1) with he | ⟨s, he, -⟩ | ⟨he, -⟩ <;> rw [he]
    · exact ⟨by omega, fun x => by omega, fun d hd => h3 ▸ hd⟩
    · refine ⟨?_, fun x => ?_, fun d hd => (h3 ▸ hd : d ∈ (filled q w B h).closed)⟩
      · show _ ≤ (filled q w B h).round
        omega
      · have : (run q w B h).round = (filled q w B h).round := x
        omega
    · refine ⟨?_, fun x => ?_, fun d hd => List.mem_cons_of_mem _ (h3 ▸ hd)⟩
      · show _ ≤ (filled q w B h).round + 1
        omega
      · have : (run q w B h).round = (filled q w B h).round + 1 := x
        omega

theorem round_mono {g k : ℕ} (h : g ≤ k) : (run q w B g).round ≤ (run q w B k).round := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (round_step k).1

theorem closed_mono {g k : ℕ} (h : g ≤ k) {d : Closed N} (hd : d ∈ (run q w B g).closed) :
    d ∈ (run q w B k).closed := by
  induction k, h using Nat.le_induction with
  | base => exact hd
  | succ k _ ih => exact (round_step k).2.2 d ih

theorem same_round {g k : ℕ} (h : g ≤ k) (hr : (run q w B g).round = (run q w B k).round) :
    Grows (run q w B g) (run q w B k) ∧ (run q w B k).start = (run q w B g).start := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨⟨fun _ _ x => x, fun _ x => x⟩, rfl⟩
  | succ k hk ih =>
    have h1 := round_mono (q := q) (w := w) (B := B) hk
    have h2 := round_step (q := q) (w := w) (B := B) k
    have h3 := ih (by omega)
    have h4 := h2.2.1 (by omega)
    exact ⟨⟨fun i p x => h4.1.1 i p (h3.1.1 i p x), fun i x => h4.1.2 i (h3.1.2 i x)⟩, h4.2.trans h3.2⟩

/-- The block of height h + 1 closed the round d. -/
structure ClosedAt (q w : ℕ) (B : Blocks N) (h : ℕ) (d : Closed N) : Prop where
  height : d.height = h + 1
  roots : B.roots (h + 1) = 0
  round : d.round = (run q w B h).round
  next : (run q w B (h + 1)).round = d.round + 1
  start : d.start = (run q w B h).start
  data : d.data = (filled q w B h).now
  stage : (run q w B h).stage ≠ .posts
  mem : d ∈ (run q w B (h + 1)).closed

theorem closed_at (k : ℕ) : (∀ d ∈ (run q w B k).closed, ∃ h < k, ClosedAt q w B h d) ∧
    ((run q w B k).closed.map (·.round)).Pairwise (· > ·) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    have hs := filled_same (q := q) (w := w) (B := B) k
    have hc : (filled q w B k).closed = (run q w B k).closed := by
      rw [hs.closed]
      by_cases h0 : B.roots (k + 1) = 0
      · rw [before_zero h0]
      · rw [before_root h0]
    have old : ∀ d ∈ (run q w B k).closed, ∃ h < k + 1, ClosedAt q w B h d := fun d hd =>
      (ih.1 d hd).imp fun h x => ⟨by omega, x.2⟩
    rcases ends (q := q) (w := w) (filled q w B k) (k + 1) with he | ⟨s, he, -⟩ | ⟨he, hst⟩
    · rw [run_succ, he, hc]
      exact ⟨old, ih.2⟩
    · rw [run_succ, he]
      show (∀ d ∈ (filled q w B k).closed, _) ∧ ((filled q w B k).closed.map _).Pairwise _
      rw [hc]
      exact ⟨old, ih.2⟩
    · have h0 : B.roots (k + 1) = 0 := no_root (hs.stage ▸ hst)
      have hb := before_zero (q := q) (w := w) h0
      rw [hb] at hs
      have hcl : (run q w B (k + 1)).closed =
          ⟨(filled q w B k).round, (filled q w B k).start, k + 1, (filled q w B k).now⟩ :: (run q w B k).closed := by
        rw [run_succ, he, ← hc]
        rfl
      rw [hcl]
      refine ⟨fun d hd => ?_, ?_⟩
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact ⟨k, by omega, rfl, h0, hs.round, by rw [run_succ, he]; rfl, hs.start, rfl, hs.stage ▸ hst,
            hcl ▸ List.mem_cons_self⟩
        · exact old d hd
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun x hx => ?_, ih.2⟩
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
        obtain ⟨h, hh, hat⟩ := ih.1 d hd
        have h1 := round_mono (q := q) (w := w) (B := B) (show h + 1 ≤ k by omega)
        have h2 := hat.next
        have h3 := hs.round
        show d.round < (filled q w B k).round
        omega

theorem ClosedAt.posts {h : ℕ} {d : Closed N} (c : ClosedAt q w B h d) : d.data.posts = (run q w B h).now.posts := by
  have hs := filled_same (q := q) (w := w) (B := B) h
  rw [before_zero c.roots] at hs
  rw [c.data, hs.posts c.stage]

/-- A board of the round that d closed comes before the close. -/
theorem ClosedAt.before {h g : ℕ} {d : Closed N} (c : ClosedAt q w B h d) (hg : (run q w B g).round = d.round) :
    g ≤ h := by
  by_contra hx
  have := round_mono (q := q) (w := w) (B := B) (show h + 1 ≤ g by omega)
  have := c.next
  omega

theorem ClosedAt.start_le {h g : ℕ} {d : Closed N} (c : ClosedAt q w B h d) (hg : (run q w B g).round = d.round) :
    d.start ≤ g := by
  rw [c.start, (same_round (c.before hg) (hg.trans c.round)).2]
  exact Consensus.Receipts.start_le q w B g

theorem ClosedAt.grows {h g : ℕ} {d : Closed N} (c : ClosedAt q w B h d) (hg : (run q w B g).round = d.round)
    (i : Fin N) (p : Post) (hp : (run q w B g).now.posts i = some p) : d.data.posts i = some p := by
  rw [c.posts]
  exact (same_round (c.before hg) (hg.trans c.round)).1.1 i p hp

/-- A round past its posts was in the stage of heads at some height, with these posts. -/
theorem was_heads (k : ℕ) (hs : (run q w B k).stage ≠ .posts) : ∃ g ≤ k, (run q w B g).round = (run q w B k).round ∧
    (run q w B g).stage = .heads ∧ (run q w B g).now.posts = (run q w B k).now.posts := by
  induction k with
  | zero => exact absurd rfl hs
  | succ k ih =>
    have hm := filled_same (q := q) (w := w) (B := B) k
    have old : (filled q w B k).stage ≠ .posts → ∃ g ≤ k + 1, (run q w B g).round = (filled q w B k).round ∧
        (run q w B g).stage = .heads ∧ (run q w B g).now.posts = (filled q w B k).now.posts := fun x => by
      have h0 : B.roots (k + 1) = 0 := no_root (hm.stage ▸ x)
      rw [before_zero h0] at hm
      obtain ⟨g, h1, h2, h3, h4⟩ := ih (hm.stage ▸ x)
      exact ⟨g, by omega, h2.trans hm.round.symm, h3, h4.trans (hm.posts (hm.stage ▸ x)).symm⟩
    rcases ends (q := q) (w := w) (filled q w B k) (k + 1) with he | ⟨s, he, hr⟩ | ⟨he, -⟩
    · rw [run_succ, he] at hs ⊢
      exact old hs
    · by_cases hp : (filled q w B k).stage = .posts
      · refine ⟨k + 1, le_rfl, rfl, ?_, rfl⟩
        rw [run_succ, he]
        rw [hp] at hr
        cases s <;> first | rfl | exact absurd hr (by decide)
      · rw [run_succ, he]
        exact old hp
    · rw [run_succ, he] at hs
      exact absurd rfl hs

/-- Only senders that stand have shown a bundle. -/
def Tidy (q : ℕ) (b : Board N) : Prop :=
  (b.stage.rank ≤ 1 → ∀ i, b.now.shows i = none) ∧ b.now.shown ⊆ b.now.standing q

theorem tidy (k : ℕ) : Tidy q (run q w B k) := by
  have fresh : ∀ r a b (P : Finset (Fin N)) l, Tidy q ⟨r, a, .posts, b, { participants := P }, l⟩ :=
    fun _ _ _ _ _ => ⟨fun _ _ => rfl, by simp [Round.shown]⟩
  induction k with
  | zero => exact fresh ..
  | succ k ih =>
    have ha : Tidy q (before q w B k) := by
      by_cases h0 : B.roots (k + 1) = 0
      · rwa [before_zero h0]
      · rw [before_root h0]
        exact fresh ..
    have hb : Tidy q (filled q w B k) := by
      refine (fold_ind (q := q) (P := Tidy q) _ _ (Same.refl _) ha ?_).2
      intro b _ hb e _ had
      have empty : b.stage.rank ≤ 1 → ∀ S, b.now.shown ⊆ S := fun x S i hi => by
        simp [Round.shown, hb.1 x i] at hi
      cases e with
      | post r s p => exact ⟨hb.1, empty (by rw [had.2.1]; decide) _⟩
      | heads r j H P => exact ⟨hb.1, empty (by rw [had.2.1]; decide) _⟩
      | shows r s n =>
        refine ⟨fun x => ?_, fun i hi => ?_⟩
        · have : b.stage.rank ≤ 1 := x
          rw [had.2.1] at this
          exact absurd this (by decide)
        · by_cases his : i = s
          · subst his
            exact (mem_filter.1 had.2.2.1).1
          · refine hb.2 ?_
            have : (Function.update b.now.shows s (some n) i).isSome := (mem_filter.1 hi).2
            rw [Function.update_of_ne his] at this
            exact mem_filter.2 ⟨mem_univ _, this⟩
      | bundles r j S => exact hb
    rw [run_succ]
    rcases ends (q := q) (w := w) (filled q w B k) (k + 1) with he | ⟨s, he, hr⟩ | ⟨he, -⟩ <;> rw [he]
    · exact hb
    · exact ⟨fun x => hb.1 (by have : s.rank ≤ 1 := x; omega), hb.2⟩
    · exact fresh ..

/-- Each receipt for heads on the board came in a block. -/
def Came (B : Blocks N) (k : ℕ) (b : Board N) : Prop :=
  ∀ j ∈ b.now.readers, ∃ g < k, ∃ H P, Entry.heads b.round j H P ∈ B.entries (g + 1)

theorem came (k : ℕ) : Came B k (run q w B k) ∧ Came B (k + 1) (filled q w B k) := by
  have fresh : ∀ k r a b (P : Finset (Fin N)) l, Came B k ⟨r, a, .posts, b, { participants := P }, l⟩ :=
    fun _ _ _ _ _ _ j hj => by simp [Round.readers] at hj
  have fill : ∀ k, Came B k (run q w B k) → Came B (k + 1) (filled q w B k) := fun k ih => by
    have ha : Came B (k + 1) (before q w B k) := by
      by_cases h0 : B.roots (k + 1) = 0
      · rw [before_zero h0]
        exact fun j hj => (ih j hj).imp fun g x => ⟨by omega, x.2⟩
      · rw [before_root h0]
        exact fresh _ _ _ _ _ _
    refine (fold_ind (q := q) (P := Came B (k + 1)) _ _ (Same.refl _) ha ?_).2
    intro b _ hb e he had
    cases e with
    | post r s p => exact hb
    | heads r j H P =>
      intro i hi
      by_cases hij : i = j
      · subst hij
        exact ⟨k, by omega, H, P, had.1 ▸ he⟩
      · refine hb i ?_
        have : (Function.update b.now.first j (some (H, P)) i).isSome := (mem_filter.1 hi).2
        rw [Function.update_of_ne hij] at this
        exact mem_filter.2 ⟨mem_univ _, this⟩
    | shows r s n => exact hb
    | bundles r j S => exact hb
  induction k with
  | zero => exact ⟨fresh _ _ _ _ _ _, fill 0 (fresh _ _ _ _ _ _)⟩
  | succ k ih =>
    have : Came B (k + 1) (run q w B (k + 1)) := by
      rw [run_succ]
      rcases ends (q := q) (w := w) (filled q w B k) (k + 1) with he | ⟨s, he, -⟩ | ⟨he, -⟩ <;> rw [he]
      · exact ih.2
      · exact ih.2
      · exact fresh _ _ _ _ _ _
    exact ⟨this, fill _ this⟩

theorem ClosedAt.came {h : ℕ} {d : Closed N} (c : ClosedAt q w B h d) {j : Fin N} (hj : j ∈ d.data.readers) :
    ∃ g ≤ h, ∃ H P, Entry.heads d.round j H P ∈ B.entries (g + 1) := by
  have hs := filled_same (q := q) (w := w) (B := B) h
  rw [before_zero c.roots] at hs
  obtain ⟨g, hg, H, P, he⟩ := (Model.came (q := q) (w := w) (B := B) h).2 j (c.data ▸ hj)
  exact ⟨g, by omega, H, P, by rwa [c.round, ← hs.round]⟩

/-- A receipt for heads that keeps to the rules is on the board after its block. -/
theorem read_in {g : ℕ} {j : Fin N} {H P : Finset (Fin N)} (h0 : B.roots (g + 1) = 0)
    (hst : (run q w B g).stage = .heads) (hp : j ∈ (run q w B g).now.participants)
    (hH : H ⊆ (run q w B g).now.senders) (hP : P ⊆ H ∩ (run q w B g).now.boundSenders)
    (he : Entry.heads (run q w B g).round j H P ∈ B.entries (g + 1)) : j ∈ (filled q w B g).now.readers := by
  unfold filled
  rw [before_zero h0]
  generalize run q w B g = a at *
  have key : ∀ (l : List (Entry N)) (b : Board N), Same a b → Entry.heads a.round j H P ∈ l →
      Done (l.foldl (Board.apply q) b) j := by
    intro l
    induction l with
    | nil => intro _ _ x; cases x
    | cons e l ih =>
      intro b hs hm
      rcases List.mem_cons.1 hm with rfl | hm
      · refine Done.fold l ?_
        have hb : b.stage = .heads := hs.stage.trans hst
        have hne : a.stage ≠ .posts := by simp [hst]
        unfold Board.apply
        split
        · simp only [Done, hb]
          exact put_mem _ _ _
        · rename_i hn
          simp only [Done, hb]
          exact of_filled fun x =>
            hn ⟨hs.round.symm, hb, hs.part ▸ hp, x, hs.senders hne ▸ hH, hs.boundSenders hne ▸ hP⟩
      · exact ih _ (hs.apply e) hm
  have := key _ a (Same.refl a) he
  have hs := (fold_same q (B.entries (g + 1)) a).stage
  simpa only [Done, hs.trans hst] using this

/-- It is then a reader of the round when the round closes. -/
theorem ClosedAt.reads {h g : ℕ} {d : Closed N} (c : ClosedAt q w B h d) (hg : (run q w B g).round = d.round)
    (h0 : B.roots (g + 1) = 0) {j : Fin N} (hj : j ∈ (filled q w B g).now.readers) : j ∈ d.data.readers := by
  rcases (c.before hg).eq_or_lt with rfl | hlt
  · exact c.data ▸ hj
  have h1 := round_mono (q := q) (w := w) (B := B) (show g + 1 ≤ h by omega)
  have h2 := (round_step (q := q) (w := w) (B := B) g).1
  have h3 := c.round
  have hs := filled_same (q := q) (w := w) (B := B) g
  rw [before_zero h0] at hs
  have h4 : j ∈ (run q w B (g + 1)).now.readers := by
    rcases ends (q := q) (w := w) (filled q w B g) (g + 1) with he | ⟨s, he, -⟩ | ⟨he, -⟩
    · rw [run_succ, he]
      exact hj
    · rw [run_succ, he]
      exact hj
    · have : (run q w B (g + 1)).round = (filled q w B g).round + 1 := by rw [run_succ, he]; rfl
      have := hs.round
      omega
  have h5 := (same_round (q := q) (w := w) (B := B) (show g + 1 ≤ h by omega) (by omega)).1.2 j h4
  have h6 := (filled_grows (q := q) (w := w) (B := B) h).2 j (by rwa [before_zero c.roots])
  exact c.data ▸ h6

/-- A root in a block ends the round that ran before it. -/
theorem root_ends {g : ℕ} (h0 : B.roots (g + 1) ≠ 0) : (run q w B g).round < (run q w B (g + 1)).round := by
  have hs := (filled_same (q := q) (w := w) (B := B) g).round
  rw [before_root h0] at hs
  simp only at hs
  have hp := Nat.pos_of_ne_zero h0
  rw [run_succ]
  rcases ends (q := q) (w := w) (filled q w B g) (g + 1) with he | ⟨s, he, -⟩ | ⟨he, -⟩ <;> rw [he]
  · omega
  · show _ < (filled q w B g).round
    omega
  · show _ < (filled q w B g).round + 1
    omega

theorem ClosedAt.no_root {h g : ℕ} {d : Closed N} (c : ClosedAt q w B h d) (hg : (run q w B g).round = d.round) :
    B.roots (g + 1) = 0 := by
  rcases (c.before hg).eq_or_lt with rfl | hlt
  · exact c.roots
  by_contra h0
  have h1 := root_ends (q := q) (w := w) h0
  have h2 := round_mono (q := q) (w := w) (B := B) (show g + 1 ≤ h by omega)
  have h3 := c.round
  omega

end Refine.ChainBoard.Proof.Model
