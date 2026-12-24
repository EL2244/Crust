import Consensus.Receipts.Proof.Basic
/-! # Each post that stands or counts has more than f honest holders -/
namespace Consensus.Receipts
open Finset
variable {N : ℕ} {honest : Finset (Fin N)} {D : Data N}

structure Held (honest : Finset (Fin N)) (D : Data N) (b : Board N) : Prop where
  noFirst : b.stage = .posts → ∀ j, b.now.first j = none
  noSecond : b.stage ≠ .bundles → ∀ j, b.now.second j = none
  heads : ∀ j ∈ honest, ∀ x ∈ b.now.first j, (∀ s ∈ x.1, ∀ p ∈ b.now.posts s, D.head j p.name) ∧
    ∀ s ∈ x.2, ∀ p ∈ b.now.posts s, D.part j p.name j
  bundles : ∀ j ∈ honest, ∀ x ∈ b.now.second j, ∀ s ∈ x, ∀ p ∈ b.now.posts s,
    D.head j p.name ∧ ∀ i ∈ b.now.owed s, D.part j p.name i
  closed : ∀ c ∈ b.closed, (∀ s ∈ c.data.standing (quorum N), Stands c.data honest D s) ∧
    ∀ s ∈ c.data.counted (quorum N), Available c.data honest D s

theorem Held.named {b : Board N} (h : Held honest D b) {s : Fin N} {p : Post} (hp : p ∈ b.now.posts s) :
    honest ∩ b.now.named s ⊆ (honest ∩ b.now.named s).filter fun j => D.head j p.name := by
  intro j hj
  refine mem_filter.2 ⟨hj, ?_⟩
  simp only [Round.named, mem_inter, mem_filter, mem_univ, true_and] at hj
  obtain ⟨hj, x, hx, hsx⟩ := hj
  exact (h.heads j hj x hx).1 s hsx p hp

theorem Held.stands {b : Board N} (h : Held honest D b) (hN : 0 < N) (hf : #honestᶜ ≤ faults N) :
    ∀ s ∈ b.now.standing (quorum N), Stands b.now honest D s := by
  intro s hs
  simp only [Round.standing, Round.senders, mem_filter, mem_univ, true_and] at hs
  obtain ⟨hp, hn, ho⟩ := hs
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hp
  exact ⟨⟨p, hp, lt_of_lt_of_le (quorum_honest hN hf hn) (card_le_card (h.named hp))⟩, compl_small hn, ho⟩

theorem Held.available {b : Board N} (h : Held honest D b) (hN : 0 < N) (hf : #honestᶜ ≤ faults N) :
    ∀ s ∈ b.now.counted (quorum N), Available b.now honest D s := by
  intro s hs
  simp only [Round.counted, Round.standing, Round.senders, mem_filter, mem_univ, true_and] at hs
  obtain ⟨⟨hp, -, -⟩, hb⟩ := hs
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hp
  refine ⟨p, hp, fun hne => ?_, fun hB hk j hj => ?_⟩
  · refine lt_of_lt_of_le (quorum_honest hN hf (hb.resolve_left hne)) (card_le_card fun j hj => ?_)
    refine mem_filter.2 ⟨hj, ?_⟩
    simp only [Round.namedBundle, mem_inter, mem_filter, mem_univ, true_and] at hj
    obtain ⟨hj, x, hx, hsx⟩ := hj
    exact h.bundles j hj x hx s hsx p hp
  · obtain ⟨hj, hr⟩ := mem_inter.1 hj
    simp only [Round.readers, mem_filter, mem_univ, true_and] at hr
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hr
    by_cases hsx : s ∈ x.2
    · exact .inl ((h.heads j hj x hx).2 s hsx p hp)
    · have hs : s ∈ b.now.boundSenders := mem_filter.2 ⟨mem_univ _, p, hp, hk⟩
      refine .inr ?_
      unfold Round.owed
      rw [if_pos ⟨hB, hs⟩]
      exact mem_filter.2 ⟨mem_univ _, x, hx, hsx⟩

theorem Held.close {b : Board N} (h : Held honest D b) (hN : 0 < N) (hf : #honestᶜ ≤ faults N) (k : ℕ) :
    Held honest D (b.close (quorum N) k) where
  noFirst _ _ := rfl
  noSecond _ _ := rfl
  heads j _ x hx := by simp [Board.close] at hx
  bundles j _ x hx := by simp [Board.close] at hx
  closed c hc := by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨h.stands hN hf, h.available hN hf⟩
    · exact h.closed c hc

theorem Held.overtake {b : Board N} (h : Held honest D b) (n k : ℕ) : Held honest D (b.overtake n k) := by
  unfold Board.overtake
  split
  · exact h
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun j _ x hx => by simp at hx, fun j _ x hx => by simp at hx, h.closed⟩

theorem Held.enter {b : Board N} (h : Held honest D b) {s : Stage} (h1 : s ≠ .posts)
    (h2 : b.stage ≠ .bundles) (k : ℕ) : Held honest D (b.enter s k) :=
  ⟨fun x => absurd x h1, fun _ => h.noSecond h2, h.heads, h.bundles, h.closed⟩

theorem Held.advance {b : Board N} (h : Held honest D b) (hN : 0 < N) (hf : #honestᶜ ≤ faults N)
    (w k : ℕ) : Held honest D (b.advance (quorum N) w k) := by
  unfold Board.advance
  cases hs : b.stage <;> simp only [] <;> (repeat' split) <;>
    first
      | exact h
      | exact h.close hN hf k
      | exact h.enter (by decide) (by rw [hs]; decide) k

theorem Same.owed {a b : Board N} (h : Same a b) (hs : a.stage = .bundles) (s : Fin N) :
    b.now.owed s = a.now.owed s := by
  have h1 := h.posts (by simp [hs])
  have h2 := h.first (by simp [hs])
  simp only [Round.owed, Round.Bound, Round.boundSenders, h1, h2]
  rfl

theorem held_run (w E : ℕ) (B : Blocks N) (hN : 0 < N) (hf : #honestᶜ ≤ faults N)
    (ht : Truthful (quorum N) w B E honest D) : ∀ h ≤ E, Held honest D (run (quorum N) w B h) := by
  intro h
  induction h with
  | zero =>
    intro _
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun j _ x hx => by simp [run] at hx, fun j _ x hx => by simp [run] at hx,
      fun c hc => by simp [run] at hc⟩
  | succ h ih =>
    intro hE
    refine Held.advance ?_ hN hf w (h + 1)
    refine (fold_ind (a := before (quorum N) w B h) (P := Held honest D) _ _ (Same.refl _)
      ((ih (by omega)).overtake _ _) ?_).2
    intro b hs hb e he ha
    have hte := ht h (by omega) e he
    cases e with
    | post r s p =>
      have h1 := hb.noFirst ha.2.1
      have h2 := hb.noSecond (by rw [ha.2.1]; decide)
      refine ⟨hb.noFirst, hb.noSecond, fun j _ x hx => ?_, fun j _ x hx => ?_, hb.closed⟩
      · have : b.now.first j = some x := hx
        rw [h1 j] at this
        cases this
      · have : b.now.second j = some x := hx
        rw [h2 j] at this
        cases this
    | heads r j H P =>
      have hst : (before (quorum N) w B h).stage = .heads := hs.stage ▸ ha.2.1
      have h2 := hb.noSecond (by rw [ha.2.1]; decide)
      refine ⟨fun x => ?_, hb.noSecond, fun i hi x hx => ?_, fun i _ x hx => ?_, hb.closed⟩
      · have : b.stage = .posts := x
        rw [ha.2.1] at this
        cases this
      · have hx' : Function.update b.now.first j (some (H, P)) i = some x := hx
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self] at hx'
          cases hx'
          have := hte hi (hs.round ▸ ha.1) hst
          rw [← hs.posts (by rw [hst]; decide)] at this
          exact this
        · rw [Function.update_of_ne hij] at hx'
          exact hb.heads i hi x hx'
      · have : b.now.second i = some x := hx
        rw [h2 i] at this
        cases this
    | shows r s n => exact ⟨hb.noFirst, hb.noSecond, hb.heads, hb.bundles, hb.closed⟩
    | bundles r j S =>
      have hst : (before (quorum N) w B h).stage = .bundles := hs.stage ▸ ha.2.1
      refine ⟨hb.noFirst, fun x => absurd ha.2.1 x, hb.heads, fun i hi x hx => ?_, hb.closed⟩
      have hx' : Function.update b.now.second j (some S) i = some x := hx
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self] at hx'
        cases hx'
        intro s hsS p hp
        have hp' : p ∈ b.now.posts s := hp
        rw [hs.posts (by rw [hst]; decide)] at hp'
        have := hte hi (hs.round ▸ ha.1) hst s hsS p hp'
        rw [← hs.owed hst] at this
        exact this
      · rw [Function.update_of_ne hij] at hx'
        exact hb.bundles i hi x hx'

theorem holders_holds : Holders := fun _ w E B _ _ hN hf ht =>
  have h := held_run w E B hN hf ht E le_rfl
  ⟨h.stands hN hf, h.closed⟩

end Consensus.Receipts
