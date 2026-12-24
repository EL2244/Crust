import LowerBounds.Signer.Proof.Restart
/-! # A marked vote before the signature

A toy signer votes, and signs on three votes. It has no chain and no clock, and a restart forgets the signature. If the
restart forgets the vote too, two statements get three signers of four. If the vote is marked on disk, they do not. -/
namespace LowerBounds.Signer.Restart.Witness.Marked
open Finset

/-- Party 0 draws a statement, each party votes for the first one it gets from party 0, and signs once on three votes.
The files keep the vote if `keep` is set. -/
abbrev two (keep : Bool) : Design (Fin 4) where
  State := Option Bool × Bool
  Files := Option Bool
  Msg := Bool
  Shown := Unit
  Coin := Bool
  step p s inbox _ coin :=
    let mark := s.1 <|> (if p = 0 then some coin else (inbox 0).head?)
    let out := if s.2 then ([false, true].filter fun v => 3 ≤ #(univ.filter fun q => v ∈ inbox q)).take 1 else []
    ((mark, s.2 && out.isEmpty), fun _ => mark.toList, out)
  files s := if keep then s.1 else none
  boot _ φ := (φ, true)

/-- Party 0 draws, the parties of `T` vote, and then they count. -/
def sched (keep : Bool) (T : List (Fin 4)) : List (Event (two keep)) :=
  .step 0 (fun _ => 0) () :: (T.map fun p => .step p (fun q => if q = 0 ∧ p ≠ 0 then 1 else 0) ()) ++
    T.map fun p => .step p (fun q => if q ∈ T then 1 else 0) ()

/-- If the files keep nothing, each of two statements gets three signers of four, with no input left free. -/
theorem forgets_twice :
    let both := twice {0} 1 (sched false [0, 1, 2]) (sched false [0, 1, 3]) (fun _ => false) (fun _ => true)
      (launch fun _ => none)
    3 ≤ #(signers both false) ∧ 3 ≤ #(signers both true) := by
  have h := Proof.twice (Fin 4) 1 {0} {2} {3} ∅ 1 (two false) (fun _ _ => True) (launch fun _ => none)
    (sched false [0, 1, 2]) (sched false [0, 1, 3]) (fun _ => false) (fun _ => true) false true (by simp) (by simp)
    (by simp) (by simp) (by decide) rfl (by simp [Apart, sched]) (by simp [Apart, sched]) (by decide +kernel)
    (by decide +kernel) (List.pairwise_of_forall fun _ _ => trivial) (List.pairwise_of_forall fun _ _ => trivial)
    (fun _ _ _ _ => trivial) rfl
  exact ⟨h.2.2.1, h.2.2.2.1⟩

/-- An honest vote under way is marked, and a signed statement has two honest marks. -/
def Inv (c : Cfg (two true)) : Prop :=
  (∀ q, q ≠ 0 → ∀ d, ∀ m ∈ (c.slot q).sent d, (c.slot q).state.1 = some m) ∧
  ∀ p, p ≠ 0 → ∀ v, (p, v) ∈ c.posts → 2 ≤ #(univ.filter fun q : Fin 4 => q ≠ 0 ∧ (c.slot q).state.1 = some v)

theorem mark_mono (c : Cfg (two true)) (coin : Bool) (e : Event (two true)) (q : Fin 4) (v : Bool)
    (h : (c.slot q).state.1 = some v) : ((act c coin e).slot q).state.1 = some v := by
  cases e with
  | restart p => by_cases e : q = p <;> simp [act, restart, e, h] ; simpa [e] using h
  | step p pick s => by_cases e : q = p
                     · subst e; simp [act, h]
                     · simp [act, e, h]

theorem inv_act (c : Cfg (two true)) (coin : Bool) (e : Event (two true)) (h : Inv c) : Inv (act c coin e) := by
  have mono : ∀ v, (univ.filter fun q : Fin 4 => q ≠ 0 ∧ (c.slot q).state.1 = some v) ⊆
      univ.filter fun q : Fin 4 => q ≠ 0 ∧ ((act c coin e).slot q).state.1 = some v := fun v q hq => by
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    exact ⟨hq.1, mark_mono c coin e q v hq.2⟩
  refine ⟨fun q hq d m hm => ?_, fun p hp v hv => ?_⟩
  · cases e with
    | restart p =>
      by_cases e : q = p
      · simp [act, restart, e] at hm
      · simp only [act, restart, mem_singleton, e, if_false] at hm ⊢
        exact h.1 q hq d m hm
    | step p pick s =>
      have old : m ∈ Function.update (c.slot q).sent p (((c.slot q).sent p).drop (pick q)) d → (c.slot q).state.1 = some m := by
        intro h'
        by_cases hd : d = p
        · subst hd
          rw [Function.update_self] at h'
          exact h.1 q hq d m (List.mem_of_mem_drop h')
        · rw [Function.update_of_ne hd] at h'
          exact h.1 q hq d m h'
      by_cases e : q = p
      · subst e
        simp only [act, if_true, List.mem_append] at hm
        rcases hm with hm | hm
        · exact mark_mono c coin _ q m (old hm)
        · simp only [act, if_true]
          simpa using hm
      · simp only [act, e, if_false] at hm
        exact mark_mono c coin _ q m (old hm)
  · refine le_trans ?_ (card_le_card (mono v))
    cases e with
    | restart r => exact h.2 p hp v hv
    | step r pick s =>
      simp only [act, List.mem_append, List.mem_map] at hv
      rcases hv with hv | ⟨m, hm, e⟩
      · exact h.2 p hp v hv
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        split_ifs at hm with hs
        · have h3 := (List.mem_filter.1 (List.mem_of_mem_take hm)).2
          simp only [decide_eq_true_eq] at h3
          have sub : (univ.filter fun q => m ∈ ((c.slot q).sent r).take (pick q)) ⊆
              insert 0 (univ.filter fun q : Fin 4 => q ≠ 0 ∧ (c.slot q).state.1 = some m) := fun q hq => by
            by_cases h0 : q = 0
            · simp [h0]
            · simp only [mem_filter, mem_univ, true_and] at hq
              simp [h0, h.1 q h0 r m (List.mem_of_mem_take hq)]
          have := (card_le_card sub).trans (card_insert_le _ _)
          omega
        · simp at hm

theorem inv_run (es : List (Event (two true))) (tape : ℕ → Bool) (c : Cfg (two true)) (h : Inv c) : Inv (run es tape c) := by
  induction es generalizing tape c with
  | nil => exact h
  | cons e es ih => exact ih _ _ (inv_act c _ e h)

/-- Control: if the first vote is marked on disk, a restart still forgets the signature, yet no two schedules give both
statements three signers. -/
theorem marked_once (es es' : List (Event (two true))) (tape tape' : ℕ → Bool) :
    let both := twice {0} 1 es es' tape tape' (launch fun _ => none)
    ¬ (3 ≤ #(signers both false) ∧ 3 ≤ #(signers both true)) := by
  intro both ⟨h0, h1⟩
  have i1 : Inv (restart {1} (run es tape (launch (D := two true) fun _ => none))) :=
    inv_act _ false (.restart 1) (inv_run es tape _ ⟨by simp [launch], by simp [launch]⟩)
  have i2 : Inv both := by
    refine inv_run es' tape' _ ⟨fun q hq => by simpa [rewind, hq] using i1.1 q hq, fun p hp v hv => ?_⟩
    refine (i1.2 p hp v hv).trans (card_le_card fun q hq => ?_)
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    exact ⟨hq.1, by simpa [rewind, hq.1] using hq.2⟩
  have one : ∀ v, 3 ≤ #(signers both v) → ∃ p, p ≠ 0 ∧ (p, v) ∈ both.posts := fun v hv => by
    by_contra hn
    push Not at hn
    have : signers both v ⊆ {0} := fun p hp => by
      by_contra h
      exact hn p (by simpa using h) (mem_filter.1 hp).2
    have := card_le_card this
    simp at this
    omega
  obtain ⟨p, hp, ha⟩ := one _ h0
  obtain ⟨q, hq, hb⟩ := one _ h1
  have a := i2.2 p hp _ ha
  have b := i2.2 q hq _ hb
  have d : Disjoint (univ.filter fun q : Fin 4 => q ≠ 0 ∧ (both.slot q).state.1 = some false)
      (univ.filter fun q : Fin 4 => q ≠ 0 ∧ (both.slot q).state.1 = some true) := by
    rw [disjoint_filter]
    intro x _ h h'
    simp [h.2] at h'
  have u : (univ.filter fun q : Fin 4 => q ≠ 0 ∧ (both.slot q).state.1 = some false) ∪
      (univ.filter fun q : Fin 4 => q ≠ 0 ∧ (both.slot q).state.1 = some true) ⊆ univ.erase 0 := fun x hx => by
    simp only [mem_union, mem_filter, mem_univ, true_and] at hx
    rcases hx with h | h <;> simp [h.1]
  have := card_le_card u
  rw [card_union_of_disjoint d, show #((univ : Finset (Fin 4)).erase 0) = 3 by decide] at this
  omega

end LowerBounds.Signer.Restart.Witness.Marked
