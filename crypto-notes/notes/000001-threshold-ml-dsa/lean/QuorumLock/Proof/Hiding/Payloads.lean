import QuorumLock.Proof.Hiding.Bound
/-! # The ideal game does not read payloads below a quorum -/
open Finset
open scoped BigOperators ENNReal Classical
namespace QuorumLock
open Shared.QueryTrees

variable {P : Params}

def swapTree (π : P.Slot → P.Honest → P.Msg → P.Payload → P.Payload) :
    Alg (Query P) (Answer P) Bool → Alg (Query P) (Answer P) Bool
  | .ret b => .ret b
  | .ask q k => .ask (q.swap π) fun a => swapTree π (k a)

noncomputable def voters (pv : P.Honest → Option (P.Msg × P.Payload)) (g : P.Msg) : ℕ :=
  (univ.filter fun j => (pv j).map (·.1) = some g).card

theorem voters_update (pv : P.Honest → Option (P.Msg × P.Payload)) (i : P.Honest) (g g' : P.Msg) (p : P.Payload) :
    voters (Function.update pv i (some (g, p))) g' ≤ voters pv g' + if g' = g then 1 else 0 := by
  unfold voters
  split_ifs with h
  · refine le_trans (Finset.card_le_card (t := insert i (univ.filter fun j => (pv j).map (·.1) = some g')) fun j hj => ?_)
      (Finset.card_insert_le _ _)
    by_cases e : j = i
    · simp [e]
    · simpa [e] using hj
  · refine Finset.card_le_card fun j hj => ?_
    by_cases e : j = i
    · subst e; simp [Ne.symm h] at hj
    · simpa [e] using hj

theorem leak_eq (pv pv' : P.Honest → Option (P.Msg × P.Payload)) (g : P.Msg)
    (hm : ∀ j, (pv j).map (·.1) = (pv' j).map (·.1))
    (h : (∀ j p p', pv j = some (g, p) → pv' j = some (g, p') → p = p') ∨ voters pv g < P.D) :
    leakOf pv g = leakOf pv' g := by
  have hf : Full pv g ↔ Full pv' g := by unfold Full; simp only [hm]
  funext j
  have hj := hm j
  unfold leakOf
  cases e : pv j with
  | none => rw [e] at hj; cases e' : pv' j with
    | none => rfl
    | some y => rw [e'] at hj; cases hj
  | some y => rw [e] at hj; cases e' : pv' j with
    | none => rw [e'] at hj; cases hj
    | some y' =>
      obtain ⟨g1, p1⟩ := y; obtain ⟨g2, p2⟩ := y'
      rw [e'] at hj
      obtain rfl : g1 = g2 := Option.some.inj hj
      simp only [← hf]
      split_ifs with hc
      · obtain ⟨rfl, hfull⟩ := hc
        rcases h with h | h
        · rw [h j p1 p2 e e']
        · exact absurd hfull (not_le.2 h)
      · rfl

theorem swap_run (c : Coins P) (π : P.Slot → P.Honest → P.Msg → P.Payload → P.Payload) :
    ∀ (B : Alg (Query P) (Answer P) Bool) (m : P.Slot → P.Msg → ℕ) (pv pv' : Payloads P) (σ : SimState P),
      (∀ s j, (pv s j).map (·.1) = (pv' s j).map (·.1)) →
      (∀ s g, (∀ i p, π s i g p = p) → ∀ j p p', pv s j = some (g, p) → pv' s j = some (g, p') → p = p') →
      (∀ s g, ¬ (∀ i p, π s i g p = p) → B.Bound (fun q => q.isLock s g = true) (m s g) ∧ voters (pv s) g + m s g < P.D) →
      runWith (idealStep c) (swapTree π B) (pv', σ) = runWith (idealStep c) B (pv, σ)
  | .ret _, _, _, _, _, _, _, _ => rfl
  | .ask q k, m, pv, pv', σ, h1, h2, h3 => by
    cases q with
    | lock s i g p =>
      have hb : ∀ a s' g', ¬ (∀ i p, π s' i g' p = p) →
          (k a).Bound (fun q => q.isLock s' g' = true) (m s' g' - if s = s' ∧ g = g' then 1 else 0) ∧
            (if s = s' ∧ g = g' then 1 else 0) ≤ m s' g' := fun a s' g' hn => by
        have := Alg.bound_ask.1 (h3 s' g' hn).1
        split_ifs with e
        · obtain ⟨m', hm, hk⟩ := this.1 (by simpa [Query.isLock] using e)
          rw [hm]; exact ⟨hk a, by omega⟩
        · exact ⟨this.2 (by simpa [Query.isLock] using e) a, Nat.zero_le _⟩
      simp only [swapTree, Query.swap, runWith, idealStep]
      split_ifs
      · have k1 : ∀ s' j, (Function.update pv s (Function.update (pv s) i (some (g, p))) s' j).map (·.1) =
            (Function.update pv' s (Function.update (pv' s) i (some (g, π s i g p))) s' j).map (·.1) := fun s' j => by
          by_cases e : s' = s
          · subst e
            by_cases e' : j = i
            · subst e'; simp
            · simp [e', h1]
          · simp [e, h1]
        have k2 : ∀ s' g', (∀ i p, π s' i g' p = p) → ∀ j x x',
            Function.update pv s (Function.update (pv s) i (some (g, p))) s' j = some (g', x) →
            Function.update pv' s (Function.update (pv' s) i (some (g, π s i g p))) s' j = some (g', x') → x = x' := by
          intro s' g' hfix j x x' a b
          by_cases e : s' = s
          · subst e
            by_cases e' : j = i
            · subst e'
              simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at a b
              obtain ⟨rfl, rfl⟩ := a
              rw [← b.2, hfix]
            · simp only [Function.update_self, Function.update_of_ne e'] at a b
              exact h2 _ _ hfix j x x' a b
          · simp only [Function.update_of_ne e] at a b
            exact h2 _ _ hfix j x x' a b
        have k3 : ∀ s' g', ¬ (∀ i p, π s' i g' p = p) →
            voters (Function.update pv s (Function.update (pv s) i (some (g, p))) s') g' +
              (m s' g' - if s = s' ∧ g = g' then 1 else 0) < P.D := fun s' g' hn => by
          have a := (h3 s' g' hn).2
          have b := (hb {} s' g' hn).2
          by_cases e : s' = s
          · subst e
            have d := voters_update (pv s') i g g' p
            simp only [Function.update_self, true_and, eq_comm (a := g)] at b ⊢
            split_ifs at b d ⊢ <;> omega
          · simp only [Function.update_of_ne e]; omega
        have hl : leakOf (Function.update (pv s) i (some (g, p))) g =
            leakOf (Function.update (pv' s) i (some (g, π s i g p))) g := by
          refine leak_eq _ _ g (fun j => by simpa using k1 s j) ?_
          by_cases hfix : ∀ i p, π s i g p = p
          · exact .inl fun j x x' a b => k2 s g hfix j x x' (by simpa using a) (by simpa using b)
          · have := k3 s g hfix
            simp only [Function.update_self] at this
            exact .inr (by omega)
        simp only [hl]
        exact swap_run c π _ (fun s' g' => m s' g' - if s = s' ∧ g = g' then 1 else 0) _ _ _ k1 k2
          fun s' g' hn => ⟨(hb _ s' g' hn).1, k3 s' g' hn⟩
      · exact swap_run c π _ (fun s' g' => m s' g' - if s = s' ∧ g = g' then 1 else 0) _ _ _ h1 h2
          fun s' g' hn => ⟨(hb _ s' g' hn).1, by have := (h3 s' g' hn).2; omega⟩
    | _ =>
      exact swap_run c π (k _) m _ _ _ h1 h2 fun s g hn =>
        ⟨(Alg.bound_ask.1 (h3 s g hn).1).2 (by simp [Query.isLock]) _, (h3 s g hn).2⟩

theorem swapTree_bound (π : P.Slot → P.Honest → P.Msg → P.Payload → P.Payload) (p : Query P → Prop)
    (hp : ∀ q, p (q.swap π) ↔ p q) :
    ∀ (B : Alg (Query P) (Answer P) Bool) (Q : ℕ), B.Bound p Q → (swapTree π B).Bound p Q
  | .ret _, _, _ => Alg.bound_ret _ _ _
  | .ask q k, Q, hb => by
    rw [Alg.bound_ask] at hb
    exact Alg.bound_ask.2 ⟨fun h => (hb.1 ((hp q).1 h)).imp fun m h' => ⟨h'.1, fun a => swapTree_bound π p hp _ _ (h'.2 a)⟩,
      fun h a => swapTree_bound π p hp _ _ (hb.2 (fun h' => h ((hp q).2 h')) a)⟩

theorem treeIdeal_swap (B : Alg (Query P) (Answer P) Bool) (π : P.Slot → P.Honest → P.Msg → P.Payload → P.Payload)
    (hD : 1 ≤ P.D) (hl : ∀ s g, (∀ i p, π s i g p = p) ∨ B.Bound (fun q => q.isLock s g = true) (P.D - 1)) :
    treeIdeal (swapTree π B) = treeIdeal B := by
  unfold treeIdeal
  refine Ex_congr _ fun φ => Ex_congr _ fun H => Ex_congr _ fun T => Ex_congr _ fun e => ?_
  rw [swap_run _ π B (fun _ _ => P.D - 1) (fun _ _ => none) _ _ (fun _ _ => rfl) (fun _ _ _ _ _ _ h => by cases h)
    fun s g hn => ⟨(hl s g).resolve_left hn, by simp [voters]; omega⟩]

theorem runWith_swap (w : World P) (π : P.Slot → P.Honest → P.Msg → P.Payload → P.Payload) :
    ∀ (B : Alg (Query P) (Answer P) Bool) (st : State P),
      runWith (fun st x => w.step st (x.swap π)) B st = runWith w.step (swapTree π B) st
  | .ret _, _ => rfl
  | .ask _ k, _ => runWith_swap w π (k _) _

end QuorumLock
