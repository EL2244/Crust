import MoulinMajority.Witness.Controls.RunShowWalkBlind
open Moulin
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

def swapPassed (n : ℕ) (p : List (SessionId G3 × (Party G3 → OutputShares))) (w : World G3) : World G3 :=
  { w with committed := p ++ w.committed.drop n }

theorem lookup_isSome_of_keys {α β : Type} [BEq α] (l l' : List (α × β)) (h : l.map (·.1) = l'.map (·.1)) (x : α) :
    (l.lookup x).isSome = (l'.lookup x).isSome := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons y l ih => cases l' with
    | nil => simp at h
    | cons y' l' =>
      simp only [List.map_cons, List.cons.injEq] at h
      rcases y with ⟨k, v⟩; rcases y' with ⟨k', v'⟩
      simp only at h; obtain ⟨rfl, h⟩ := h
      simp only [List.lookup]
      cases x == k <;> simp [ih l' h]

theorem bind_congr_supp {α β : Type} (p : PMF α) (f g : α → PMF β) (h : ∀ x ∈ p.support, f x = g x) :
    p.bind f = p.bind g := by
  ext y
  simp only [PMF.bind_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · rw [PMF.mem_support_iff, not_not] at hx
    simp [hx]

theorem first_keeps (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3) (a : PrepRun G3) (κ : PrepResult G3)
    (s : (U1 G3).σ) : ∀ x ∈ ((redrawnMode T δ).firstCommit w a κ s).support, x.2.1 = s.1 := by
  intro x hx
  simp only [redrawnMode, fixedMode, fixDith, Mode.fixT, mode'] at hx
  split_ifs at hx
  · change x ∈ (PMF.pure ((0 : Party G3 → OutputShares), (U1 G3).lose s)).support at hx
    rw [PMF.support_pure, Set.mem_singleton_iff] at hx; rw [hx]; rfl
  · rw [Above.pick, PMF.support_map] at hx
    obtain ⟨y, -, rfl⟩ := hx; rfl
  · change x ∈ (PMF.pure ((0 : Party G3 → OutputShares), s)).support at hx
    rw [PMF.support_pure, Set.mem_singleton_iff] at hx; rw [hx]

theorem U1_enter_some (e : Entry G3) (v : Fp) (b : Bool) :
    (U1 G3).enter e ((some v, b) : (U1 G3).σ) = PMF.pure (α := Response G3 × (U1 G3).σ) (.quiet, (some v, b)) := by
  simp [U1]

theorem pass_swap (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3) (p : List (SessionId G3 × (Party G3 → OutputShares)))
    (hp : p.map (·.1) = w.committed.map (·.1)) (a : PrepRun G3) (κ : PrepResult G3) (v : Fp) (b : Bool) :
    (World.commit { w with committed := p } (redrawnMode T δ) a κ) ((some v, b) : (U1 G3).σ) =
      ((World.commit w (redrawnMode T δ) a κ) ((some v, b) : (U1 G3).σ)).map
        (fun y => ((y.1.1, swapPassed w.committed.length p y.1.2), y.2)) := by
  rcases hr : a.transcript.sid with _ | I
  · rw [pass_none (h := hr), pass_none (h := hr)]
    show PMF.pure _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map]
    simp [swapPassed]
  · rw [pass_eq (h := hr), pass_eq (h := hr)]
    have hk := lookup_isSome_of_keys p w.committed hp I
    have he (e : Entry G3) : (redrawnMode T δ).enter e ((some v, b) : (U1 G3).σ) =
        PMF.pure (α := Response G3 × (U1 G3).σ) (.quiet, (some v, b)) := U1_enter_some e v b
    have he' (e : Entry G3) (b' : Bool) : (redrawnMode T δ).enter e ((some v, b') : (U1 G3).σ) =
        PMF.pure (α := Response G3 × (U1 G3).σ) (.quiet, (some v, b')) := U1_enter_some e v b'
    by_cases hl : (w.committed.lookup I).isSome = true
    · have hl' : (p.lookup I).isSome = true := hk.trans hl
      simp only [World.firstAt, hl, hl', if_true, pure_bind]
      simp only [Functor.map, StateT.map, bind]
      rw [he, he]
      show PMF.bind (PMF.pure _) _ = PMF.map _ (PMF.bind (PMF.pure _) _)
      rw [PMF.pure_bind, PMF.pure_bind]
      show PMF.pure _ = PMF.map _ (PMF.pure _)
      rw [PMF.pure_map]
      simp [swapPassed]
    · have hl' : ¬ (p.lookup I).isSome = true := fun h => hl (hk.symm.trans h)
      have hfa : ({ w with committed := p } : World G3).firstAt (redrawnMode T δ) I a κ =
          (fun u => ({ w with committed := p ++ [(I, u)] } : World G3)) <$> (redrawnMode T δ).firstCommit w a κ := by
        simp only [World.firstAt]; rw [if_neg hl']; rfl
      have hfb : w.firstAt (redrawnMode T δ) I a κ =
          (fun u => ({ w with committed := w.committed ++ [(I, u)] } : World G3)) <$> (redrawnMode T δ).firstCommit w a κ := by
        simp only [World.firstAt]; rw [if_neg hl]
      have key (g : (Party G3 → OutputShares) → World G3) :
          ((g <$> (redrawnMode T δ).firstCommit w a κ) >>= fun w' => (·, w') <$> (redrawnMode T δ).enter (w'.entryAt I a κ))
            ((some v, b) : (U1 G3).σ) =
          PMF.map (fun x => ((Response.quiet, g x.1), x.2)) ((redrawnMode T δ).firstCommit w a κ ((some v, b) : (U1 G3).σ)) := by
        simp only [Functor.map, StateT.map, bind, StateT.bind]
        rw [PMF.bind_bind, ← PMF.bind_pure_comp]
        refine bind_congr_supp _ _ _ fun x hx => ?_
        have hx2 : x.2 = ((some v, x.2.2) : (U1 G3).σ) := Prod.ext (first_keeps T δ w a κ ((some v, b) : (U1 G3).σ) x hx) rfl
        show (PMF.pure (g x.1, x.2)).bind _ = _
        rw [PMF.pure_bind]
        dsimp only
        rw [hx2, he' _ x.2.2]
        show (PMF.pure _).bind _ = _
        rw [PMF.pure_bind]
        show PMF.pure _ = PMF.pure _
        congr 1
        exact Prod.ext rfl hx2.symm
      rw [hfa, hfb, key, key, PMF.map_comp]
      congr 1
      funext x
      simp [swapPassed]

theorem settle_swap (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3) (p : List (SessionId G3 × (Party G3 → OutputShares)))
    (hp : p.map (·.1) = w.committed.map (·.1)) (c : ℕ) (a : PrepRun G3) (f : PreCommit G3 (PrepResult G3)) (v : Fp) (b : Bool) :
    (World.settle { w with committed := p } (redrawnMode T δ) c a f) ((some v, b) : (U1 G3).σ) =
      ((World.settle w (redrawnMode T δ) c a f) ((some v, b) : (U1 G3).σ)).map
        (fun y => ((y.1.1, swapPassed w.committed.length p y.1.2), y.2)) := by
  cases f with
  | send s k =>
    rw [settle_fly, settle_fly]
    show PMF.pure _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map]
    simp [swapPassed, World.flown, World.own]
  | fail =>
    rw [settle_fail, settle_fail]
    show PMF.pure _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map]
    simp [swapPassed]
  | done κ =>
    rw [settle_done, settle_done]
    exact pass_swap T δ { w with runs := w.runs.set c { a with result := some κ } } p hp { a with result := some κ } κ v b
  | ask x k => exact x.elim
end MoulinMajority.Ablation.Game
