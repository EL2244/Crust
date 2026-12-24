import LateApproval.Proof.Plan
import MoulinTables.Proof.Early.Walk

/-! # The walk with values ahead reads each stored value once -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset Function Classical
open MoulinTables MoulinTables.Chain
open scoped ENNReal
variable {F : Form} {p : Profile} {flag : F.Cover → Bool} {test : Test F} {ball : Seed → Out} {k : Public}

theorem ahead_walk (s : Seen F p) (l : Listing p) (pl₀ : Plans F) (xs : List Position) (nk : (xs.map (·.kit)).Nodup) (na : (xs.map (·.attempt)).Nodup)
    (live : Bool) (pl : Plans F) (ν : PMF Values) (P : Name → Prop) (hν : ∀ a, P a → Loose ν a) (hP : ∀ x ∈ xs, P x.attempt)
    (g : Writes × Drawn → List (Cell F) → ℝ≥0∞) (G : Writes × Drawn × Plans F → Values → ℝ≥0∞)
    (le : ∀ w m pl' ν', w.2.length = xs.length → Laid xs live (w.2.map (·.2)) m pl pl' → (∀ a, P a → ¬ Read xs live m a → Loose ν' a) →
      g w m ≤ mean ν' (G (w.1, w.2, pl'))) :
    mean (openAll ball k.1.2 l xs) (fun w => mean (if live then Chain.chain (fun _ _ => unif F.M) (testAt s test) (xs.zip (w.2.map (·.2))) else .pure [])
      (g w)) ≤ mean ν fun v => mean (aheadWalk flag ball k test ⟨s, v, pl₀⟩ l xs live pl) (G · v) := by
  induction xs generalizing live pl ν P g G with
  | nil =>
    have := le ([], []) [] pl ν rfl ⟨nofun, fun _ => rfl, fun _ _ => rfl, nofun⟩ fun a h _ => hν a h
    simpa [openAll, aheadWalk, Chain.chain] using this
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at nk na
    have tail (y o) (live' : Bool) (pl₁ : Plans F) (ν' : PMF Values) (P' : Name → Prop) (hν : ∀ a, P' a → Loose ν' a) (hP : ∀ x ∈ xs, P' x.attempt)
        (f : List (Cell F) → List (Cell F)) (laid : ∀ cs m pl', Laid xs live' cs m pl₁ pl' → Laid (x :: xs) live (pickOf ball o :: cs) (f m) pl pl')
        (read : ∀ m a, P a → ¬ Read (x :: xs) live (f m) a → P' a ∧ ¬ Read xs live' m a) :=
      ih nk.2 na.2 live' pl₁ ν' P' hν hP (fun w m => g (opened k.1.2 l x y o :: w.1, (y, pickOf ball o) :: w.2) (f m))
        (fun w v => G (opened k.1.2 l x y o :: w.1, (y, pickOf ball o) :: w.2.1, w.2.2) v) fun w m pl' ν'' a b c =>
          le (_, _) _ pl' ν'' (by simp [a]) (laid _ _ _ b) fun a h n => c a (read m a h n).1 (read m a h n).2
    have rest' (y) (m : y ∈ xs) : P y.attempt ∧ y.attempt ≠ x.attempt := ⟨hP y (List.mem_cons_of_mem _ m), na.1 y m⟩
    cases live with
    | false =>
      simp only [openAll, aheadWalk, mean_bind', mean_pure', Bool.false_and, Bool.false_eq_true, if_false, Option.elim_none, mean_map']
      rw [mean_comm ν]
      refine mean_mono _ fun y _ => ?_
      rw [mean_comm ν]
      refine mean_mono _ fun o _ => ?_
      simpa only [Bool.false_eq_true, if_false, id] using tail y o false pl ν P hν (fun y m => (rest' y m).1) id
        (fun cs m pl' => Laid.idle nk.1) fun m a h _ => ⟨h, fun r => nomatch r.1⟩
    | true =>
      have self (m : List (Cell F)) (a) (h : ¬ Read (x :: xs) true m a) : a ≠ x.attempt := fun e => h ⟨rfl, 0, x, rfl, e.symm, nofun⟩
      -- the live position, once its values are fixed
      have live (y o) (ν' : PMF Values) (rest : ∀ a, P a ∧ a ≠ x.attempt → Loose ν' a) :
          mean (openAll ball k.1.2 l xs) (fun w => mean (Chain.chain (fun _ _ => unif F.M) (testAt s test) ((x :: xs).zip (pickOf ball o :: w.2.map (·.2))))
            (g (opened k.1.2 l x y o :: w.1, (y, pickOf ball o) :: w.2))) ≤
          mean ν' fun v => mean ((pickOf ball o).elim
            ((fun w => (opened k.1.2 l x y o :: w.1, (y, pickOf ball o) :: w.2.1, w.2.2)) <$> aheadWalk flag ball k test ⟨s, v, pl₀⟩ l xs false pl) fun c => do
              let D ← unif F.M; let z ← test (s.cover x.attempt) (s.face x.kit) c D (s.commit x.attempt).1
              (fun w => (opened k.1.2 l x y o :: w.1, (y, pickOf ball o) :: w.2.1, w.2.2)) <$>
                aheadWalk flag ball k test ⟨s, v, pl₀⟩ l xs z.isNone (update pl x.kit (some (x.attempt, c, D, z)))) (G · v) := by
        cases c : pickOf ball o with
        | none =>
          have := tail y o false pl ν' _ rest rest' id (fun cs m pl' => Laid.idle nk.1) fun m a h n => ⟨⟨h, self _ _ n⟩, fun r => nomatch r.1⟩
          simp only [c, Bool.false_eq_true, if_false, id] at this
          simpa only [List.zip_cons_cons, Chain.chain, Option.elim_none, mean_map'] using this
        | some c' =>
          simp only [List.zip_cons_cons, Chain.chain, Option.elim_some, mean_bind', mean_bind, mean_map', mean_cons]
          rw [mean_comm ν', mean_comm (openAll ..)]
          refine mean_mono _ fun D _ => ?_
          rw [mean_comm ν', mean_comm (openAll ..)]
          refine mean_mono _ fun z _ => ?_
          have := tail y o z.isNone (update pl x.kit (some (x.attempt, c', D, z))) ν' _ rest rest' ((D, z) :: ·)
            (fun cs m pl' h => c ▸ h.cons nk.1) fun m a h n => ⟨⟨h, self _ _ n⟩, fun r => n r.cons⟩
          simpa only [c] using this
      cases fl : flag (s.cover x.attempt) with
      | false =>
        simp only [openAll, aheadWalk, mean_bind', mean_pure', fl, Bool.and_false, Bool.false_eq_true, if_false, if_true, List.map_cons]
        rw [mean_comm ν]
        refine mean_mono _ fun y _ => ?_
        rw [mean_comm ν]
        exact mean_mono _ fun o _ => live y o ν fun a h => hν a h.1
      | true =>
        rw [mean_redraw (hν _ (hP x (by simp)))]
        simp only [openAll, aheadWalk, mean_bind', mean_pure', fl, Bool.and_true, if_true, update_self, List.map_cons]
        rw [mean_comm ν, mean_comm (unif Plus)]
        refine mean_mono _ fun o _ => ?_
        rw [mean_comm ν]
        refine mean_mono _ fun y _ => ?_
        simpa only [mean_map] using live y o (ν.map (update · x.attempt o)) fun a h => (hν a h.1).put h.2 o

end LateApproval
