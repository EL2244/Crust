import Twins.UnfoldingFromBudget
import Twins.BudgetRows
/-! The unfolding theorem, and its form for nested twins. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {D0 : L T} [Fintype T.V] [Nonempty T.V] {J : Type} [Fintype J]
  {fam : T.PD → J} {p εf : ℝ} {ε : J → ℝ} {t : J → ℕ} {a s k q n Q : ℕ}

/-- The event bound: an event ever shows with chance at most κ(Q). -/
theorem event_le (R : S.RareRows fam p ε t εf a) {α} {P : P T α} (f : Free S.Ev D0)
    (b : S.Spent P D0 Q) : pr P D0 (fun E => ¬ Free S.Ev E) ≤ kapRows p ε t εf a Q :=
  (pr_event b).trans (budget_bound R P f Q)

/-- **The unfolding theorem**, any caller (validators' runs may interleave), after a good set-up. -/
theorem unfolding_any (H : S.Sound) (R : S.RareRows fam p ε t εf a) (hs : ∀ i, s ≤ S.len i + 1)
    (K : S.Keys D0) (f : Free S.Ev D0) {α} {P : P T α} (b : S.Spent P D0 Q) :
    pr P D0 (fun E => ¬ S.Always S.AccM s D0 E) ≤ kapRows p ε t εf a Q :=
  (pr_mono fun _ _ _ n f => n (always H K f hs)).trans (event_le R f b)

/-- **The unfolding theorem** with set-up. The calls su come first; system and parties depend on their answers.
The last term is δ_K: keys clash, or an event shows among the set-up calls. -/
theorem unfolding_setup {α} (su : P T α) (Sig : L T → Sys T) (A : L T → World T) {s0 : ℕ}
    (hyp : ∀ D, (Sig D).Sound ∧ (Sig D).RareRows fam p ε t εf a ∧ (∀ i, s ≤ (Sig D).len i + 1) ∧ (Sig D).Adds k ∧ (A D).Bound q n)
    (h0 : ∀ r D, Ends su [] r D → (Sig D).size D ≤ s0) :
    ex (fun _ D0 => pr ((A D0).progM (Sig D0) ∅) D0 fun E => ¬ (Sig D0).Always (Sig D0).AccM s D0 E) su [] ≤
      kapRows p ε t εf a (s0 + q + n * (k + 2)) + pr su [] fun D => ¬ ((Sig D).Keys D ∧ Free (Sig D).Ev D) :=
  two_phase su _ _ (hyp []).2.1.kap_nonneg (fun _ => pr_le_one) fun r D x K =>
    let ⟨H, R, hs, hk, b⟩ := hyp D
    unfolding_any H R hs K.1 K.2 (spentM H K.1 hk b (by have := h0 r D x; omega))

/-- **Nested twins**, record hashed. -/
theorem nested_twins (H : S.Sound) (N : S.Nested) (R : S.RareRows fam p ε t εf a)
    (hs : ∀ i, s ≤ S.len i + 1) (K : S.Keys D0) (f : Free S.Ev D0) {α} {P : P T α} (b : S.Spent P D0 Q) :
    pr P D0 (fun E => ¬ S.Always S.AccN s D0 E) ≤ kapRows p ε t εf a Q :=
  (pr_mono fun _ _ _ n f => n (alwaysN H N K f hs)).trans (event_le R f b)
end LazyTwins.Sys
