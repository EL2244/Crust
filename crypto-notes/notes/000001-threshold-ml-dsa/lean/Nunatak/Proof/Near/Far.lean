import Nunatak.Proof.Near.Mix
import Nunatak.Proof.Near.Twin
import Nunatak.Proof.StrongPlan
import Common.Tools.Calls
/-! # The union bound of the near phase

In the detached game, a strong win either avoids every attempt that is never opened, which is a win of `detachedFar`, or is
near one of them. Since a forger starts at most `N` attempts, the chance of a strong win is at most the chance of a win of
`detachedFar` plus, for each `τ < N`, the chance that attempt `τ` is never opened and the forgery is near it. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

section Closed
variable {α β : Type}
theorem mean_law_bind (p : Prog Empty (fun _ => Unit) α) (f : α → Prog Empty (fun _ => Unit) β) (g : β → ℝ≥0∞) :
    mean (law (p >>= f)) g = mean (law p) fun a => mean (law (f a)) g := by
  rw [Gyre.Online.law_bind, mean_bind]
theorem mean_law_pure (a : α) (g : α → ℝ≥0∞) : mean (law (pure a : Prog Empty (fun _ => Unit) α)) g = g a := by
  rw [Gyre.Online.law_pure, mean_pure]
theorem mean_law_map (f : α → β) (p : Prog Empty (fun _ => Unit) α) (g : β → ℝ≥0∞) :
    mean (law (f <$> p)) g = mean (law p) fun a => g (f a) := by
  rw [Gyre.Online.law_map, mean_map]
theorem law_true_bind (p : Prog Empty (fun _ => Unit) α) (f : α → Prog Empty (fun _ => Unit) Prop) :
    law (p >>= f) True = mean (law p) fun a => law (f a) True := by
  rw [← mean_ind_true, mean_law_bind]; simp only [mean_ind_true]
theorem law_true_sample (p : PMF α) (f : α → Prog Empty (fun _ => Unit) Prop) :
    law (sample p >>= f) True = mean p fun a => law (f a) True := by
  rw [law_true_bind, Gyre.Online.law_sample]
/-- The value at one place of `each` has the law of the program at that place. -/
theorem mean_law_each : ∀ (n : ℕ) (f : Fin n → Prog Empty (fun _ => Unit) β) (j : Fin n) (g : β → ℝ≥0∞),
    mean (law (each n f)) (fun v => g (v j)) = mean (law (f j)) g
  | 0, _, j, _ => j.elim0
  | n + 1, f, j, g => by
    simp only [each, mean_law_bind, mean_law_pure]
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero, mean_const]
    · simp only [Fin.cons_succ]
      rw [show (fun _ : β => mean (law (each n fun i => f i.succ)) fun v => g (v i)) =
        fun _ => mean (law (f i.succ)) g from funext fun _ => mean_law_each n _ i g]
      exact mean_const _ _
end Closed

/-! ## The last step of `detachedFar` -/
/-- Whether attempt `j` is kept clear: opened, or the forgery is not near it. -/
def farOne (H : Bytes → Out) (pk : PK) (A : Mat) (o : Bytes × Sig) (st : State) (j : Fin st.attempts.length) :
    Prog Empty (fun _ => Unit) Prop := do
  let r := st.attempts[j]
  if st.Opened j then pure True
  else match st.nonces[r.nonce]? with
    | some n => (¬ ·) <$> near (fixedHash H) pk A n.J r (maskImage A (r.P n.J)) o
    | none => pure True
/-- The last step of `detachedFar`. -/
def farFin (H : Bytes → Out) (pk : PK) (A : Mat) (x : (Bytes × Sig) × State) : Prog Empty (fun _ => Unit) Prop := do
  let far ← each x.2.attempts.length (farOne H pk A x.1 x.2)
  pure ((← accepts (fixedHash H) 55 pk x.1.1 x.1.2) ∧ (x.1.1, some x.1.2) ∉ x.2.log ∧ x.2.stopped = false ∧ ∀ j, far j)

/-- An attempt that is not kept clear is one whose near event holds. -/
theorem farOne_not (H : Bytes → Out) (pk : PK) (A : Mat) (o : Bytes × Sig) (st : State) (j : Fin st.attempts.length) :
    mean (law (farOne H pk A o st j)) (fun x => ind (¬ x)) = nearLast H pk A j o st := by
  have hj : st.attempts[(j : ℕ)]? = some st.attempts[j] := List.getElem?_eq_getElem j.isLt
  unfold farOne nearLast
  rw [hj]
  dsimp only
  by_cases ho : st.Opened j
  · rw [if_pos ho, mean_law_pure]
    rcases st.nonces[st.attempts[j].nonce]? with _ | n
    · simp
    · simp [ho]
  · rw [if_neg ho]
    rcases st.nonces[st.attempts[j].nonce]? with _ | n
    · simp [mean_law_pure]
    · dsimp only
      rw [mean_law_map, ind_pos ho, one_mul, ← mean_ind_true]
      exact mean_congr _ fun x _ => ind_congr not_not

/-- **The bound at the end of a run.** -/
theorem wins_le_far (H : Bytes → Out) (pk : PK) (A : Mat) (N : ℕ) (o : Bytes × Sig) (st : State)
    (hl : st.attempts.length ≤ N) :
    wins H pk true o st ≤ mean (law (farFin H pk A (o, st))) ind + ∑ τ ∈ range N, nearLast H pk A τ o st := by
  set L : Prop := (o.1, some o.2) ∉ st.log ∧ st.stopped = false
  have hw : wins H pk true o st = valid H pk o * ind L := by simp [wins, L]
  have hf : mean (law (farFin H pk A (o, st))) ind =
      mean (law (each st.attempts.length (farOne H pk A o st))) fun far => valid H pk o * ind (L ∧ ∀ j, far j) := by
    unfold farFin
    rw [mean_law_bind]
    refine mean_congr _ fun far _ => ?_
    rw [mean_law_bind]
    simp only [mean_law_pure]
    rw [valid, ← mean_ind_true, ← mean_mul_const]
    exact mean_congr _ fun acc _ => by rw [← ind_and]; exact ind_congr (by simp [L, and_assoc])
  set E := law (each st.attempts.length (farOne H pk A o st))
  calc wins H pk true o st = mean E fun _ => valid H pk o * ind L := by rw [hw, mean_const]
    _ ≤ mean E fun far => valid H pk o * ind (L ∧ ∀ j, far j) + ind (∃ j, ¬ far j) := by
        refine mean_mono _ fun far _ => ?_
        by_cases h : ∀ j, far j
        · rw [show ind (∃ j, ¬ far j) = 0 from ind_neg (by simpa using h), add_zero]
          exact le_of_eq (congrArg _ (ind_congr (by simp [h])))
        · rw [show ind (∃ j, ¬ far j) = 1 from ind_pos (by simpa using h)]
          exact le_add_left (mul_le_one' (valid_le_one H pk o) (ind_le_one _))
    _ = mean (law (farFin H pk A (o, st))) ind + mean E fun far => ind (∃ j, ¬ far j) := by rw [mean_add, hf]
    _ ≤ mean (law (farFin H pk A (o, st))) ind + ∑ τ ∈ range N, nearLast H pk A τ o st := by
        gcongr
        calc mean E (fun far => ind (∃ j, ¬ far j))
            = mean E (fun far => ind (∃ j ∈ (univ : Finset (Fin st.attempts.length)), ¬ far j)) :=
              mean_congr _ fun far _ => ind_congr (by simp)
          _ ≤ ∑ j : Fin st.attempts.length, mean E fun far => ind (¬ far j) := mean_ind_exists_le _ _ _
          _ = ∑ j : Fin st.attempts.length, nearLast H pk A j o st := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← farOne_not]
              exact mean_law_each _ _ j fun x => ind (¬ x)
          _ = ∑ τ ∈ range st.attempts.length, nearLast H pk A τ o st :=
              Fin.sum_univ_eq_sum_range (fun τ => nearLast H pk A τ o st) _
          _ ≤ ∑ τ ∈ range N, nearLast H pk A τ o st :=
              Finset.sum_le_sum_of_subset (Finset.range_mono hl)

/-! ## At most `N` attempts -/
/-- A step adds an attempt only on an ask for one. -/
theorem parties_len (H : Bytes → Out) (pk : PK) (ans : Ans) (x : Empty ⊕ Ask) (st : State) :
    Leaves (fun r => r.2.attempts.length ≤ st.attempts.length + (Sum.elim (fun _ => false) Ask.isAttempt x).toNat)
      (parties (fun y => call y) (fixedHash H) pk ans x st) := by
  rcases x with y | x
  · exact y.elim
  cases x with
  | nonce J X => exact leaves_bind_all_near fun _ => (by simp : st.attempts.length ≤ st.attempts.length + 0)
  | attempt n P msg =>
    simp only [parties]
    split
    · split
      · exact (by simp : st.attempts.length ≤ st.attempts.length + 1)
      · refine leaves_bind_all_near fun mu => leaves_bind_all_near fun x => ?_
        obtain ⟨X, P', ⟨⟨v, rel⟩, σ⟩, stops⟩ := x
        exact (by simp : (st.attempts ++ [(⟨n, msg, X, P', v, rel, σ, stops⟩ : AttemptRec)]).length ≤ st.attempts.length + 1)
    · exact (by simp : st.attempts.length ≤ st.attempts.length + 1)
  | reveal a =>
    simp only [parties]
    split
    · split
      · split
        · exact (by simp : st.attempts.length ≤ st.attempts.length + 0)
        · exact (by simp : st.attempts.length ≤ st.attempts.length + 0)
      · exact (by simp : st.attempts.length ≤ st.attempts.length + 0)
    · exact (by simp : st.attempts.length ≤ st.attempts.length + 0)

/-- A forger that starts at most `N` attempts ends every run with at most `N` of them. -/
theorem run_length (H : Bytes → Out) (pk : PK) (ans : Ans) (p : Run) (N : ℕ)
    (hp : p.Calls (Sum.elim (fun _ => false) Ask.isAttempt) N) :
    ∀ r ∈ (lawWith (host H pk ans) p State.empty).support, r.2.attempts.length ≤ N := by
  intro r hr
  have := lawWith_grows (μ := fun st : State => (st.attempts.length : ℕ∞)) (k := 1)
    (o := Sum.elim (fun _ => false) Ask.isAttempt) (fun x s r hr => by
      have := law_support_leaves (parties_len H pk ans x s) r hr
      simp only [one_mul]
      exact_mod_cast this) (Prog.Calls.law hp) State.empty r hr
  simp only [State.empty, List.length_nil, Nat.cast_zero, zero_add, one_mul] at this
  exact_mod_cast this

/-! ## The two games as means over runs -/
theorem strong_eq (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) (B : Forger (.plain H expandA)) :
    law (detachedStrong (.plain H expandA) N B) True = mean (law (World.plain H expandA).matrix) fun a =>
      mean Stock.key fun s => mean (lawWith (host H (PK.of a (image a.2 s)) (detachedAnswer (.plain H expandA) N a.2 s))
        (B (a, image a.2 s)) State.empty) fun r => wins H (PK.of a (image a.2 s)) true r.1 r.2 := by
  unfold detachedStrong
  refine (law_true_bind _ _).trans (mean_congr _ fun a _ => (law_true_sample _ _).trans (mean_congr _ fun s _ => ?_))
  exact play_eq H expandA true B a s _

theorem far_eq (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) (B : Forger (.plain H expandA)) :
    law (detachedFar (.plain H expandA) N B) True = mean (law (World.plain H expandA).matrix) fun a =>
      mean Stock.key fun s => mean (lawWith (host H (PK.of a (image a.2 s)) (detachedAnswer (.plain H expandA) N a.2 s))
        (B (a, image a.2 s)) State.empty) fun r => mean (law (farFin H (PK.of a (image a.2 s)) a.2 r)) ind := by
  unfold detachedFar
  refine (law_true_bind _ _).trans (mean_congr _ fun a _ => (law_true_sample _ _).trans (mean_congr _ fun s _ => ?_))
  refine (mean_ind_true _).symm.trans ((runOf_law H expandA B a s _ _ ind).trans (mean_congr _ fun r _ => ?_))
  obtain ⟨⟨m, σ⟩, st⟩ := r
  rfl

theorem mean_le_add_sum {α : Type} {p : PMF α} {f g : α → ℝ≥0∞} {h : ℕ → α → ℝ≥0∞} {N : ℕ}
    (hpt : ∀ a ∈ p.support, f a ≤ g a + ∑ τ ∈ range N, h τ a) :
    mean p f ≤ mean p g + ∑ τ ∈ range N, mean p (h τ) :=
  (mean_mono _ hpt).trans_eq (by rw [mean_add, mean_sum])

theorem nearMass_le_one (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) (B : Forger (.plain H expandA)) (τ : ℕ) :
    nearMass H expandA N B τ ≤ 1 :=
  mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => nearLast_le_one _ _ _ _

/-- **The union bound.** -/
theorem strong_le_far (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) (B : Forger (.plain H expandA))
    (hN : Starts _ B N) :
    (World.plain H expandA).Pr (detachedStrong (.plain H expandA) N B) ≤
      (World.plain H expandA).Pr (detachedFar (.plain H expandA) N B) + ∑ τ ∈ range N, (nearMass H expandA N B τ).toReal := by
  have key : law (detachedStrong (.plain H expandA) N B) True ≤
      law (detachedFar (.plain H expandA) N B) True + ∑ τ ∈ range N, nearMass H expandA N B τ := by
    rw [strong_eq, far_eq]
    unfold nearMass
    refine mean_le_add_sum fun a _ => mean_le_add_sum fun s _ => mean_le_add_sum fun r hr => ?_
    exact wins_le_far H _ a.2 N r.1 r.2 (run_length H _ _ _ N (hN _) r hr)
  have hf : law (detachedFar (.plain H expandA) N B) True ≠ ⊤ := PMF.apply_ne_top _ _
  have hm : ∀ τ ∈ range N, nearMass H expandA N B τ ≠ ⊤ := fun τ _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (nearMass_le_one H expandA N B τ)
  have := toReal_le_add hf (ENNReal.sum_ne_top.2 hm) key
  rw [ENNReal.toReal_sum hm] at this
  exact this
end Nunatak
