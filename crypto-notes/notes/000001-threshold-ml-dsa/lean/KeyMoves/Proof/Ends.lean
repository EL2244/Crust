import KeyMoves.Proof.Keyed

/-! # Complements, and programs that go on after the environment -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
open scoped ENNReal
variable {T : Sorts} {α β σ : Type}

theorem chance_not {X : Type} (p : PMF X) (W : X → Prop) : chance p (fun x => ¬ W x) = 1 - chance p W := by
  have e : mean p (fun x => ind (W x)) + mean p (fun x => ind (¬ W x)) = 1 := by
    rw [← mean_add, ← mean_const p 1]
    exact congrArg _ (funext fun x => by by_cases h : W x <;> simp [ind, h])
  have fin (P : X → Prop) : mean p (fun x => ind (P x)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => ind_le_one _)
  have := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_add (fin _) (fin _), ENNReal.toReal_one] at this
  rw [chance_eq_mean, chance_eq_mean]; linarith
/-- The draws of an environment can be fixed so that an event after the course does not become less likely. -/
theorem fix_draws_then (h : Act T → σ → Tab T (Reply T × σ)) (s : σ) (f : α × σ → Tab T β) (W : β → Prop) (A : Environment T α) :
    ∃ A' : Environment T α, NoDraw A' ∧ (∀ m q, Law.Calls m A q → Law.Calls m A' q) ∧
      chance (lazy (fun _ => unif (Val T)) (A.serve h s >>= f) fun _ => none) W ≤
        chance (lazy (fun _ => unif (Val T)) (A'.serve h s >>= f) fun _ => none) W := by
  let g := (Env.random fun _ : Pos T => unif (Val T)).answer
  let φ (r : α × σ × (Pos T → Option (Val T))) := mean (lawWith g (f (r.1, r.2.1)) r.2.2) fun b => ind (W b.1)
  have hφ (r) : φ r ≤ 1 := mean_le_one _ fun _ => ind_le_one _
  have one {X : Type} (p : PMF X) : ∑' x, p x ≠ ⊤ := by rw [p.tsum_coe]; exact ENNReal.one_ne_top
  have key (A : Environment T α) : chance (lazy (fun _ => unif (Val T)) (A.serve h s >>= f) fun _ => none) W =
      (worth (under g h) φ (PMF.pure (s, fun _ => none)) A).toReal := by
    rw [chance_eq_mean, lazy_eq_lawWith, mean_map]
    exact congrArg _ ((mean_lawWith_seq ..).trans ((mean_lawWith_serve _ h A s _ _).trans (mean_pure _ fun z => mean (lawWith _ A z) _).symm))
  obtain ⟨A', h1, h2, h3⟩ := fix_worth (under g h) φ (PMF.pure (s, fun _ => none)) (under g h) (fun _ => 0) hφ (fun _ => zero_le_one) A
    (PMF.pure (s, fun _ => none)) (one _) (one _)
  refine ⟨A', h1, h2, ?_⟩
  have zero (A : Environment T α) : worth (under g h) (fun _ => 0) (PMF.pure (s, fun _ => none)) A = 0 := by simp [worth]
  rw [zero, zero, add_zero, add_zero] at h3
  rw [key, key]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top (one _) (worth_le _ _ _ hφ _)) h3

end KeyMoves
