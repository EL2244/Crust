import Shared.QueryTrees.Proof.Mean
import Common.Oracle
import Common.Dist
/-! # From randomized programs to oracle algorithms

A program of `Common.Prog` whose answers lie in a finite type is a distribution on deterministic oracle algorithms: draw
its coins ahead, one set for each sequence of answers. Against any host, the program and a tree from this distribution
give the same distribution of results, and each tree keeps the program's bounds on calls. So a bound for all trees is a
bound for all programs. -/
open scoped ENNReal Classical
namespace Shared.QueryTrees
open Common (Prog lawWith)
variable {I O α β σ : Type}

theorem Ex_eq_mean (μ : PMF α) (f : α → ℝ≥0∞) : Ex μ f = Common.mean μ f := rfl
theorem unif_eq (X : Type) [Fintype X] [Nonempty X] : unif X = Common.unif X := rfl

/-- An oracle algorithm as a program that draws nothing. -/
def Alg.toProg : Alg I O α → Prog I (fun _ => O) α
  | .ret a => .ret a
  | .ask i k => .ask i fun o => (k o).toProg

/-- The distribution on trees that a program makes when its coins are drawn ahead. -/
noncomputable def trees [Fintype O] : Prog I (fun _ => O) α → PMF (Alg I O α)
  | .ret a => .pure (.ret a)
  | .draw p k => p.bind fun b => trees (k b)
  | .ask i k => (indep fun o => trees (k o)).map (.ask i)

theorem Ex_lawWith_trees [Fintype O] (h : I → σ → PMF (O × σ)) (f : α × σ → ℝ≥0∞) :
    ∀ (p : Prog I (fun _ => O) α) (s : σ),
      Ex (lawWith (R := fun _ => O) h p s) f = Ex (trees p) fun A => Ex (lawWith (R := fun _ => O) h A.toProg s) f
  | .ret a, s => by simp [trees, Alg.toProg]
  | .draw p k, s => by
    simp only [lawWith, trees, Ex_bind]
    exact Ex_congr _ fun b => Ex_lawWith_trees h f (k b) s
  | .ask i k, s => by
    simp only [lawWith, trees, Ex_bind, Ex_map, Alg.toProg]
    rw [Ex_comm (indep _)]
    refine Ex_congr _ fun r => ?_
    rw [Ex_lawWith_trees h f (k r.1) r.2]
    exact (Ex_indep_coord (fun o => trees (k o)) r.1 fun A => Ex (lawWith (R := fun _ => O) h A.toProg r.2) f).symm

theorem mem_support_indep {ι : Type} [Fintype ι] {p : ι → PMF α} {x : ι → α} (h : x ∈ (indep p).support) (i : ι) :
    x i ∈ (p i).support := by
  rw [PMF.mem_support_iff, indep_apply] at h
  exact Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)

theorem bound_of_calls [Fintype O] (c : I → Bool) : ∀ (p : Prog I (fun _ => O) α) (n : ℕ), p.Calls c n →
    ∀ A ∈ (trees p).support, A.Bound (fun i => c i = true) n
  | .ret a, n, _, A, hA => by
    rw [trees, PMF.mem_support_pure_iff] at hA; subst hA; exact Alg.bound_ret _ _ _
  | .draw p k, n, h, A, hA => by
    rw [trees, PMF.mem_support_bind_iff] at hA
    obtain ⟨b, -, hA⟩ := hA
    exact bound_of_calls c (k b) n (h b) A hA
  | .ask i k, n, h, A, hA => by
    rw [trees, PMF.mem_support_map_iff] at hA
    obtain ⟨x, hx, rfl⟩ := hA
    obtain ⟨h1, h2⟩ := h
    refine Alg.bound_ask.2 ⟨fun hc => ?_, fun hc o => ?_⟩
    · simp only [hc, Bool.toNat_true] at h1 h2
      exact ⟨n - 1, by omega, fun o => bound_of_calls c (k o) _ (h2 o) _ (mem_support_indep hx o)⟩
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.toNat_false, Nat.sub_zero] at h2
      exact bound_of_calls c (k o) _ (h2 o) _ (mem_support_indep hx o)

theorem calls_toProg (c : I → Bool) : ∀ (A : Alg I O α) (n : ℕ), A.Bound (fun i => c i = true) n → A.toProg.Calls c n
  | .ret _, _, _ => trivial
  | .ask i k, n, h => by
    rw [Alg.bound_ask] at h
    cases hc : c i with
    | true =>
      obtain ⟨m, rfl, hk⟩ := h.1 hc
      exact ⟨by simp [hc], fun o => by simpa [hc] using calls_toProg c (k o) m (hk o)⟩
    | false => exact ⟨by simp [hc], fun o => by simpa [hc] using calls_toProg c (k o) n (h.2 (by simp [hc]) o)⟩

/-- Against a host that draws nothing, a tree's result is the one of `runWith`. -/
theorem Ex_lawWith_pure (h : σ → I → O × σ) (f : α → ℝ≥0∞) : ∀ (A : Alg I O α) (s : σ),
    Ex (lawWith (R := fun _ => O) (fun i s => PMF.pure (h s i)) A.toProg s) (fun r => f r.1) = f (runWith h A s)
  | .ret a, s => by simp [lawWith, Alg.toProg, runWith]
  | .ask i k, s => by
    simp only [lawWith, Alg.toProg, runWith, PMF.pure_bind]
    exact Ex_lawWith_pure h f _ _

/-- The tree that ends with the truth value of a proposition. -/
noncomputable def Alg.decided (A : Alg I O Prop) : Alg I O Bool := A.bind fun p => .ret (decide p)

theorem runWith_decided (h : σ → I → O × σ) : ∀ (A : Alg I O Prop) (s : σ),
    (runWith h A.decided s = true) = runWith h A s
  | .ret a, s => by simp [Alg.decided, Alg.bind, runWith]
  | .ask i k, s => runWith_decided h (k _) _

theorem bound_decided {c : I → Prop} {A : Alg I O Prop} {n : ℕ} (h : A.Bound c n) : A.decided.Bound c n :=
  Alg.Bound.bind (m := 0) (fun _ => Alg.bound_ret _ _ _) h

theorem Ex_ind_true (μ : PMF Prop) : Ex μ ind = μ True := by
  rw [Ex, tsum_eq_single True fun p hp => ?_, ind_true, mul_one]
  rw [ind_of_not fun h => hp (eq_true h), mul_zero]

/-- The probability of a game, as a mean over the host's first state and over the trees of the program. -/
theorem law_eq_trees [Fintype O] (E : Common.Env I fun _ => O) (p : Prog I (fun _ => O) Prop) :
    E.law p True = Ex (trees p) fun A => E.law A.toProg True := by
  simp only [← Ex_ind_true, Common.Env.law, Ex_bind, Ex_map]
  rw [Ex_comm (trees p)]
  exact Ex_congr _ fun s => Ex_lawWith_trees E.answer (fun r => ind r.1) p s

/-- Two one-sided bounds for every tree give a bound on the gap for the program. -/
theorem abs_Pr_sub_le [Fintype O] (E E' : Common.Env I fun _ => O) (p : Prog I (fun _ => O) Prop) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ A ∈ (trees p).support, E.law A.toProg True ≤ E'.law A.toProg True + ENNReal.ofReal ε ∧
      E'.law A.toProg True ≤ E.law A.toProg True + ENNReal.ofReal ε) : |E.Pr p - E'.Pr p| ≤ ε := by
  have key : ∀ F F' : Common.Env I fun _ => O,
      (∀ A ∈ (trees p).support, F.law A.toProg True ≤ F'.law A.toProg True + ENNReal.ofReal ε) → F.Pr p ≤ F'.Pr p + ε := by
    intro F F' hF
    have : F.law p True ≤ F'.law p True + ENNReal.ofReal ε := by
      rw [law_eq_trees F, law_eq_trees F']
      refine (Ex_mono_supp _ hF).trans (le_of_eq ?_)
      rw [Ex_add, Ex_const]
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) this
    rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at h1
  have a := key E E' fun A hA => (h A hA).1
  have b := key E' E fun A hA => (h A hA).2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

end Shared.QueryTrees
