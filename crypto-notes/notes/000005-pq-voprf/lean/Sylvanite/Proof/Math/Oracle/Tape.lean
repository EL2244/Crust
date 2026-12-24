import Sylvanite.Spec.Math.Oracle.Tape
import Sylvanite.Proof.Math.Oracle.Eager
/-! A finite family of random-oracle answers may be sampled in advance. -/
open ENNReal
namespace Sylvanite
variable {Q I α : Type} {R : Q → Type} [DecidableEq Q]

/-- A uniform table is a uniform entry written into a uniform table. -/
theorem uniform_update {M : I → Type} [Fintype I] [DecidableEq I] [∀ i, Fintype (M i)]
    [∀ i, Nonempty (M i)] (i : I) (f : (∀ i, M i) → PMF α) :
    ((PMF.uniformOfFintype (M i)).bind fun v => (PMF.uniformOfFintype (∀ i, M i)).bind fun b =>
      f (Function.update b i v)) = (PMF.uniformOfFintype (∀ i, M i)).bind f := by
  have h := piPMF_update (fun j => PMF.uniformOfFintype (M j)) i
  rw [Privacy.piPMF_uniform] at h
  conv_rhs => rw [← h]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]

variable [Fintype I] [DecidableEq I] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem run_tape_aux (e : I → Q) (he : Function.Injective e)
    (tape : (∀ i, R (e i)) → ∀ q, Option (R q)) (h₁ : ∀ b i, tape b (e i) = some (b i))
    (h₂ : ∀ b q, (∀ i, e i ≠ q) → tape b q = none) (c : Comp Q R α) (L L' : Log Q R)
    (hL : ∀ q, (∀ i, e i ≠ q) → L.get q = L'.get q) :
    (c.run (ro (unif R)) L).map Prod.fst = (PMF.uniformOfFintype (∀ i, R (e i))).bind fun b =>
      (c.run (roTape (unif R) (tape fun i => (L.get (e i)).getD (b i))) L').map Prod.fst := by
  induction c generalizing L L' with
  | pure a => simp [PMF.pure_map]
  | sample p k ih =>
    simp only [Comp.run_sample, PMF.map_bind]
    rw [PMF.bind_comm]
    exact congrArg _ (funext fun b => ih b L L' hL)
  | query q k ih =>
    simp only [Comp.run_query, PMF.map_bind]
    by_cases hq : ∃ i, e i = q
    · obtain ⟨i, rfl⟩ := hq
      simp only [roTape, h₁, PMF.pure_bind]
      cases hg : L.get (e i) with
      | some r => rw [ro_of_some _ hg, PMF.pure_bind]; exact ih r L L' hL
      | none =>
        rw [ro_of_none _ hg, PMF.bind_map, ← uniform_update i]
        refine congrArg _ (funext fun v => ?_)
        simp only [Function.comp_def]
        rw [ih v _ L' fun q hq => (Log.get_cons_ne (hq i).symm _ _).trans (hL q hq)]
        refine congrArg _ (funext fun b => ?_)
        have : (fun j => (Log.get (⟨e i, v⟩ :: L) (e j)).getD (b j))
            = fun j => (L.get (e j)).getD (Function.update b i v j) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [hg]
          · rw [Log.get_cons_ne (he.ne hj), Function.update_of_ne hj]
        simp [this]
    · have hq' : ∀ i, e i ≠ q := fun i h => hq ⟨i, h⟩
      simp only [roTape, h₂ _ q hq']
      cases hg : L.get q with
      | some r =>
        rw [ro_of_some _ hg, ro_of_some _ ((hL q hq').symm.trans hg)]
        simp only [PMF.pure_bind]; exact ih r L L' hL
      | none =>
        rw [ro_of_none _ hg, ro_of_none _ ((hL q hq').symm.trans hg)]
        simp only [PMF.bind_map, Function.comp_def]
        rw [PMF.bind_comm]
        refine congrArg _ (funext fun v => ?_)
        rw [ih v _ (⟨q, v⟩ :: L') fun q' hq'' => ?_]
        · simp only [Log.get_cons_ne (hq' _)]
        · by_cases h : q' = q
          · subst h; simp
          · rw [Log.get_cons_ne h, Log.get_cons_ne h, hL q' hq'']

/-- If the table has no entry among the queries `e i`, their answers may come from a uniform tape. -/
theorem run_tape (e : I → Q) (he : Function.Injective e)
    (tape : (∀ i, R (e i)) → ∀ q, Option (R q)) (h₁ : ∀ b i, tape b (e i) = some (b i))
    (h₂ : ∀ b q, (∀ i, e i ≠ q) → tape b q = none) (c : Comp Q R α) (L : Log Q R)
    (hL : ∀ i, L.get (e i) = none) :
    (c.run (ro (unif R)) L).map Prod.fst = (PMF.uniformOfFintype (∀ i, R (e i))).bind fun b =>
      (c.run (roTape (unif R) (tape b)) L).map Prod.fst := by
  simpa [hL] using run_tape_aux e he tape h₁ h₂ c L L fun _ _ => rfl

end Sylvanite
