import Graupel.Keygen.Quantum.Proof.Late.SimBase
/-! # The tables of G, filled as they are read, are the private functions -/
noncomputable section
namespace Graupel.Keygen.Quantum.Late
open Classical Finset Function Common Common.Threshold Whole Links
open scoped ENNReal
variable {Λ : Tools} {N : ℕ} {C : Finset Party} {v : Links.Early}

/-- The store on the table U of the private functions. -/
def filled (m : Mid Λ) (U : Tab Cell.Ans) (L : Prop) : Mid Λ := fit m (fun x => U (.print x)) (fun x => U (.pad x)) (fun x => U (.base x)) L
section
variable (U : Tab Cell.Ans) (x : Pt)
theorem ro_cell {Y : Type} [Fintype Y] [Nonempty Y] (U' : Pt → Option Y) (μ : PMF (Y × Tab Cell.Ans))
    (get : Tab Cell.Ans → Pt → Option Y) (old : ∀ y, U' x = some y → μ = .pure (y, U)) (g : get U = U')
    (put : Y → Tab Cell.Ans) (new : U' x = none → μ = (unif Y).map fun y => (y, put y)) (p : ∀ y, get (put y) = update U' x (some y)) :
    μ.map (fun r => (r.1, get r.2)) = ro (fun _ => unif Y) x U' := by
  rcases h : U' x with _ | y
  · rw [new h, ro_none _ h, PMF.map_comp]; exact congrArg (PMF.map · _) (funext fun y => Prod.ext rfl ((p y).trans (by congr!)))
  · rw [old y h, ro_some _ h, PMF.pure_map, g]
theorem ro_print : (ro Cell.law (.print x) U).map (fun r => (r.1, fun y => r.2 (.print y))) = ro (fun _ => unif Digest) x fun y => U (.print y) :=
  ro_cell U x _ _ (fun U y => U (.print y)) (fun _ h => ro_some _ h) rfl _ (fun h => ro_none _ h) fun _ =>
    funext fun y => by by_cases e : y = x; exacts [by subst e; simp, by simp [update_of_ne e, update_of_ne fun c => e (Cell.print.inj c)]]
theorem ro_pad : (ro Cell.law (.pad x) U).map (fun r => (r.1, fun y => r.2 (.pad y))) = ro (fun _ => unif MoulinUnaided.Bits) x fun y => U (.pad y) :=
  ro_cell U x _ _ (fun U y => U (.pad y)) (fun _ h => ro_some _ h) rfl _ (fun h => ro_none _ h) fun _ =>
    funext fun y => by by_cases e : y = x; exacts [by subst e; simp, by simp [update_of_ne e, update_of_ne fun c => e (Cell.pad.inj c)]]
end
theorem other {c c' : Cell} {U : Tab Cell.Ans} {r} (hr : r ∈ (ro Cell.law c U).support) (n : c' ≠ c) : r.2 c' = U c' := ro_other hr n
theorem cells_step (x) (o : Answers) (m : Mid Λ) (U L) :
    Exact (fun r r' => r.1 = r'.1 ∧ r.2 = (r'.2.1.1, filled r'.2.1.2 r'.2.2 r.2.2.lost))
      (lower N C v x (o, filled m U L)) (under (ro Cell.law) (celled N C v) x ((o, m), U)) := by
  by_cases hx : Silent C x
  · rw [under, celled_silent hx, lawWith_sample, filled, lower_fit hx, PMF.map_comp]
    exact .same_map fun r _ => ⟨rfl, rfl⟩
  rcases x with z | x
  · exact (hx trivial).elim
  cases x
  case G x =>
    simp only [lower, both, Mid.answer, Mid.tables_eq, Tables.law_hash, under, celled, look, lawWith_map, PMF.map_comp]
    split_ifs with c
    · change Exact _ (PMF.map _ ((ro _ x fun y => U (.print y)).bind fun a => (ro _ (x.1, x.2.1, a.1) fun y => U (.pad y)).map _))
        (PMF.map _ ((ro Cell.law (.print x) U).bind fun a => (ro Cell.law (.pad (x.1, x.2.1, a.1)) a.2).bind _))
      rw [← ro_print, PMF.bind_map, PMF.map_bind, PMF.map_bind]
      refine .same fun a ha => ?_
      have e : (fun y => U (.pad y)) = fun y => a.2 (.pad y) := funext fun y => (other ha (by nofun)).symm
      dsimp only [comp]
      rw [e, ← ro_pad, PMF.map_comp, PMF.map_comp, PMF.map_bind, ← PMF.bind_pure_comp]
      refine .same fun b hb => ?_
      simp only [comp, lawWith, PMF.pure_map]
      refine .pure ⟨rfl, Prod.ext rfl ?_⟩
      have e₁ : (fun y => b.2 (.print y)) = fun y => a.2 (.print y) := funext fun y => other hb (by nofun)
      have e₂ : (fun y => b.2 (.base y)) = fun y => U (.base y) := funext fun y => (other hb (by nofun)).trans (other ha (by nofun))
      simp only [filled, fit, e₁, congrFun e₂]
    · rcases w : m.t.com x with _ | y
      · rcases u : U (.base x) with _ | y
        · rw [ro_none _ (show (filled m U L).t.com x = none by simp [filled, fit, w, u]), PMF.map_comp]
          simp only [Option.elim, lawWith_call, ro_none _ u, PMF.map_comp]
          refine .same_map fun y _ => ⟨rfl, Prod.ext rfl ?_⟩
          simp only [filled, fit, comp]
          congr 2 <;> funext z
          · by_cases e : z = x
            · subst e; simp [w]
            · simp [e]
          all_goals exact (update_of_ne (by nofun) ..).symm
        · rw [ro_some _ (show (filled m U L).t.com x = some y by simp [filled, fit, w, u]), PMF.pure_map]
          simp only [Option.elim, lawWith_call, ro_some _ u, PMF.pure_map]
          exact .pure ⟨rfl, rfl⟩
      · rw [ro_some _ (show (filled m U L).t.com x = some y by simp [filled, fit, w]), PMF.pure_map]
        simp only [Option.elim, lawWith_pure, PMF.pure_map]
        exact .pure ⟨rfl, rfl⟩
  case test i j e h y =>
    cases e <;> try exact (hx trivial).elim
    rename_i c
    have hj : j ∈ C := not_not.1 hx
    simp only [lower, both, Mid.answer, Mid.tables_eq, Tables.law_test, under, celled, if_pos hj, PMF.map_comp]
    change Exact _ (PMF.map _ (ro _ _ fun y => U (.pad y))) (PMF.map _ ((ro Cell.law (.pad _) U).bind _))
    rw [← ro_pad, PMF.map_comp, PMF.map_bind, ← PMF.bind_pure_comp]
    refine .same fun b hb => ?_
    simp only [comp, lawWith, PMF.pure_map]
    refine .pure ⟨rfl, Prod.ext rfl ?_⟩
    have e₁ : (fun y => b.2 (.print y)) = fun y => U (.print y) := funext fun y => other hb (by nofun)
    have e₂ : (fun y => b.2 (.base y)) = fun y => U (.base y) := funext fun y => other hb (by nofun)
    simp only [filled, fit, e₁, congrFun e₂]
  all_goals exact (hx trivial).elim
theorem lastOpen_le (Z : Steps Λ Prop) : lastOpen N C v Z ≤
    mean (lazy Cell.law (Z.serve (celled N C v) (fun _ => none, .init v)) fun _ => none) fun r => ind r.1 := by
  have := Exact.run (h := lower N C v) (h' := under (ro Cell.law) (celled N C v)) (Bad := fun _ => False)
    (Inv := fun s t => s = (t.1.1, filled t.1.2 t.2 s.2.lost)) (fun _ _ => False.elim)
    (by rintro x s ⟨⟨o, m⟩, U⟩ e; rw [e]; exact (cells_step x o m U _).mono (fun _ _ => .inr) le_rfl le_rfl) Z
    (s := (fun _ => none, .init v)) (t := ((fun _ => none, .init v), fun _ => none)) rfl
  rw [lazy_eq_lawWith, mean_map]
  refine .trans ?_ (mean_lawWith_serve (ro Cell.law) _ _ _ _ _).ge
  refine (this _ _ (fun _ => ind_le_one _) ?_).trans (by rw [one_mul, add_zero])
  rintro a b (f | ⟨e, -⟩)
  exacts [f.elim, (congrArg ind e).le]
end Graupel.Keygen.Quantum.Late
