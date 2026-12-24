import Ogive.Proof.Plan.PairsSteps
/-! # Two pairs: calls on names under the books, on one oracle -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Finset Function Common Common.Hop
open scoped ENNReal
variable {slots : Bool} {Γ : Setting} {α : Type} (A : Mat) (s : Pair)
theorem noDraw_forM {Q ι : Type} {R : Q → Type} {l : List ι} {f : ι → Prog Q R Unit} (h : ∀ i, NoDraw (f i)) : NoDraw (l.forM f) := by
  induction l with
  | nil => trivial
  | cons i l ih => exact noDraw_bind (h i) fun _ => ih
theorem noDraw_use₀ (l : List (Hd slots Γ)) : NoDraw (use A s l) := noDraw_forM fun _ => by split_ifs <;> exact noDraw_call _
theorem noDraw_route₀ (x : Op slots Γ) : NoDraw (route A s x) := by
  cases x with
  | make h => exact noDraw_use₀ ..
  | get h | once h | look h | test h => exact noDraw_bind (noDraw_use₀ ..) fun _ => noDraw_call _
  | check | mark => trivial
  | _ => exact noDraw_call _
variable {A s} (G : (terms slots Γ A s).Table)
/-- The values of handles on the oracle of the table. -/
abbrev early : Vals slots Γ := Terms.val₀ (𝒯 := terms slots Γ A s) G.pub
theorem solves_early : Solves G.pub (early G) := Terms.val₀_eq (𝒯 := terms slots Γ A s) G.pub
theorem runs_route (x : Op slots Γ) (τ : (terms slots Γ A s).State) :
    (Terms.runs false G (route A s x) τ).1 = answers A s G.pub (early G) x := by
  have one (x : (terms slots Γ A s).Call) τ : (Terms.runs false G (Common.call x) τ).1 = Terms.answer G.pub (early G) (fun _ => none) x := by
    rw [Terms.runs_call, Terms.step, Terms.val_false]; rfl
  have two (p : Boxed slots Γ A s Unit) (x : (terms slots Γ A s).Call) :
      (Terms.runs false G (p >>= fun _ => Common.call x) τ).1 = Terms.answer G.pub (early G) (fun _ => none) x := by rw [Terms.runs_bind, one]
  cases x with
  | pub z => exact one (.ask z) τ
  | get h | once h => exact two _ (.get h)
  | look b => exact two _ (.look b)
  | test b => exact two _ (.test b)
  | _ => rfl
abbrev Books' (slots : Bool) (Γ : Setting) (A : Mat) (s : Pair) := Trace slots Γ × (terms slots Γ A s).State
/-- A call, with the trace and the books. -/
def kept (x : Op slots Γ) (k : Books' slots Γ A s) : PMF (x.Reply × Books' slots Γ A s) :=
  .pure (answers A s G.pub (early G) x, x :: k.1, (Terms.runs false G (route A s x) k.2).2)
theorem lawWith_kept (p : Below slots Γ α) (ℓ : Trace slots Γ) (τ : (terms slots Γ A s).State) :
    lawWith (Terms.steps false G) ((p.serve (fun x ℓ => (·, x :: ℓ) <$> Common.call x) ℓ).via (route A s)) τ =
      (lawWith (kept G) p (ℓ, τ)).map fun r => ((r.1, r.2.1), r.2.2) := by
  induction p using Prog.induction_do generalizing ℓ τ with
  | hp a => exact (PMF.pure_map (fun r : α × Books' slots Γ A s => ((r.1, r.2.1), r.2.2)) (a, ℓ, τ)).symm
  | hs β l k ih => exact (congrArg l.bind (funext fun b => ih b ℓ τ)).trans (PMF.map_bind ..).symm
  | hc x k ih =>
    rw [serve_seq, serve_call, bind_map_left, Common.via_bind, Common.via_call]
    refine (lawWith_bind _ _ τ).trans ?_
    rw [Terms.lawWith_steps false G (noDraw_route₀ A s x), PMF.pure_bind, ih, runs_route]
    exact congrArg _ (PMF.pure_bind (answers A s G.pub (early G) x, x :: ℓ, (Terms.runs false G (route A s x) τ).2) fun r : x.Reply × Books' slots Γ A s => lawWith (kept G) (k r.1) r.2).symm
variable {G} {Book : Trace slots Γ → (terms slots Γ A s).State → Prop}
  (step : ∀ ℓ τ x, Book ℓ τ → (¬ τ.hit → Lawful ℓ G.pub x) → Book (x :: ℓ) (Terms.runs false G (route A s x) τ).2)
include step
/-- After a hit the books stand, whatever the calls are. -/
theorem won_run (p : Below slots Γ α) {k : Books' slots Γ A s} (h : Book k.1 k.2 ∧ k.2.hit) :
    ∀ r ∈ (lawWith (kept G) p k).support, Book r.2.1 r.2.2 ∧ r.2.2.hit :=
  lawWith_inv (Inv := fun k : Books' slots Γ A s => Book k.1 k.2 ∧ k.2.hit) (fun x k i r m => by
    rw [kept, PMF.mem_support_pure_iff] at m; subst m
    exact ⟨step _ _ x i.1 fun n => (n i.2).elim, (Terms.later_runs G _ _).hit i.2⟩) p h
theorem safe_boxed (clean : ∀ ℓ τ, Book ℓ τ → τ.hit ∨ Clean ℓ G.pub (early G)) {p : Below slots Γ α} {k : Books' slots Γ A s} {P : α → Trace slots Γ → Prop}
    (h : Safe A s G.pub (early G) p k.1 P) (b : Book k.1 k.2) : ∀ r ∈ (lawWith (kept G) p k).support, Book r.2.1 r.2.2 ∧ (r.2.2.hit ∨ P r.1 r.2.1) := by
  induction p generalizing k with
  | ret a => intro r m; rw [mem_lawWith_pure.1 m]; exact ⟨b, .inr h⟩
  | draw q f ih => intro r m; obtain ⟨y, hy, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m; exact ih y (h y hy) b r m
  | ask x f ih =>
    intro r m
    obtain ⟨y, hy, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
    rw [kept, PMF.mem_support_pure_iff] at hy; subst hy
    have b' := step _ _ x b fun _ => h.1
    rcases clean _ _ b' with w | c
    · exact (won_run step _ (k := (_, _)) ⟨b', w⟩ r m).imp_right .inl
    · exact ih _ (k := (_, _)) (h.2 c) b' r m
end Ogive.Pairs.Sym
