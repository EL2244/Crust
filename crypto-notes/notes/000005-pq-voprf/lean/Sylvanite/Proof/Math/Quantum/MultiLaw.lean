import Sylvanite.Proof.Math.Quantum.Multi
/-! The programs on lists: their laws and resources. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {Q₁ Q₂ Y β α τ : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {RY : Y → Type} {k : ℕ}
  {D₂ : Finset Q₂} {M : Reg Q₁} [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]
  [DecidableEq Q₁] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)]

/-- What each call costs, at any prices of the operations and weights of the calls `Y`. -/
def Price.multi (p : Price) (w : Y → ℕ) : MOp β R₁ R₂ M D₂ k ⊕ Y → ℕ
  | .inl (.act _) => p.act
  | .inl (.query _) => 2 * k * p.oracle + (2 * p.swap + p.ctrl)
  | .inl (.ap x) => p.ap x
  | .inl (.peek _) => p.read
  | .inl (.meas _) => p.meas
  | .inr y => w y

theorem cost_compileM (p : Price) (w : Y → ℕ) (x : MOp β R₁ R₂ M D₂ k ⊕ Y) (L) :
    (compileM (RY := RY) x L).Cost (Sum.elim p.op w) (p.multi w x) := by
  have ld : ∀ (m : Multi R₁ R₂ M D₂ k) l, (m.loads (β := β) (RY := RY) L l).Cost
      (Sum.elim p.op w) (l.length * p.oracle) := fun m l => by
    induction l with
    | nil => exact .pure _ _
    | cons j l ih =>
      exact ((cost_cop p w _).bind fun _ => ih).mono (by simp [Price.op, add_mul, add_comm])
  rcases x with (I | m | x | q | e) | y
  · exact (cost_cop p w _).map _
  · refine ((ld m _).bind fun _ => (cost_mixed p w _ L).bind fun _ => (ld m _).map _).mono ?_
    rw [Price.mixed, if_pos (show ∀ w, (Mixed.ofQuery m.fed).rgt w = none from fun _ => rfl)]
    simp [Price.multi]; nlinarith
  · exact cost_ap p w x L
  · exact (cost_ap p w (.ask q) L).map _
  · exact (cost_cop p w _).map _
  · exact (Cost.ask _).map _

theorem cost_simM (p : Price) (w : Y → ℕ) {c : MProg β R₁ R₂ M D₂ k Y RY α} {n}
    (h : c.Cost (p.multi w) n) (L) : (c.simE compileM L).Cost (Sum.elim p.op w) n :=
  Cost.simE (cost_compileM p w) h L

/-- Counts the superposition queries. -/
def wMulti : MOp β R₁ R₂ M D₂ k ⊕ Y → ℕ
  | .inl (.query _) => 1
  | _ => 0

theorem swaps_simM {c : MProg β R₁ R₂ M D₂ k Y RY α} {n} (h : c.Cost wMulti n) (L) :
    (c.simE compileM L).Cost swaps (2 * n) :=
  cost_swaps (cost_simM _ _ ((h.smul 2).mono_weight fun x => by
    rcases x with (_ | _ | (_ | _) | _ | _) | _ <;> simp [Price.multi, wMulti, Price.ap]) L)

variable {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] (κ₁ : M.D ↪ K₁) (κ₂ : D₂ ↪ K₂)

/-- Outer queries and calls of the program on one list: `2 k` queries for each query. -/
theorem cost_onList (a : ℕ) (w : Y → ℕ) {c : MProg β R₁ R₂ M D₂ k Y RY α} {n}
    (h : c.Cost ((Price.queries a).multi w) n) (m L) : (c.onList κ₁ m L).Cost (weight a w) n := by
  refine Cost.subst (w := Sum.elim (Price.queries a).op w) ?_ (cost_simM _ _ h L)
  rintro ((_ | _ | _ | _ | _ | _) | y)
  exacts [cost_perform _ _ _ _, cost_perform _ _ _ _, cost_perform _ _ _ _, Cost.ask _,
    cost_perform _ _ _ _, (cost_perform _ _ _ _).map _, Cost.ask _]

section
variable {hash : ∀ q, Comp Y RY (R₂ q)} {g : ∀ y, τ → PMF (RY y × τ)} {H : τ → ∀ q, R₂ q}

/-- With `n` superposition queries, a list of more than `2 n` entries suffices. -/
theorem ex_onList (hA : Answers D₂ hash g H) {c : MProg β R₁ R₂ M D₂ k Y RY α} {n m}
    (h : c.Cost wMulti n) (hm : 2 * n < m) (t) (f : α × Log Q₁ R₁ × τ → ℝ≥0∞) :
    Ex ((den hash (c.onList κ₁ m [])).run g t) (fun o => o.1.elim 0 fun a => f (a.1, a.2, o.2)) =
      wp (c.sim (krausM H g) ([], t)) (out f) (start R₁ M) := by
  rw [MProg.onList, den_runS (M := M.held R₂ D₂ k) hash g (swaps_simM h []) hm, ex_dense hA]
end

/-- The weight of the runs that end in `true`, on the function `H` and the answers `G`. -/
noncomputable def MProg.val (c : MProg β R₁ R₂ M D₂ k (Q₂ ⊕ Y) (SumR R₂ RY) Bool) (H : ∀ q, R₂ q)
    (G : ∀ y, RY y) : ℝ≥0∞ :=
  wp (c.sim (krausM (fun _ => H) fun y (u : Unit) => PMF.pure (joinH H G y, u)) ([], ()))
    (out fun o => if o.1 then 1 else 0) (start R₁ M)

/-- The program on the full inner database, for the outer oracle. -/
noncomputable def MProg.dense (c : MProg β R₁ R₂ M D₂ k (Q₂ ⊕ Y) (SumR R₂ RY) Bool) :=
  (fun o => o.any (·.1)) <$> CProg.run (c.simE compileM [])

theorem MProg.ex_dense (c : MProg β R₁ R₂ M D₂ k (Q₂ ⊕ Y) (SumR R₂ RY) Bool) (H G) :
    Ex ((flat G c.dense).eval H) (fun b => if b then 1 else 0) = c.val H G := by
  rw [eval_flat, ex_map, MProg.dense, den_map', run_map, ex_map, MProg.val,
    ← Quantum.ex_dense (hash := fun q => ask (R := SumR R₂ RY) (.inl q))
      (Answers.of fun q t => by simp [joinH])]
  refine ex_congr _ fun o _ => ?_
  rcases o with ⟨_ | ⟨_ | _, L⟩, u⟩ <;> simp

theorem MProg.eval_algo {c : MProg β R₁ R₂ M D₂ k (Q₂ ⊕ Y) (SumR R₂ RY) Bool} {n n₁ n₂}
    (h : c.Cost wMulti n) (h₁ : 2 * n < n₁) (h₂ : 2 * (2 * k * n) < n₂) (L) (G : ∀ y, RY y) :
    (c.algo κ₁ κ₂ n₁ n₂ L).den.eval G = Sylvanite.out (unif R₂) (flat G c.dense) L := by
  rw [MProg.algo, eval_freeS _ _ (n := 2 * k * n) ((cost_onList κ₁ 1 _
    ((h.smul (2 * k)).mono_weight fun x => by
      rcases x with (_ | _ | (_ | _) | _ | _) | _ <;>
        simp [Price.multi, wMulti, Price.ap, Price.queries]) _ _).map _) h₂, eval_lazily]
  refine out_congr_eval fun H => ?_
  rw [eval_flat, eval_flat, MProg.dense, den_map', den_map', run_map, run_map, MProg.onList,
    den_runS (M := M.held R₂ D₂ k) _ _ (swaps_simM h []) h₁]

end Sylvanite.Quantum
