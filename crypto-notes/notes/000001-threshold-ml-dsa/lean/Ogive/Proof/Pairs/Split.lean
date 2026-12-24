import Ogive.Proof.Plan.PairsSteps
import Ogive.Proof.Shared.MarksSteps
/-! # Two pairs: the mean over the matrix and the piece -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Finset Function Common Common.Hop
open scoped ENNReal
section
variable {Z Q α β σ τ I X : Type} {V : Z → Type} {R : Q → Type} (ν : (z : Z) → PMF (V z))
theorem lazy_leaves {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) (T : Tab V) {a : α} (n : ¬ P a) : lazy ν p T a = 0 := by
  induction p generalizing T with
  | ret b => simp only [lazy, PMF.pure_apply]; exact if_neg fun e : a = b => n (e ▸ h)
  | draw q k ih => simp only [lazy, PMF.bind_apply, ih _ (h _), mul_zero, tsum_zero]
  | ask z k ih =>
    simp only [lazy]; split
    · exact ih _ (h _) T
    · simp only [PMF.bind_apply, ih _ (h _), mul_zero, tsum_zero]
theorem leaves_serve {Inv : σ → Prop} {h : (x : Q) → σ → Prog Z V (R x × σ)} (k : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (p : Prog Q R α)
    {s : σ} (i : Inv s) : Leaves (fun r => Inv r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact i
  | draw q f ih => exact fun b => ih b i
  | ask x f ih => exact leaves_bind (k x s i) fun r m => ih r.1 m
theorem avg_le_add {p : PMF α} {F F' : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a, F a ≤ c + F' a) : avg p F ≤ c + avg p F' := by
  refine (avg_le_avg fun a _ => h a).trans_eq ?_
  simp only [avg, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
/-- A game that draws two values first and keeps them is a mean of games. -/
theorem chance_mean (p : PMF I) (q : PMF X) (s₀ : σ) (h : I → X → (x : Q) → σ → Prog Z V (R x × σ)) (l : I → X → α → σ → Prog Z V Bool)
    (h' : (x : Q) → I × X × σ → Prog Z V (R x × I × X × σ)) (l' : α → I × X × σ → Prog Z V Bool)
    (e : ∀ x a y s, h' x (a, y, s) = (fun r => (r.1, a, y, r.2)) <$> h a y x s) (e' : ∀ o a y s, l' o (a, y, s) = l a y o s) (A : I → Prog Q R α) :
    .ofReal ((Game.on ν (do let a ← sample p; let x ← sample q; pure (a, a, x, s₀)) h' l').chance A) =
      avg p fun a => avg q fun y => .ofReal ((Game.on ν (pure ((), s₀)) (h a y) (l a y)).chance fun _ => A a) := by
  simp only [chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  refine (bind_true _ _).trans (congrArg _ (funext fun a => (bind_true _ _).trans (congrArg _ (funext fun y => ?_))))
  refine congrArg (fun t => lazy ν t (fun _ => none) true) ?_
  show (A a).serve h' (a, y, s₀) >>= (fun r => l' r.1 r.2) = (A a).serve (h a y) s₀ >>= fun r => l a y r.1 r.2
  rw [← serve_abs (fun s => (a, y, s)) (fun x s => (e x a y s).symm), bind_map_left]
  simp only [e']
end
variable {slots : Bool} {Γ : Setting}
theorem keyless (a : Rho × Mat) (x : Ora slots Γ ⊕ Move slots Γ) (σ : Pairs.State slots Γ) (h : σ.key = none) :
    Leaves (fun r => r.2.key = none) (reply₀ a none x σ) := by
  have at' {α : Type} {σ : Pairs.State slots Γ} (h : σ.key = none) i (step : Pairs.Keeper slots Γ → Pairs.Code slots Γ (α × Pairs.Keeper slots Γ)) :
      Leaves (fun r => r.2.key = none) (σ.at i step) := leaves_map _ fun _ => h
  rcases x with z | m
  · exact leaves_map _ fun _ => h
  cases m with
  | deal rest => simp only [reply₀, Pairs.answer]; split_ifs; exacts [h, rfl]
  | toss i S J => simp only [reply₀, Pairs.answer, Pairs.toss, h, Option.isSome_none, Bool.false_eq_true, false_and, dite_false]; exact h
  | keep n r => exact Post.elim (L := .prog) h fun _ _ => leaves_map _ fun _ => h
  | commit i pid b K => exact leaves_map _ fun _ => h
  | «open» i pid b K cm sum link =>
    refine Post.ite (L := .prog) (fun _ => Post.prog.map (Post.prog.mono (at' h _ _) fun r e => ?_)) fun _ => h
    dsimp only; split_ifs <;> exact e
  | take i pid b K sd => exact leaves_map _ fun _ => h
  | list i r => simp only [reply₀, Pairs.answer, h]; exact h
  | flags i d₁ start n coin => simp only [reply₀, Pairs.answer, h]; exact h
  | «call» i d₁ n value => simp only [reply₀, Pairs.answer, h]; exact h
theorem gameAt_none (a : Rho × Mat) (B : Foe slots Γ) : (gameAt a none).chance (fun _ => B) = 0 := by
  rw [gameAt, chance_on, lazy_leaves (P := (· = false)) (a := true) _ _ _ (by simp), ENNReal.toReal_zero]
  refine leaves_bind (p := B.serve (reply₀ a none) .start) (leaves_serve (Inv := fun σ : Pairs.State slots Γ => σ.key = none) (keyless a) B rfl) fun r e => ?_
  simp only [verdict₀, e]; rfl
theorem split : Split := by
  intro slots Γ 𝒜 ε pos h
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg pos (chance_nonneg _ _)), ENNReal.ofReal_add pos (chance_nonneg _ _)]
  rw [game, chance_mean _ _ _ _ reply₀ (fun a _ => verdict₀ a) _ _ (fun x a y s => by
    rcases x with z | m
    · simp only [reply₀, Functor.map_map]
    · rfl) (fun _ _ _ _ => rfl)]
  rw [Core.game, chance_mean _ _ _ _ (fun a s => Core.answer (sampled slots Γ) a.2 (s.getD 0))
    (fun a s o σ => match s, σ.key with
      | some s, some r => (· && decide ((model slots Γ).check r s)) <$> Core.forged Common.call (.of a (Core.vector a.2 s r)) σ.placed o
      | _, _ => pure false) _ _ (fun _ _ _ _ => rfl) (fun _ _ y s => by cases y <;> cases e : s.key <;> simp only [e])]
  refine avg_le_add fun a => avg_le_add fun x => ?_
  cases x with
  | none => exact (congrArg _ (gameAt_none a (𝒜 a))).trans_le (by simp)
  | some s =>
    rw [← ENNReal.ofReal_add pos (chance_nonneg _ _)]
    refine ENNReal.ofReal_le_ofReal ((h a s).trans_eq (congrArg (ε + ·) (congrArg (Game.chance · _) ?_)))
    unfold coreAt; congr 1; funext o σ; cases σ.key <;> rfl
end Ogive.Pairs.Sym
