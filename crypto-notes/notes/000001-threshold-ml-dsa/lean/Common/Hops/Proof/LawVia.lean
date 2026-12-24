import Common.Hops.Statement.Layers
import Common.OracleGames.Proof.NestLaw
/-! # Basic laws of programs: via, raise and lower, fixed oracles and means -/
noncomputable section
namespace Common.Hop
open Classical Function
open scoped ENNReal
variable {Q Q' Z α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem via_bind (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (f : α → Prog Q R β) :
    (p >>= f).via h = p.via h >>= fun a => (f a).via h := by
  show (p.bind f).via h = (p.via h).bind fun a => (f a).via h
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (congrArg _ (funext ih)).trans (Law.bind_assoc ..).symm
theorem via_map (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (f : α → β) :
    (f <$> p).via h = f <$> p.via h := via_bind h p _
theorem via_pure (h : (x : Q) → Prog Q' R' (R x)) (a : α) : (pure a : Prog Q R α).via h = pure a := rfl
theorem via_serve (h : (x : Q') → Prog Z V (R' x)) (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) :
    (p.serve g s).via h = p.serve (fun x s => (g x s).via h) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (via_bind h (g x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem raise_lower (p : Prog Z V β) : raise (lower p) = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg _ (funext ih)
theorem lower_raise (p : Prog (Empty ⊕ Z) (Two Nothing V) β) : lower (raise p) = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask y k ih =>
    rcases y with e | z
    · exact e.elim
    · exact congrArg _ (funext ih)
theorem raise_bind (p : Prog (Empty ⊕ Z) (Two Nothing V) α) (f : α → Prog (Empty ⊕ Z) (Two Nothing V) β) :
    raise (p >>= f) = raise p >>= fun a => raise (f a) := via_bind _ p f
theorem raise_map (p : Prog (Empty ⊕ Z) (Two Nothing V) α) (f : α → β) : raise (f <$> p) = f <$> raise p := via_map _ p f
theorem raise_serve (g : (x : Q) → σ → Prog (Empty ⊕ Z) (Two Nothing V) (R x × σ)) (p : Prog Q R α) (s : σ) :
    raise (p.serve g s) = p.serve (fun x s => raise (g x s)) s := via_serve _ g p s

/-! ## Fixed oracles -/
variable (g : (z : Z) → V z)
theorem fixed_bind (p : Prog Z V α) (f : α → Prog Z V β) : fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  show fixed g (p.bind f) = _
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => exact ih _
theorem fixed_map (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f := by
  rw [show f <$> p = p >>= fun a => pure (f a) from rfl, fixed_bind]; rfl
theorem fixed_pure (a : α) : fixed g (pure a : Prog Z V α) = PMF.pure a := rfl
variable {g}
/-- A program over no oracle has one distribution at every table. -/
theorem fixed_empty {W : Empty → Type} (g g' : (e : Empty) → W e) (p : Prog Empty W α) : fixed g p = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask e k ih => exact e.elim

/-! ## Means -/
theorem avg_map (p : PMF α) (f : α → β) (φ : β → ℝ≥0∞) : avg (p.map f) φ = avg p (φ ∘ f) := by
  show avg (p.bind fun a => PMF.pure (f a)) φ = _
  rw [avg_bind]; simp only [avg_pure]; rfl
theorem avg_le_avg {p : PMF α} {F F' : α → ℝ≥0∞} (h : ∀ a ∈ p.support, F a ≤ F' a) : avg p F ≤ avg p F' := by
  unfold avg
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases e : p a = 0
  · simp [e]
  · exact mul_le_mul_right (h a ((PMF.mem_support_iff p a).2 e)) _
theorem avg_const (p : PMF α) (c : ℝ≥0∞) : avg p (fun _ => c) = c := by
  unfold avg; rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem avg_true (p : PMF Bool) : avg p indB = p true := by
  unfold avg indB; rw [tsum_fintype, Fintype.sum_bool]; simp
end Common.Hop
