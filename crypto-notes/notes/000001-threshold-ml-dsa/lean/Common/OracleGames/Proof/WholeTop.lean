import Common.OracleGames.Statement.Whole
import Common.OracleGames.Proof.Mean
import Common.OracleGames.Proof.DenseTop
import Common.Prog
import Common.Oracle
/-! # Proofs of Drawn and DrawnShadow -/
noncomputable section
namespace Common
open Classical MeasureTheory
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type}

theorem drawn : Drawn := fun _ _ _ _ _ _ ν p φ => lazy_eq_integral ν p φ fun _ => none
theorem fixed_bind' (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p.bind f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => simp only [Prog.bind, fixed, ih, PMF.bind_bind]
  | ask z k ih => exact ih _
theorem fixed_serve (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x t => fixed g (h x t)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => simp only [Prog.serve, fixed, lawWith, ih]
  | ask x k ih => simp only [Prog.serve, lawWith, fixed_bind', ih]
theorem fixed_plain (g : (z : Z) → V z) {o : Z → Bool} {p : Prog Z V α} {k : ℕ} (h : Law.Plain o p k) :
    ∃ a, fixed g p = .pure a := by
  induction p generalizing k with
  | ret a => exact ⟨a, rfl⟩
  | draw p f ih => exact h.elim
  | ask z f ih => exact ih _ (h.2.2 _)
theorem drawnShadow : DrawnShadow := fun Q Z α σ R V _ _ _ ν M h s o o' k φ hp hm => by
  have ex (g : (z : Z) → V z) (t : σ) (x : Q) : ∃ v : Option (R x), x ∈ M.points →
      ∃ r, v = some r ∧ fixed g (h x t) = .pure (r, t) := by
    by_cases hx : x ∈ M.points
    · obtain ⟨f, pl, e⟩ := hp x t (hm x hx)
      obtain ⟨r, hr⟩ := fixed_plain g pl
      refine ⟨some r, fun _ => ⟨r, rfl, ?_⟩⟩
      rw [e]
      refine (fixed_bind' g f _).trans ?_
      rw [hr, PMF.pure_bind]; rfl
    · exact ⟨none, fun c => absurd c hx⟩
  choose present hpres using ex
  refine ⟨present, fun g x hx t => hpres g t x hx, (drawn Z _ V ν _ φ).trans (lintegral_congr fun g => ?_)⟩
  rw [fixed_serve, shadows Q R α σ M _ (present g) s fun x hx t => hpres g t x hx]
end Common
