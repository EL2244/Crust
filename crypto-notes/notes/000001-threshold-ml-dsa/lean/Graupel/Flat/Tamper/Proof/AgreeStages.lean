import Graupel.Flat.Tamper.Proof.Plan
open Common.Hop
/-! # A layer that takes a choice and a change, above a game at a fixed table -/
noncomputable section
namespace Graupel.Flat.Tamper.Stages
open Classical Function Common
open Graupel.Proof Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_map)
open Graupel.Proof.Up (Fix beside avg_under)
open Graupel.Tamper (Named late Only)
open Graupel.IdealKeygen (drawn)
open scoped ENNReal
variable {I Q α I' I₀ Q' α' D D₀ Z τ ρ β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
  (M : Fix I' R' α') (L : Layer I R α I' R' α') (o : Q → Bool) {no : (x : Q) → R x} {no' : (x : Q ⊕ D) → Named R D x} {lost : α'}
  {mv : D → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) (Bool × L.σ)} {first : I' → Prog (Q' ⊕ L.Z) (Two R' L.V) (I × τ × Option Bool × L.σ)}
  {ch : D₀ → τ → Option Bool × L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) (ρ × Option Bool × L.σ)} (g : (z : L.Z) → L.V z)

/-- The call x is answered in this stage. -/
def Open (u : Option τ) (b : Option Bool) (x : Q) : Prop := (u.isNone ∨ o x) ∧ (b.isSome ∨ o x)
variable {M L o g}
theorem under_step {u b x} (h : Open o u b x) (s t F) :
    avg ((M.under (drawn (late L o no lost mv) (onBelow o) no' first ch) g).host (.inl (.inl x)) ((u, b, s), t)) F =
      avg ((M.under L g).host x (s, t)) fun r => F (r.1, (u, b, r.2.1), r.2.2) := by
  refine (avg_under ..).trans (Eq.trans ?_ (avg_under ..).symm)
  refine (congrArg (val _ _ · t) ((IdealKeygen.host_live (late L o no lost mv) (onBelow o) no' first ch (.inl x) (u, b, s) h.1).trans
    (congrArg _ (Graupel.Tamper.host_live L o no lost mv x (b, s) h.2)))).trans ?_
  exact (val_map ..).trans (val_map ..)
theorem under_change (d s t F) :
    avg ((M.under (drawn (late L o no lost mv) (onBelow o) no' first ch) g).host (.inl (.inr d)) ((none, none, s), t)) F =
      val (beside g M.host) (fun r t => F ((), (none, some r.1, r.2), t)) (mv d s) t :=
  (avg_under ..).trans ((val_map ..).trans (val_map ..))
theorem under_choice (c u s t F) :
    avg ((M.under (drawn (late L o no lost mv) (onBelow o) no' first ch) g).host (.inr c) ((some u, s), t)) F =
      val (beside g M.host) (fun r t => F (some r.1, (none, r.2), t)) (ch c u s) t := (avg_under ..).trans (val_map ..)
/-- Code for the game M.under L, run on the wider game. -/
theorem val_wide {u b} (g' : (z : Z) → V z) (p : Prog (Q ⊕ Z) (Two R V) β) (h : u.isNone ∧ b.isSome ∨ Only o p) (F s t) :
    val (beside g' (M.under (drawn (late L o no lost mv) (onBelow o) no' first ch) g).host) F
      ((p.via Graupel.Tamper.widen).via IdealKeygen.widen) ((u, b, s), t) =
      val (beside g' (M.under L g).host) (fun a y => F a ((u, b, y.1), y.2)) p (s, t) := by
  induction p generalizing s t with
  | ret a => exact (val_ret ..).trans (val_ret (beside g' (M.under L g).host) (fun a y => F a ((u, b, y.1), y.2)) a (s, t)).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun c => ih c (h.imp_right (· c)) s t)).trans (val_draw ..).symm)
  | ask y k ih =>
    rcases y with x | z
    · refine (val_ask ..).trans ((under_step ⟨h.imp (·.1) (·.1), h.imp (·.2) (·.1)⟩ ..).trans (Eq.trans ?_ (val_ask ..).symm))
      exact congrArg _ (funext fun r => ih r.1 (h.imp_right (·.2 _)) ..)
    · exact (val_ask ..).trans ((avg_pure ..).trans ((ih _ (h.imp_right (· _)) s t).trans ((val_ask ..).trans (avg_pure ..)).symm))
/-- After the choice and the change, a game H that steps as H' does runs the program with both erased. -/
theorem val_after {σ σ' : Type} {H : (x : (Q ⊕ D) ⊕ D₀) → σ → PMF (IdealKeygen.Drawn (Named R D) D₀ ρ x × σ)}
    {H' : (x : Q) → σ' → PMF (R x × σ')} {f : α → σ → ℝ≥0∞} {f' : α → σ' → ℝ≥0∞} (φ : σ' → σ)
    (step : ∀ x s F, avg (H (.inl (.inl x)) (φ s)) F = avg (H' x s) fun r => F (r.1, φ r.2))
    (change : ∀ d s F, avg (H (.inl (.inr d)) (φ s)) F = F ((), φ s)) (choice : ∀ c s F, avg (H (.inr c) (φ s)) F = F (none, φ s))
    (last : ∀ a s, f a (φ s) = f' a s) (p s) :
    val H f p (φ s) = val H' f' (Graupel.Tamper.erase (IdealKeygen.erase p)) s := by
  induction p generalizing s with
  | ret a => exact (val_ret ..).trans ((last ..).trans (val_ret ..).symm)
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun c => ih c s)).trans (val_draw ..).symm)
  | ask y k ih =>
    refine (val_ask ..).trans ?_
    rcases y with (x | d) | c
    · exact (step ..).trans ((congrArg _ (funext fun r : R x × σ' => ih r.1 r.2)).trans
        (val_ask H' f' x (fun r => Graupel.Tamper.erase (IdealKeygen.erase (k r))) s).symm)
    · exact (change ..).trans (ih ..)
    · exact (choice ..).trans (ih ..)
theorem only_side (p : Prog Z V β) : Only (R' := R) o (p.via fun z => call (Sum.inr z)) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask z k ih => exact ih
end Graupel.Flat.Tamper.Stages
