import Graupel.Proof.Layer.Prim.Law
import Graupel.Proof.Top.OutBase
open Common.Hop
/-! # Graupel: the real game as a run of the parties' code on the random oracles -/
noncomputable section
namespace Graupel.Out
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazy_map)
open Common.Hop (play val)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_via serve_kept map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed)
open scoped ENNReal
variable {I Q Z α σ τ : Type} {R : Q → Type} {V : Z → Type}

/-- A simulation at one fixed table. -/
theorem play_le (g : (z : Z) → V z) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool}
    {f' : Prog Z V (I × τ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool} (Rel : σ → τ → Prop)
    (first : ∀ G G', (∀ i s t, Rel s t → G (i, s) ≤ G' (i, t)) → avg (fixed g f) G ≤ avg (fixed g f') G')
    (step : ∀ x s t G G', Rel s t → (∀ r s' t', Rel s' t' → G (r, s') ≤ G' (r, t')) →
      avg (fixed g (h x s)) G ≤ avg (fixed g (h' x t)) G')
    (last : ∀ a s t, Rel s t → fixed g (l a s) true ≤ fixed g (l' a t) true) (A : I → Prog Q R α) :
    fixed g (play f h l A) true ≤ fixed g (play f' h' l' A) true := by
  rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
  simp only [fixed_run]
  exact first _ _ fun i s t rel => val_le_rel Rel last step (A i) s t rel

theorem avg_serve (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (φ : α × σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    avg (fixed g (p.serve h s)) φ = val (fun x s => fixed g (h x s)) (fun a s => φ (a, s)) p s := by
  induction p generalizing s with
  | ret a => exact (avg_pure ..).trans (val_ret _ (fun a s => φ (a, s)) a s).symm
  | draw q k ih => rw [val_draw]; exact (Hyb.avg_bind' ..).trans (congrArg _ (funext fun b => ih b s))
  | ask x k ih =>
    rw [val_ask]
    exact (congrArg (avg · φ) (fixed_bind g (h x s) _)).trans ((Hyb.avg_bind' ..).trans (congrArg _ (funext fun r => ih r.1 r.2)))

variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (mo : Moment) (C : Finset Party)
/-- The answers of the real game. -/
def direct (p : Secrets) (x : Call E) (u : Unit) : Prog Oracle Oracle.Ans (x.Ans × Unit) := (·, u) <$> primitives F p.keys x
def real (A : Adversary F T N) : Prog Oracle Oracle.Ans Bool :=
  run F T N C call (direct F) () (fun f g => verdict F T N mo call f g.1) A
theorem answer_eq (g) (x : Move (scheme F T N)) (s : Conf F T N) : fixed g (hosting F T N call (direct F) x (s, ())) =
    (fixed g ((model F T N).answer x s)).map fun r => (r.1, r.2, ()) := by
  rw [← fixed_map]
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · rfl
  · simp only [hosting, Model.answer]
    split_ifs
    swap; rfl
    have link {β : Type} (p : Prog Oracle Oracle.Ans β) (bad) :
        (onOracles p).serve ((scheme F T N).link bad i) s.shared = (·, s.shared) <$> p := by
      rw [onOracles, Proof.Text.serve_via, serve_kept (r := call) fun _ => rfl, via_self]
    refine Eq.trans ?_ (PMF.pure_bind () _).symm
    refine congrArg (fixed g) ?_
    show _ = _ <$> ((onOracles _).serve _ _ >>= _)
    erw [link, map_then, then_map]
    rw [show (fun a b : types.Id => propDecidable (a = b)) = instDecidableEqFin 128 from Subsingleton.elim ..]
    cases input (s.state i : State E).secrets x
    · rfl
    · simp only [Option.elim]
      erw [serve_kept (r := primitives F (s.state i : State E).secrets.keys) fun _ => rfl, map_twice, map_then]
      rfl
  · rw [Model.answer, if_neg (show ¬ ((model F T N).corruptible s.log i ∧ _) from fun h => h.1)]; rfl
  · exact x.elim
theorem forge_le (A : Adversary F T N) :
    forge F T N mo C A ≤ (lazy Oracle.dist (real F T N mo C A) (fun _ => none) true).toReal := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [law_random]
  have one (p : PMF Prop) : p True ≤ p.map (fun b => decide b) true := by
    rw [map_true]; exact le_of_eq_of_le (by simp [indB]) (ENNReal.le_tsum True)
  refine (one _).trans ?_
  rw [← lazy_map]
  have e : (fun b => decide b) <$> (model F T N).game C (goal F T N mo) A =
      play (opening F T N C call) (model F T N).answer (verdict F T N mo call) A := by
    simp only [Model.game, Model.play, play, opening, verdict, scheme, via_self, then_map, map_then, then_assoc]
  rw [e, real, run]
  refine lazy_of_fixed _ fun g => play_le g (fun s t => t = (s, ())) (fun G G' le => ?_) (fun x s t G G' e le => ?_)
    (fun a s t e => ?_) A
  · rw [fixed_map g _ (opening ..), avg_map]; exact avg_le_avg fun y _ => le _ _ _ rfl
  · cases e; rw [answer_eq, avg_map]; exact avg_le_avg fun y _ => le _ _ _ rfl
  · cases e; rfl
end Graupel.Out
