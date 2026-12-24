import Graupel.Flat.Proof.Outer.Base
open Common.Hop
/-! # Flat Graupel: the real game as a run of the parties' code on the random oracles -/
noncomputable section
namespace Graupel.Flat.Outside
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.Proof.Text (via_twice serve_via serve_kept map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed)
open Graupel.Out (law_random play_le)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The answers of the real game. -/
def direct (p : Secrets) (x : Call E) (u : Unit) : Prog Oracle Oracle.Ans (x.Ans × Unit) := (·, u) <$> primitives F p.keys x
def real (A : Player F T N) : Prog Oracle Oracle.Ans Bool :=
  run F T N C call (direct F) () (fun f g => verdict F T N call f (conf F T N g)) A
def scene (s : Config (scheme F T N)) : Scene F T N Unit := ((s.log, s.state), s.shared, ())
theorem answer_eq (g) (x : Move (scheme F T N)) (s : Config (scheme F T N)) :
    fixed g (host F T N call (direct F) x (scene F T N s)) =
      (fixed g ((model F T N).answer x s)).map fun r => (r.1, scene F T N r.2) := by
  rw [← fixed_map]
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · rfl
  · rw [host_step, Model.answer]
    by_cases ok : Allowed F T N s.log i n x
    swap
    · erw [if_neg ok, if_neg ok]; rfl
    erw [if_pos ok, if_pos ok]
    have link {β : Type} (p : Prog Oracle Oracle.Ans β) (bad) :
        (onOracles p).serve ((scheme F T N).link bad i) s.shared = (·, s.shared) <$> p := by
      rw [onOracles, Proof.Text.serve_via, serve_kept (r := call) fun _ => rfl, via_self]
    refine Eq.trans ?_ (PMF.pure_bind () _).symm
    refine congrArg (fixed g) ?_
    show _ = _ <$> ((onOracles _).serve _ _ >>= _)
    erw [link, map_then, then_map]
    rw [show (fun a b : types.Id => propDecidable (a = b)) = instDecidableEqFin 128 from Subsingleton.elim ..]
    simp only [moved, scene]
    cases input (s.state i : State E).secrets x
    · rfl
    · simp only [Option.elim]
      erw [serve_kept (r := primitives F (s.state i : State E).secrets.keys) fun _ => rfl, map_twice, map_then]
      rfl
  · rw [Model.answer, if_neg (show ¬ ((model F T N).corruptible s.log i ∧ _) from fun h => h.1)]; rfl
  · exact x.elim
theorem forge_le (A : Adversary F T N) :
    forge F T N C A ≤ (lazy Oracle.dist (real F T N C A) (fun _ => none) true).toReal := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [law_random]
  have one (p : PMF Prop) : p True ≤ p.map (fun b => decide b) true := by
    rw [map_true]; exact le_of_eq_of_le (by simp [indB]) (ENNReal.le_tsum True)
  refine (one _).trans ?_
  rw [← lazy_map]
  have e : (fun b => decide b) <$> (model F T N).game C (goal F T N) A =
      play (I := Given E) (R := Moves F T N) ((fun y => (y.1, conf F T N y.2)) <$> opening F T N C call ())
        (model F T N).answer (verdict F T N call) A := by
    simp only [Model.game, Model.play, play, opening, verdict, via_self, then_map, map_then, then_assoc]
    refine congrArg _ (funext fun d => ?_)
    rw [show (fun a b : types.Id => propDecidable (a = b)) = instDecidableEqFin 128 from Subsingleton.elim ..]
    rfl
  erw [e]
  unfold real run
  refine lazy_of_fixed _ fun g => play_le (I := Given E) (R := Moves F T N) g (fun s t => t = scene F T N s) (fun G G' le => ?_) (fun x s t G G' e le => ?_)
    (fun a s t e => ?_) A
  · rw [fixed_map g _ (opening ..), avg_map]; exact avg_le_avg fun y _ => le _ _ _ rfl
  · cases e; rw [answer_eq, avg_map]; exact avg_le_avg fun y _ => le _ _ _ rfl
  · cases e; rfl
end Graupel.Flat.Outside
