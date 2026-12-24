import Rime.BoundSessions.Proof.Agreement.KeyShellJoinVal
import Rime.BoundSessions.Proof.KeyGeneration.ShellJoin
open Common Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Cell Cell.law answer serve upper)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Shell
export Rime.Keygen.Shell (lazy_mono)
end Rime.BoundSessions.Agreement.Keygen.Shell
namespace Rime.BoundSessions.Agreement.Keygen.Shell
export Rime.BoundSessions.Keygen.Shell (Event Keeps Steps left opening reads right run serve toEuf upFirst upper_run watch)
end Rime.BoundSessions.Agreement.Keygen.Shell
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G}
theorem right_chance (c : Agreement.Event) (C' : PieceSet G) (ld : Party G) (r : ℕ) (A : Attacker T) :
    (boxed C' ld 0 T c).chance ((upper C' ld T r).run A) = (Game.on (laws Ora.law Cell.law) (V := Below T)
      (raise ((boxed C' ld 0 T c).first ()) >>= fun y => (fun z => (z.1.1, z.1.2, z.2)) <$> (upFirst T).serve (answer C' ld 0) y.2)
      (right C' ld r) (rightLast c C' ld)).chance A := by
  rw [chance_on, chance_eq]
  refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) ?_
  unfold Game.play play
  refine Eq.trans ?_ (Law.bind_assoc ..).symm
  refine congrArg _ (funext fun y => ?_)
  have h : (fun x s => raise ((boxed C' ld 0 T c).host x s)) = answer C' ld 0 := by funext x s; exact raise_lower _
  refine Eq.trans (congrArg₂ (fun p h => Prog.serve h p y.2 >>= _) (upper_run C' ld r A) h) ?_
  refine Eq.trans ?_ (Law.map_bind ..).symm
  refine (congrArg (Prog.bind · _) (Law.serve_bind ..)).trans ((Law.bind_assoc ..).trans (congrArg _ (funext fun z => ?_)))
  refine Eq.trans ?_ (congrArg (Prog.bind · _) (Law.serve_serve (h := Keygen.serve C' ld r) (h' := answer C' ld 0) ..)).symm
  refine Eq.trans ?_ (Law.map_bind ..).symm
  exact (congrArg (Prog.bind · _) (Law.serve_bind ..)).trans (Law.bind_assoc ..)
theorem left_chance (c : Agreement.Event) (r : ℕ) (A : Attacker T) : (apart T c (Event r)).chance A = (Game.on (laws Ora.law Cell.law) (V := Below T)
      ((fun y => (y.1.1, y.1.2, y.2)) <$> (opening T).serve (logger watch) []) left (leftLast c r)).chance A := by
  unfold apart Game.logged noted Game.on left leftLast
  simp only [raise_lower]
  congr 2
  funext f s
  refine congrArg lower ?_
  refine (congrArg _ (Law.serve_bind ..)).trans ?_
  simp only [Common.map_bind, Law.map_eq]
  refine (Law.bind_assoc ..).trans (congrArg _ (funext fun y => ?_))
  show Prog.ret _ = Prog.ret _
  simp
theorem types_of (k : Keeps) (e : Fines) (o : Opens) (s : Steps fun _ _ _ => True) (l : Lasts) : Types := by
  intro G T c C' ld w A r fit hr
  have := fit.count
  have : ∀ z, Countable (Below T z) := by
    rintro ((x | _ | _ | _) | x)
    · cases x <;> first | infer_instance | (rename_i x; cases x <;> infer_instance)
    · infer_instance
    · infer_instance
    · infer_instance
    cases x <;> first | infer_instance | (rename_i x; cases x <;> infer_instance)
  rw [left_chance, right_chance, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine lazy_mono _ fun g => ?_
  rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
  simp only [fixed_run]
  exact o G T c C' ld w g r _ _ fit fun i S t v d => val_tie g fit k e s l c r hr (A i) S t v (.inr (.inr d))
theorem shell_of (a : Charges) (b : Strays) (t : Types) : Shell toEuf := by
  intro G T c C' ld w A v N fit hv hs
  refine (a G T c C' ld w A v N fit hv hs).trans ?_
  rw [b G T c C' ld w A fit, add_zero]
  exact add_le_add le_rfl (sum_le_sum fun r h => t G T c C' ld w A r fit (Nat.lt_succ_iff.1 (mem_range.1 h)))
end Rime.BoundSessions.Agreement.Keygen.Shell
