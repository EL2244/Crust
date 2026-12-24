import Rime.Proof.Identity.Game.ShakeGroundOpen
import Rime.Reasons.Proof.Shake.Identity.Flat
import Rime.Reasons.Proof.Shake.Identity.Ground
import Rime.Reasons.Proof.Shake.SwingMove
open Common.Hop Rime.Model Rime.Reasons
noncomputable section
namespace Rime.Shake.Identity
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Tool Rime.Shake.Swing Rime.Shake.Grounding
variable {ρ : Row} {σ α VK Z Z' : Type} {V : Z → Type} {V' : Z' → Type}
namespace Shown
theorem flatBy_via {W : World ρ.n} (L : ℕ) (K : Reading (signer ρ W) V) (r : (z : Z) → Prog Z' V' (V z)) (y s) :
    (flatBy L K y s).via r = flatBy L (fun c => (K c).via r) y s := by
  refine (Hop.via_map ..).trans (congrArg _ ((Hop.via_serve ..).trans (congrArg (fun h => Prog.serve h _ s.2) (funext₂ fun c t => ?_))))
  rcases c with ((y | rho) | y) | e
  · rfl
  · rfl
  · rw [stepBy_send, stepBy_send, Hop.via_map, Swing.via_via]
  · exact e.elim
end Shown
variable {W₀ : World ρ.n} {lab : Key ↪ VK}
variable (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ)))
namespace Shown
def openHost : (x : Hash ⊕ Model.Move ρ (marked W₀ lab σ)) → All ρ (marked W₀ lab σ) →
    Prog Ground (Open C Cell.Ans) (_root_.Rime.Reasons.Replies (full C) ShownValues x × All ρ (marked W₀ lab σ))
  | .inl z, s => .ask (.inl z) fun r => .ret (r, s)
  | .inr y, s => flatBy C.L (behind (runAt y s) (bare' C)) y s
def openedF (A : _root_.Rime.Reasons.Player (full C) ShownValues (Model.Output ρ (marked W₀ lab σ))) : Prog Ground (Open C Cell.Ans) Bool :=
  play (sample (unif (Fin ρ.n → Key)) >>= fun xi => pure (begunAt xi)) (openHost C) (endsBy use i (bare' C)) A
theorem move_via (y s) (r : (z : Ground) → Prog Z V (Open C Cell.Ans z)) : (openHost C (.inr y) s).via r =
    flatBy C.L (behind (runAt y s) fun c => (bare' C c).via r) y s :=
  (flatBy_via ..).trans (congrArg (flatBy C.L · y s) (behind_via ..))
theorem low_eqF (A) : (lowProbe C use i).chance A = (lazy (laws (lawU C.L) (laws Ora.law Cell.law))
    ((openedF C use i A).via (Grounding.direct C Cell.Ans)) (fun _ => none) true).toReal := by
  refine (chance_on ..).trans (congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) (Eq.trans ?_ (via_play ..).symm))
  refine Grounding.play_congr ?_ (fun x s => ?_) fun f s => ?_
  · exact congrArg (Prog.draw _) (funext fun xi => Shake.Swing.Shown.chain_first C use _)
  · rcases x with z | y
    · rfl
    · refine (moving_flat C use y s).trans (Eq.trans ?_ (move_via C y s _).symm)
      rw [reading_eq]
      exact congrArg (fun m => flatBy C.L (behind m (reading C)) y s) (by cases y <;> rfl)
  · refine (Shake.Swing.Shown.found_ends use i f s).trans (Eq.trans ?_ (endsBy_via use i _ _ f s).symm)
    rw [reading_eq]; rfl
abbrev layersF := (Shown.toSpots C).comp ((Shown.toMat C).comp (chainF C use))
def toCellsF : (layersF C use).Z → Parts (signer ρ (marked W₀ lab σ)) (Cell (setting ρ (marked W₀ lab σ)))
  | .inl y => .inr (.inr (.inl y)) | .inr (.inl p) => .inl p
  | .inr (.inr (.inl e)) | .inr (.inr (.inr (.inl e))) | .inr (.inr (.inr (.inr (.inr (.inl e))))) => e.elim
  | .inr (.inr (.inr (.inr (.inl y)))) => .inr (.inr (.inr (.inl y)))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (.a rho))))))) => .inr (.inl rho)
  | .inr (.inr (.inr (.inr (.inr (.inr z))))) => .inr (.inr (.inr (.inr z)))
def ofCellsF : (z : (layersF C use).Z) → Wide.Three (Grounding.Rest C Cell.Ans) (toCellsF C use z) → (layersF C use).V z
  | .inl _, v => v | .inr (.inl _), v => v
  | .inr (.inr (.inl e)), _ | .inr (.inr (.inr (.inl e))), _ | .inr (.inr (.inr (.inr (.inr (.inl e))))), _ => e.elim
  | .inr (.inr (.inr (.inr (.inl _)))), v => v
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (.a _))))))), v => v
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (.h _))))))), v => v
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (.s _))))))), v => v
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (.f _))))))), v => v
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))), v => v
theorem cells_lawF (p : Prog (layersF C use).Z (layersF C use).V α) :
    lazy (partsLaw C Cell.Ans Cell.law) (p.via fun z => ofCellsF C use z <$> call (toCellsF C use z)) (fun _ => none) =
      lazy (layersF C use).ν p fun _ => none := by
  refine tools.tables.1 _ _ _ _ _ _ _ _ _ p ?_ ?_
  · rintro (a | a | a | a | a | a | (a | a | a | a) | a) (b | b | b | b | b | b | (b | b | b | b) | b) e <;>
      first | exact a.elim | exact b.elim | cases e; rfl | cases e
  · rintro (a | a | a | a | a | a | (a | a | a | a) | a) <;> first | exact a.elim | exact PMF.map_id _
end Shown
end Rime.Shake.Identity
