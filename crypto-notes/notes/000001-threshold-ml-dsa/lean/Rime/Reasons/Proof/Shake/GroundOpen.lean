import Rime.Proof.Shake.GroundOpen
import Rime.Reasons.Proof.Shake.Plan
open Common.Hop Rime.Model Rime.Reasons
noncomputable section
namespace Rime.Shake.Grounding
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Keygen
variable {ρ : Row} {σ α VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
variable (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ)))
namespace Shown
def plain : (c : Shell.Sg (setting ρ (marked W₀ lab σ)) ⊕ (Shown.chain C use).Z) →
    Prog Ground (Open C Cell.Ans) (Two (Signing (marks lab σ) (HonestParty (setting ρ (marked W₀ lab σ)))) (Shown.chain C use).V c)
  | .inl (_, y, rnd) => .ret (some ((y, rnd), none))
  | .inr (.inl e) | .inr (.inr (.inl e)) | .inr (.inr (.inr (.inr (.inl e)))) => e.elim
  | .inr (.inr (.inr (.inl _))) => .ret (0 : B C.L)
  | .inr (.inr (.inr (.inr (.inr z)))) => .ask (.inr z) .ret
def opened (A : _root_.Rime.Reasons.Player (full C) ShownValues (Model.Output ρ (marked W₀ lab σ))) : Prog Ground (Open C Cell.Ans) Bool :=
  play (σ := (Shown.chain C use).σ) (R := _root_.Rime.Reasons.Replies (full C) ShownValues)
    (sample (unif (Fin ρ.n → Key)) >>= fun xi => ((Shown.chain C use).first fun j => lab (xi j.1)).via (plain C use))
    (fun | .inl z, s => .ask (.inl z) fun r => .ret (r, s) | .inr y, s => ((Shown.chain C use).host (.inr y) s).via (plain C use))
    (fun f s => (fun o => decide (∃ y ∈ o, y.1 = i)) <$> ((Shown.chain C use).last f s).via (plain C use)) A
theorem grounded_eq (p : Prog (Shell.Sg (setting ρ (marked W₀ lab σ)) ⊕ (Shown.chain C use).Z)
    (Two (Signing (marks lab σ) (HonestParty (setting ρ (marked W₀ lab σ)))) (Shown.chain C use).V) α) :
    Shown.grounded C use p = (p.via (plain C use)).via (direct C Cell.Ans) := by
  refine (Whole.via_twice ..).trans (Eq.trans (congrArg p.via (funext fun c => ?_)) (Whole.via_twice ..).symm)
  rcases c with ⟨j, y, r⟩ | e | e | y | e | z | c
  · rfl
  · exact e.elim
  · exact e.elim
  · rfl
  · exact e.elim
  · have e : Shown.route C use (.inr (.inr (.inr (.inr (.inr (.inl z)))))) = pull C z := by generalize h : pull C z = u; unfold Shown.route; exact h
    exact (congrArg _ e).trans ((pull_eq C z).trans (bind_pure _).symm)
  · rfl
theorem low_eq (A) : (Shown.lowProbe C use i).chance A = (lazy (laws (lawU C.L) (laws Ora.law Cell.law))
    ((opened C use i A).via (direct C Cell.Ans)) (fun _ => none) true).toReal := by
  rw [Shown.lowProbe, chance_on, opened, via_play]
  refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) (play_congr ?_ (fun x s => ?_) fun f s => ?_)
  · exact congrArg (Prog.draw _) (funext fun xi => grounded_eq C use _)
  · rcases x with z | y
    · rfl
    · exact grounded_eq C use _
  · exact (congrArg _ (grounded_eq C use _)).trans (Hop.via_map ..).symm
abbrev layers := (Shown.toSpots C).comp ((Shown.toMat C).comp (Shown.chain C use))
def toCells : (layers C use).Z → Parts (signer ρ (marked W₀ lab σ)) (Cell (setting ρ (marked W₀ lab σ)))
  | .inl y => .inr (.inr (.inl y)) | .inr (.inl p) => .inl p
  | .inr (.inr (.inl e)) | .inr (.inr (.inr (.inl e))) | .inr (.inr (.inr (.inr (.inr (.inl e))))) => e.elim
  | .inr (.inr (.inr (.inr (.inl y)))) => .inr (.inr (.inr (.inl y)))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (.a rho))))))) => .inr (.inl rho)
  | .inr (.inr (.inr (.inr (.inr (.inr z))))) => .inr (.inr (.inr (.inr z)))
def ofCells : (z : (layers C use).Z) → Wide.Three (Rest C Cell.Ans) (toCells C use z) → (layers C use).V z
  | .inl _, v => v | .inr (.inl _), v => v
  | .inr (.inr (.inl e)), _ | .inr (.inr (.inr (.inl e))), _ | .inr (.inr (.inr (.inr (.inr (.inl e))))), _ => e.elim
  | .inr (.inr (.inr (.inr (.inl _)))), v => v
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (.a _))))))), v => v
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (.h _))))))), v => v
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (.s _))))))), v => v
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (.f _))))))), v => v
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))), v => v
theorem cells_law (p : Prog (layers C use).Z (layers C use).V α) :
    lazy (partsLaw C Cell.Ans Cell.law) (p.via fun z => ofCells C use z <$> call (toCells C use z)) (fun _ => none) =
      lazy (layers C use).ν p fun _ => none := by
  refine tools.tables.1 _ _ _ _ _ _ _ _ _ p ?_ ?_
  · rintro (a | a | a | a | a | a | (a | a | a | a) | a) (b | b | b | b | b | b | (b | b | b | b) | b) e <;>
      first | exact a.elim | exact b.elim | cases e; rfl | cases e
  · rintro (a | a | a | a | a | a | (a | a | a | a) | a) <;> first | exact a.elim | exact PMF.map_id _
end Shown
end Rime.Shake.Grounding
