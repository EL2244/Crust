import Rime.BoundSessions.Proof.KeyGeneration.DrawLow
import Rime.Proof.KeyGeneration.DrawStill
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' calls)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Couple
export Rime.Keygen.Couple (Cp Cq core cp_fail cp_ite cp_mapM cp_next cq_each cq_ite cq_map cq_pure cq_via not_le yes)
end Rime.BoundSessions.Keygen.Couple
noncomputable section
namespace Rime.BoundSessions.Keygen.Couple
open Classical Function Shared.Games Common
variable {G : Setting} {T : Signer G} {S S' : Type} {C' : PieceSet G} {ld : Party G} {lv lv' : ℕ} {h : Host T S} {h' : Host T S'}
  {A : S → S' → Prop} {s : Box' T}
attribute [local irreducible] Cp Cq
def still : Op T → Bool
  | .own .. | .make .. | .draw .. | .deal .. | .ek .. | .dec .. | .star _ | .send .. | .image .. | .close .. | .pub _ => false
  | _ => true
abbrev Kept (C' : PieceSet G) (ld : Party G) (lv lv' : ℕ) (h : Host T S) (h' : Host T S') (A : S → S' → Prop) (s : Box' T) (x : Op T) : Prop :=
  Cp h h' True (fun _ _ => True) A (fun a u u' => A u u' ∧ core a.2 = core s) (act C' ld lv s x) (act C' ld lv' s x)
namespace Atoms
variable (at' : Atoms C' ld lv lv' h h' A s)
include at'
theorem first (x : Op T) (p : x matches .dealt .. | .coinDig | .toss .. | .seen _ | .take .. | .kid _ | .ids .. | .vs _ | .guessKid .. | .lock ..) :
    Kept C' ld lv lv' h h' A s x := by
  cases x <;> simp only [Bool.false_eq_true] at p <;>
    simp only [Kept, act, Keygen.hash, not_le at'.low, not_le at'.low', if_false, read_low at'.low, read_low at'.low',
      ask_low C' ld (show lv < 5 by have := at'.low; omega), ask_low C' ld (show lv' < 5 by have := at'.low'; omega), and_true]
  case dealt m _ _ =>
    exact cp_got yes fun _ _ => cp_must yes fun _ => cp_keep (cp_next (at'.seed m _ _ yes) fun _ => at'.pt (.dealDigest ..)) fun _ => rfl
  case coinDig =>
    exact cp_got yes fun _ _ => cp_next (cp_discard (cp_got' yes)) fun _ =>
      cp_keep (cp_next (at'.coin _ _ yes) fun _ => at'.pt (.coin ..)) fun _ => rfl
  case toss => exact cp_must yes fun _ => cp_next (at'.coin _ _ yes) fun _ => cp_done rfl
  case seen =>
    exact cp_got yes fun _ _ => cp_got yes fun _ _ => cp_next (cp_discard (cp_got' yes)) fun _ => cp_next (cp_up (at'.coins ..)) fun _ =>
      cp_must yes fun _ => cp_next (at'.pt (.rho ..)) fun r => cp_next (cp_up (at'.base (.a r.1) (by simp))) fun _ => cp_done rfl
  case take =>
    refine cp_next (starOf_even _ _ _ yes) fun m => cp_next (at'.kem m _ _ yes) fun _ => cp_must yes fun _ => cp_keep ?_ fun _ => rfl
    split
    · exact at'.pair _ _ _ _ _ _ _ yes
    · exact at'.pt (.pair ..)
  case kid a => exact cp_next (at'.kid a _ _ yes) fun _ => cp_done rfl
  case ids a j =>
    exact cp_must yes fun _ => cp_got yes fun _ _ => cp_next (at'.pt (.id _)) fun d => cp_keep (at'.both a j (.id _ d) _ _ yes) fun _ => rfl
  case lock a j _ =>
    exact cp_must yes fun _ => cp_got yes fun x _ => cp_keep (cp_next (at'.pair s a j x.2.2 (number a) _ _ yes) fun _ => at'.pt (.lock ..)) fun _ => rfl
  case vs a => exact cp_next (at'.key a _ _ yes) fun _ => cp_done rfl
  case guessKid a _ => exact cp_must yes fun _ => cp_next (at'.kid a _ _ yes) fun _ => cp_must yes fun _ => cp_done rfl
theorem second (x : Op T) (p : x matches .watch _ | .tries | .guessSi _ | .showSi _ | .opened _ | .load .. | .name .. | .request .. | .quit) :
    Kept C' ld lv lv' h h' A s x := by
  cases x <;> simp only [Bool.false_eq_true] at p <;>
    simp only [Kept, act, not_le at'.low, not_le at'.low', if_false, read_low at'.low, read_low at'.low', and_true]
  case watch => exact cp_done rfl
  case tries =>
    exact cp_must yes fun _ => cp_next (starOf_even _ _ _ yes) fun m => cp_got yes fun _ _ => cp_next (at'.seed m _ _ yes) fun _ =>
      cp_next (at'.pt (.pieceKey ..)) fun _ => cp_next (at'.tries _ _ _ _ _ _ yes) fun _ => cp_done rfl
  case guessSi =>
    exact cp_got yes fun y e => cp_must yes fun _ => cp_next (at'.si y.1 (by simp [e]) _ _ yes) fun _ => cp_must yes fun _ => cp_done rfl
  case showSi => exact cp_got yes fun y e => cp_must yes fun _ => cp_next (at'.si y.1 (by simp [e]) _ _ yes) fun _ => cp_done rfl
  case opened x =>
    refine cp_got yes fun y _ => cp_got yes fun _ _ => cp_must yes fun _ => cp_next (cp_up (cq_each fun j => cq_map ?_)) fun _ =>
      cp_must yes fun _ => cp_got yes fun _ _ => cp_must yes fun _ => cp_done rfl
    exact cq_ite (fun _ => cq_pure fun _ _ r => r) fun _ => at'.base (.h (.image y.1 j (x j))) (by simp)
  case load => exact cp_got yes fun _ _ => cp_got yes fun _ _ => cp_got yes fun _ _ => cp_got yes fun _ _ => cp_must yes fun _ => cp_must yes fun _ => cp_done rfl
  case name =>
    exact cp_got yes fun _ _ => cp_got yes fun _ _ => cp_must yes fun _ =>
      cp_next (cp_mapM fun j => cp_ite (fun _ => cp_map' (at'.key j _ _ yes)) fun _ => cp_same) fun _ => cp_done rfl
  case request i _ _ _ =>
    exact cp_got yes fun _ _ => cp_got yes fun _ _ => cp_next (at'.key i _ _ yes) fun _ =>
      cp_next (cp_up (cq_via (at'.serve _ _) _)) fun _ => cp_done rfl
  case quit => exact cp_fail yes
theorem still (x : Op T) (p : Couple.still x) : Kept C' ld lv lv' h h' A s x := by
  cases x <;> first | exact at'.first _ rfl | exact at'.second _ rfl | simp [Couple.still] at p
end Atoms
end Rime.BoundSessions.Keygen.Couple
