import Rime.Estimates.Repair.Proof.KeyGeneration.DrawLow
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Couple
open Classical Function Shared.Games Common
variable {G : Setting} {T : Signer G} {S S' : Type} {C' : PieceSet G} {ld : Party G} {lv lv' : ℕ} {h : Host T S} {h' : Host T S'}
  {A : S → S' → Prop} {s : Box' T}
attribute [local irreducible] Cp Cq
def still : Op T → Bool
  | .own .. | .make .. | .draw .. | .deal .. | .ek .. | .dec .. | .star _ | .send .. | .image .. | .close .. | .pub _ => false
  | _ => true
abbrev Kept (C' : PieceSet G) (ld : Party G) (lv lv' : ℕ) (h : Host T S) (h' : Host T S') (A : S → S' → Prop) (s : Box' T) (x : Op T) : Prop :=
  Cp h h' True (fun _ _ => True) A (fun a u u' => A u u' ∧ core a.2 = core s) (act C' ld lv s x) (act C' ld lv' s x)
theorem yes {A : S → S' → Prop} : ∀ t t', A t t' → True := fun _ _ _ => trivial
namespace Atoms
variable (at' : Atoms ld lv lv' h h' A s)
include at'
theorem lead (C : PieceSet G) : Even h h' A (leadOf s C) (leadOf s C) := fun _ _ n => by
  unfold leadOf; exact cp_got n fun _ _ => starOf_even _ _ _ n
theorem first (x : Op T) (p : x matches .dealt .. | .coinDig | .toss .. | .seen _ | .take .. | .ident _) :
    Kept C' ld lv lv' h h' A s x := by
  cases x <;> simp only [Bool.false_eq_true] at p <;>
    simp only [Kept, act, Keygen.hash, not_le at'.low, not_le at'.low', if_false, read_low at'.low, read_low at'.low',
      ask_low ld (show lv < 5 by have := at'.low; omega), ask_low ld (show lv' < 5 by have := at'.low'; omega), and_true]
  case dealt m _ _ =>
    exact cp_got yes fun _ _ => cp_got yes fun _ _ => cp_must yes fun _ => cp_keep (at'.hid (.dealt _ _ _) _ _ _ _ yes) fun _ => rfl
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
  case ident C =>
    exact cp_must yes fun _ => cp_next (at'.lead C _ _ yes) fun _ => cp_got yes fun _ _ =>
      cp_next (at'.hid (.piece _ _) _ _ _ _ yes) fun _ => cp_done rfl
theorem second (x : Op T) (p : x matches .watch _ | .tries | .guessSi _ | .showSi _ | .opened _ | .load .. | .name .. | .request .. | .quit) :
    Kept C' ld lv lv' h h' A s x := by
  cases x <;> simp only [Bool.false_eq_true] at p <;>
    simp only [Kept, act, settled, not_le at'.low, not_le at'.low', if_false, read_low at'.low, read_low at'.low', and_true]
  case watch => exact cp_done rfl
  case tries =>
    exact cp_must yes fun _ => cp_next (starOf_even _ _ _ yes) fun m => cp_got yes fun _ _ => cp_next (at'.hid (.piece _ _) _ _ _ _ yes) fun _ =>
      cp_next (at'.tries _ _ _ _ _ _ yes) fun _ => cp_done rfl
  case guessSi =>
    exact cp_got yes fun y e => cp_must yes fun _ => cp_next (at'.si y.1 (by simp [e]) _ _ yes) fun _ => cp_must yes fun _ => cp_done rfl
  case showSi => exact cp_got yes fun y e => cp_must yes fun _ => cp_next (at'.si y.1 (by simp [e]) _ _ yes) fun _ => cp_done rfl
  case opened x =>
    refine cp_got yes fun y _ => cp_got yes fun _ _ => cp_must yes fun _ => cp_next (cp_up (cq_each fun j => cq_map ?_)) fun _ =>
      cp_must yes fun _ => cp_got yes fun _ _ => cp_must yes fun _ => cp_done rfl
    exact cq_ite (fun _ => cq_pure fun _ _ r => r) fun _ => at'.base (.h (.image y.1 j (x j))) (by simp)
  case load =>
    exact cp_got yes fun _ _ => cp_got yes fun _ _ => cp_got yes fun _ _ => cp_got yes fun _ _ => cp_must yes fun _ =>
      cp_must yes fun _ => cp_must yes fun _ => cp_done rfl
  case name =>
    exact cp_got yes fun _ _ => cp_got yes fun _ _ => cp_must yes fun _ => cp_must yes fun _ =>
      cp_next (cp_mapM fun j => cp_ite (fun _ => cp_got yes fun _ _ => cp_next (cp_discard (starOf_even _ _ _ yes)) fun _ =>
        cp_next (cp_up (cq_via (at'.serve _ _) _)) fun _ => cp_same) fun _ => cp_same) fun _ => cp_must yes fun _ => cp_done rfl
  case request i _ _ _ =>
    exact cp_got yes fun _ _ => cp_got yes fun _ _ => cp_must yes fun _ => cp_must yes fun _ =>
      cp_next (cp_up (cq_via (at'.serve _ _) _)) fun _ => cp_done rfl
  case quit => exact cp_fail yes
theorem still (x : Op T) (p : Couple.still x) : Kept C' ld lv lv' h h' A s x := by
  cases x <;> first | exact at'.first _ rfl | exact at'.second _ rfl | simp [Couple.still] at p
end Atoms
end Rime.Estimates.Repair.Still.Keygen.Couple
