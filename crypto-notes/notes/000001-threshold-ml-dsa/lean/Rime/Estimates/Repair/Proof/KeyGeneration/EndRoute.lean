import Common.Hops.Proof.On
import Rime.Estimates.Repair.Proof.KeyGeneration.EndSpec
import Rime.Estimates.Repair.Proof.KeyGeneration.EndTwin
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Ending
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type}
abbrev Both (T : Signer G) : (Ora T ⊕ Cell G) ⊕ Dealt.Ora T → Type := Two (Below T) Dealt.Ora.Ans
abbrev bothLaw (T : Signer G) := laws (V₀ := Below T) (V := Dealt.Ora.Ans (T := T)) (laws Ora.law Cell.law) Dealt.Ora.law
def spot : (z : Ora T ⊕ Cell G) → (y : _) × (Both T y → Below T z)
  | .inl (.s x) => ⟨.inr (.s x), id⟩
  | .inl (.f y) => ⟨.inr (.f y), id⟩
  | .inr (.own a (.id c l)) => ⟨.inl (.inr (.own a (.id c l))), id⟩
  | .inr (.own a u) => ⟨.inr (.own a u), id⟩
  | .inr (.both a j (.id c l)) => ⟨.inl (.inr (.both a j (.id c l))), id⟩
  | .inr (.both a j u) => ⟨.inr (.pair a j u), id⟩
  | z => ⟨.inl z, id⟩
def given : Ora T ⊕ Cell G → Bool
  | .inl (.s _) | .inl (.f _) => true
  | .inr (.own _ (.id ..)) | .inr (.both _ _ (.id ..)) => false
  | .inr (.own ..) | .inr (.both ..) => true
  | _ => false
def back : (Ora T ⊕ Cell G) ⊕ Dealt.Ora T → Ora T ⊕ Cell G
  | .inl z => z | .inr (.s x) => .inl (.s x) | .inr (.f y) => .inl (.f y)
  | .inr (.own a u) => .inr (.own a u) | .inr (.pair a j u) => .inr (.both a j u)
theorem back_spot (z : Ora T ⊕ Cell G) : back (spot z).1 = z := by unfold spot; split <;> rfl
def moved (z : Ora T ⊕ Cell G) : Prog _ (Both T) (Below T z) := (spot z).2 <$> call (spot z).1
theorem moved_keeps (tl : Tools) (p : Low T Bool) : lazy (bothLaw T) (p.via moved) (fun _ => none) =
    lazy (laws Ora.law Cell.law) p fun _ => none :=
  tl.tables.1 _ _ Bool (Below T) (Both T) (laws Ora.law Cell.law) (bothLaw T) (fun z => (spot z).1) (fun z => (spot z).2) p
    (LeftInverse.injective back_spot) fun z => by
      rcases z with z | z <;> cases z <;> first | exact PMF.map_id _ | (rename_i u; cases u <;> exact PMF.map_id _)
theorem moved_noDraw (z : Ora T ⊕ Cell G) : NoDraw (moved z) := noDraw_map _ (noDraw_call _)
structure Link (g₁ g₂ : (z : _) → Below T z) (g₃ : (z : Dealt.Ora T) → z.Ans) : Prop where
  rest : ∀ z, given z = false → g₁ z = g₂ z
  s : ∀ x, g₁ (.inl (.s x)) = g₃ (.s x)
  f : ∀ y, g₁ (.inl (.f y)) = g₃ (.f y)
  own : ∀ a u, given (T := T) (.inr (.own a u)) → g₁ (.inr (.own a u)) = g₃ (.own a u)
  both : ∀ a j u, given (T := T) (.inr (.both a j u)) → g₁ (.inr (.both a j u)) = g₃ (.pair a j u)
theorem link (g : (z : _) → Both T z) :
    Link (fun z => Hop.eval g (moved z)) (fun z => g (.inl z)) fun z => g (.inr z) := by
  refine ⟨fun z h => ?_, fun _ => rfl, fun _ => rfl, fun a u h => ?_, fun a j u h => ?_⟩
  · rcases z with z | z <;> cases z <;> first | rfl | (rename_i u; cases u <;> first | rfl | cases h) | cases h
  · cases u <;> first | rfl | cases h
  · cases u <;> first | rfl | cases h

variable (C' : PieceSet G)
def ran (g : (z : _) → Both T z) (p : End T α) (d : Dealt.State T) : PMF (α × Dealt.State T) :=
  fixed g (p.serve (Hop.under (Below T) (Dealt.answer C')) d)
variable (g : (z : _) → Both T z) (d : Dealt.State T)
theorem ran_pure (a : α) : ran C' g (pure a) d = .pure (a, d) := rfl
theorem ran_bind (p : End T α) (f : α → End T β) : ran C' g (p >>= f) d = (ran C' g p d).bind fun r => ran C' g (f r.1) r.2 := by
  unfold ran; rw [← fixed_bind]; exact congrArg _ (Law.serve_bind ..)
theorem ran_map (p : End T α) (f : α → β) : ran C' g (f <$> p) d = (ran C' g p d).map fun r => (f r.1, r.2) := ran_bind ..
theorem ran_side (p : Low T α) : ran C' g (side p) d = (fixed (fun z => g (.inl z)) p).map (·, d) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, d) a).symm
  | draw q k ih => exact (congrArg _ (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact ih _
theorem ran_down (x : Dealt.Call T) : ran C' g (down x) d = fixed (fun z => g (.inr z)) (Dealt.answer C' x d) := by
  have : (down x).serve (Hop.under (Below T) (Dealt.answer C')) d = second (Dealt.answer C' x d) := bind_pure (second _)
  unfold ran; rw [this]; exact fixed_via g (fun _ => noDraw_call _) _
end Rime.Estimates.Repair.Still.Keygen.Ending
