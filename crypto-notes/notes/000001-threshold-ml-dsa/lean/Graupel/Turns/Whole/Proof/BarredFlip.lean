import Graupel.Turns.Crew.Proof.MasksEntry
import Graupel.Turns.Whole.Proof.BarredPlan
/-! # Graupel with tokens: strings that are drawn as masked openers -/
noncomputable section
namespace Graupel.Turns.Whole.Barred.Masks
export Crew.Masks (Spot xor_comm' xor_twice avg_xor fixed_replies fixed_via fixed_still each_grows each_local gatePiece approvalOf
  listed pieces mem_pieces pair_inj listed_update one_key fixed_each below_of_eq fixed_play)
open Classical Function Common Common.Hop
open scoped ENNReal
abbrev ownAt (x : Spot) : Cells := .inr (.inl (.own x.1 x.2))
/-- A call of a cell, or a request to mask an opener by the string of a spot. -/
abbrev Flip := Cells ⊕ Spot × Opener
abbrev Flip.Ans : Flip → Type := Two Cells.Ans fun _ => Opener
def plain : (c : Flip) → Here c.Ans | .inl c => call c | .inr (x, r) => xor r <$> ownCell (.own x.1 x.2)
/-- For each spot that was read, what its cell hides. -/
abbrev Flips := Spot → Option Opener
/-- The string of a spot that was not read is sent as the masked opener, and later reads add the opener. -/
def flip : (c : Flip) → Flips → Here (c.Ans × Flips)
  | .inl (.inr (.inl (.own x a))), f =>
    (fun y => (xor y ((f (x, a)).getD 0), update f (x, a) (some ((f (x, a)).getD 0)))) <$> ownCell (.own x a)
  | .inl c, f => (·, f) <$> call c
  | .inr (x, r), f => (fun y => ((f x).elim y fun h => xor r (xor y h), update f x (some ((f x).getD r)))) <$> ownCell (.own x.1 x.2)
structure Flipped (T T' : Tab Cells.Ans) (f : Flips) : Prop where
  other : ∀ c, (∀ x, c ≠ ownAt x) → T c = T' c
  new : ∀ x, f x = none → T (ownAt x) = none ∧ T' (ownAt x) = none
  old : ∀ x h, f x = some h → ∃ v : Opener, T' (ownAt x) = some v ∧ T (ownAt x) = some (xor v h)
theorem ownAt_ne {x y : Spot} (h : y ≠ x) : ownAt y ≠ ownAt x := fun e => h (by
  obtain ⟨a, b⟩ := Crew.Private.own.inj (Sum.inl.inj (Sum.inr.inj e)); exact Prod.ext a b)
theorem Flipped.put {T T' f} (r : Flipped T T' f) (x : Spot) (v h : Opener) :
    Flipped (update T (ownAt x) (some (xor v h))) (update T' (ownAt x) (some v)) (update f x (some h)) := by
  refine ⟨fun c u => by rw [update_of_ne (u x), update_of_ne (u x), r.other c u], fun y u => ?_, fun y k u => ?_⟩ <;>
    by_cases e : y = x
  · subst e; simp at u
  · rw [update_of_ne e] at u; rw [update_of_ne (ownAt_ne e), update_of_ne (ownAt_ne e)]; exact r.new y u
  · subst e; rw [update_self] at u; cases u; exact ⟨v, update_self .., update_self ..⟩
  · rw [update_of_ne e] at u; rw [update_of_ne (ownAt_ne e), update_of_ne (ownAt_ne e)]; exact r.old y k u
theorem flip_eq (p : Prog Flip Flip.Ans Bool) : ∀ T T' f, Flipped T T' f →
    lazy Cells.dist (p.via plain) T true = lazy Cells.dist (p.serve flip f >>= fun r => pure r.1) T' true := by
  induction p with
  | ret b => exact fun _ _ _ _ => rfl
  | draw q k ih => exact fun T T' f r => (bind_true ..).trans ((congrArg _ (funext fun b => ih b T T' f r)).trans (bind_true ..).symm)
  | ask c k ih =>
    intro T T' f r
    have read (x : Spot) (k : Opener → Prog Flip Flip.Ans Bool) (ih : ∀ y T T' f, Flipped T T' f →
        lazy Cells.dist ((k y).via plain) T true = lazy Cells.dist ((k y).serve flip f >>= fun r => pure r.1) T' true)
        (o : Opener) (out : Opener → Opener) (val : Opener → Opener) (old : ∀ h v, f x = some h → val v = out (xor v h))
        (new : f x = none → ∀ v, val v = out (xor v o)) :
        lazy Cells.dist (.ask (ownAt x) fun y => (k (out y)).via plain) T true = lazy Cells.dist (.ask (ownAt x) fun y =>
          (k (val y)).serve flip (update f x (some ((f x).getD o))) >>= fun r => pure r.1) T' true := by
      cases e : f x with
      | some h =>
        obtain ⟨v, a, b⟩ := r.old x h e
        rw [lazy_ask_some _ b, lazy_ask_some _ a, old h v e, Option.getD_some, ← e, update_eq_self]
        exact ih _ _ _ _ r
      | none =>
        obtain ⟨a, b⟩ := r.new x e
        rw [lazy_ask_none _ a, lazy_ask_none _ b, bind_true, bind_true]
        refine (avg_xor o _).symm.trans (congrArg _ (funext fun v => ?_))
        rw [new e v]; exact ih _ _ _ _ (r.put x v o)
    rcases c with c | ⟨x, o⟩
    · by_cases own : ∃ x, c = ownAt x
      · obtain ⟨x, rfl⟩ := own
        exact read x k ih 0 id (fun y => xor y ((f x).getD 0)) (fun h v e => by rw [e]; rfl) fun e v => by rw [e]; rfl
      · have no (x) : c ≠ ownAt x := fun e => own ⟨x, e⟩
        have e : flip (.inl c) f = (·, f) <$> call c := by
          rcases c with _ | (_ | _ | ⟨x, a⟩) | _ <;> first | rfl | exact (no (x, a) rfl).elim
        show lazy _ (.ask c fun y => (k y).via plain) T true = lazy _ ((flip (.inl c) f >>= _) >>= _) T' true
        rw [e]
        show _ = lazy _ (.ask c fun y => (k y).serve flip f >>= fun r => pure r.1) T' true
        have same := r.other c no
        cases h : T c with
        | some v => rw [lazy_ask_some _ h, lazy_ask_some _ (same ▸ h)]; exact ih v _ _ _ r
        | none =>
          rw [lazy_ask_none _ h, lazy_ask_none _ (same ▸ h), bind_true, bind_true]
          refine congrArg _ (funext fun v => ih v _ _ _ ⟨fun c' u => ?_, fun x u => ?_, fun x h u => ?_⟩)
          · by_cases e : c' = c
            · subst e; rw [update_self, update_self]
            · rw [update_of_ne e, update_of_ne e, r.other c' u]
          · rw [update_of_ne (no x).symm, update_of_ne (no x).symm]; exact r.new x u
          · rw [update_of_ne (no x).symm, update_of_ne (no x).symm]; exact r.old x h u
    · exact read x k ih o (xor o) (fun y => (f x).elim y fun h => xor o (xor y h)) (fun h v e => by rw [e]; rfl)
        fun e v => by rw [e, xor_comm' o, xor_twice]; rfl
end Graupel.Turns.Whole.Barred.Masks
