import Cost.Proof.Range.SeedPlan
import Cost.Proof.Range.Held
/-! # The layer for seeds has the law of `toBase` -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range.Seeds
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Cost.Nilas (ex_if ex_then ex_opt ex_pure size_fn size_nat code_pair code_some code_of_sized sized_of_code)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_sf)
open RangeKeys.Sampler (Blocks dealing)
open Circuit Shape
variable {G : Setting} {X : Full.Dealing G}
abbrev Answer (X : Full.Dealing G) : Draw G → Type := fun _ => X.Bits × (Fin 17 → Fq)
def heldBy : (z : Move G ⊕ Full.Own G X) → Drawn G X → Prog (Move G ⊕ Draw G) (Two Move.Reply (Answer X)) (Two Move.Reply Full.Own.Ans z × Drawn G X)
  | .inl m, T => (·, T) <$> call (R := Two Move.Reply (Answer X)) (.inl m)
  | .inr (.draw e σ), T => (·, T) <$> call (R := Two Move.Reply (Answer X)) (.inr ⟨e, σ⟩)
  | .inr z, T => (T z).elim ((fun v => (v, update T z (some v))) <$> sample (Full.Own.law z)) fun v => pure (v, T)
def joined (T : Drawn G X) (S : (z : Draw G) → Option (Answer X z)) : Drawn G X | .draw e σ => S ⟨e, σ⟩ | z => T z
theorem held_joined {α : Type} (p : Full.Lower G X α) : ∀ T S, Prod.fst <$> p.serve (keeps (V := Move.Reply) Full.Own.law) (joined T S) =
    (fun y => y.1.1) <$> (p.serve heldBy T).serve (keeps (V := Move.Reply) fun z : Draw G => unif (Answer X z)) S := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | draw l f ih => exact fun T S => congrArg _ (funext fun b => ih b T S)
  | ask x f ih =>
    intro T S
    have own (z : Full.Own G X) (h : ∀ e σ, z ≠ .draw e σ) (v) : update (joined T S) z v = joined (update T z v) S := funext fun y => by
      by_cases e : y = z
      · subst e; cases y <;> first | exact absurd rfl (h _ _) | simp only [joined, update_self]
      · rw [update_of_ne e]; cases y <;> simp only [joined, update_of_ne e]
    have cm (e σ v) : update (joined T S) (.draw e σ) v = joined T (update S ⟨e, σ⟩ v) := funext fun y => by
      by_cases u : y = .draw e σ
      · subst u; exact (update_self ..).trans (update_self (Draw.mk e σ) v S).symm
      · rw [update_of_ne u]
        cases y with
        | draw e' σ' => exact (update_of_ne (a := Draw.mk e' σ') (fun w => u (congrArg (fun z : Draw G => Full.Own.draw z.e z.σ) (show Draw.mk e' σ' = Draw.mk e σ from w))) v S).symm
        | _ => rfl
    rcases x with m | ⟨e, σ⟩ | e | ⟨κ, i⟩ | ⟨e, x⟩
    · exact congrArg _ (funext fun y => ih y T S)
    · change _ <$> Prog.bind (keeps _ (.inr (Full.Own.draw e σ)) _) _ = _ <$> Prog.bind (keeps _ (.inr (Draw.mk e σ)) _) _
      rw [keeps_own, keeps_own, joined]
      cases S ⟨e, σ⟩ with
      | some v => exact ih v T S
      | none => exact congrArg _ (funext fun v => (congrArg (fun U => Prod.fst <$> (f v).serve _ U) (cm ..)).trans (ih v T _))
    all_goals
      change _ <$> Prog.bind (keeps _ (.inr _) _) _ = _ <$> (Prog.bind ((T _).elim _ _) _).serve _ _
      rw [keeps_own]; simp only [joined]
      cases T _ with
      | some v => exact ih v T S
      | none => exact congrArg _ (funext fun v => (congrArg (fun U => Prod.fst <$> (f v).serve _ U) (own _ (by rintro _ _ ⟨⟩) _)).trans (ih v _ S))
theorem held_eq {r k} : held = heldBy (X := dealing G r k) := funext fun z => funext fun T => by rcases z with _ | _ | _ | _ | _ <;> rfl
theorem layerLaw : LayerLaw := fun G r k E S A i => .of_eq (by
  have e : (fun _ => none : Drawn G (dealing G r k)) = joined (fun _ => none) fun _ => none := funext fun z => by cases z <;> rfl
  have e' : (layer E S).run A i = (fun y => y.1) <$> (Prod.fst <$> (A i).serve (Full.plays E) ⟨fun _ _ => none, fun _ _ => none, ∅, fun _ => none⟩).serve held fun _ => none := by
    rw [Common.serve_map, Common.serve_serve_pair, Functor.map_map, Functor.map_map]
    rfl
  rw [e', held_eq, Full.toBase, aside, aside]
  refine (congrArg (fun T => Prod.fst <$> Prog.serve _ _ T) e).trans ((held_joined ..).trans ?_)
  exact ((congrArg (Prod.fst <$> ·) (Common.serve_map _ _ Prod.fst _)).trans (Functor.map_map ..)).symm)
end Cost.Range.Seeds
