import RobustTables.Proof.Coded.RunGame
import RobustTables.Proof.Coded.RunNames
import RobustTables.Proof.Coded.Yields
import RobustTables.Proof.Ahead.Flat

/-! # The simulator on data along a whole run -/
noncomputable section
namespace RobustTables.Coded.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Checks Accounting holding only veil Mask)
open Adaptive.Records (Scheme)
open Firm Firm.Ledger
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}
open RobustTables.Ahead.Flattening (kept_left kept_some kept_none)

section General
variable {Q Q₁ Q₂ Q₃ Z₁ Z₂ σ τ υ α : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {R₃ : Q₃ → Type} {V₁ : Z₁ → Type} {V₂ : Z₂ → Type}
/-- Three hosts in a row are one host on the three states. -/
theorem serve_three (g : (x : Q) → σ → Prog Q₁ R₁ (R x × σ)) (k : (x : Q₁) → τ → Prog Q₂ R₂ (R₁ x × τ)) (l : (x : Q₂) → υ → Prog Q₃ R₃ (R₂ x × υ))
    (P : Prog Q R α) (s : σ) (t : τ) (u : υ) : ((P.serve g s).serve k t).serve l u = (fun r => (((r.1, r.2.1), r.2.2.1), r.2.2.2)) <$>
      P.serve (fun x (y : σ × τ × υ) => (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> ((g x y.1).serve k y.2.1).serve l y.2.2) (s, t, u) := by
  induction P using Prog.induction_do generalizing s t u with
  | hp a => rfl
  | hs β m f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih => simp only [serve_seq, serve_call, bind_map_left, _root_.map_bind, ih]
/-- The calls of two private families, one inside the other. -/
def nested : (z : Q ⊕ Z₁ ⊕ Z₂) → Prog ((Q ⊕ Z₁) ⊕ Z₂) (Two (Two R V₁) V₂) (Two R (Two V₁ V₂) z)
  | .inl z => call (R := Two (Two R V₁) V₂) (.inl (.inl z)) | .inr (.inl z) => call (R := Two (Two R V₁) V₂) (.inl (.inr z))
  | .inr (.inr z) => call (R := Two (Two R V₁) V₂) (.inr z)
theorem kept_nested (ν : (z : Z₁ ⊕ Z₂) → PMF (Two V₁ V₂ z)) (P : Prog (Q ⊕ Z₁ ⊕ Z₂) (Two R (Two V₁ V₂)) α) (T : Tab (Two V₁ V₂)) :
    Ahead.Flattening.kept ν P T = Ahead.Flattening.kept (fun z => ν (.inl z))
      (Ahead.Flattening.kept (fun z => ν (.inr z)) (P.via nested) fun z => T (.inr z)) fun z => T (.inl z) := by
  induction P generalizing T with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b T)
  | ask x k ih =>
    rcases x with x | z | z
    · exact congrArg (Prog.ask x) (funext fun v => ih v T)
    · show _ = Ahead.Flattening.kept _ (Ahead.Flattening.kept _ (.ask (.inl (.inr z)) fun v => (k v).via nested) _) _
      rw [kept_left]
      rcases e : T (.inl z) with _ | v
      · rw [kept_none _ _ e, kept_none _ _ (T := fun z => T (.inl z)) e]
        refine congrArg (Prog.draw _) (funext fun v => (ih v _).trans ?_)
        congr 1
        · congr 1; funext y; exact @update_of_ne _ _ (_) _ _ Sum.inr_ne_inl _ _
        · funext y
          by_cases c : y = z
          · subst c; exact (@update_self _ _ (_) _ _ _).trans (@update_self _ (fun z => Option (V₁ z)) _ y _ _).symm
          · rw [update_of_ne c]; exact @update_of_ne _ _ (_) _ _ (Sum.inl_injective.ne c) _ _
      · rw [kept_some _ _ e, kept_some _ _ (T := fun z => T (.inl z)) e]; exact ih v T
    · show _ = Ahead.Flattening.kept _ (Ahead.Flattening.kept _ (.ask (.inr z) fun v => (k v).via nested) _) _
      rcases e : T (.inr z) with _ | v
      · rw [kept_none _ _ e, kept_none _ _ (T := fun z => T (.inr z)) e]
        refine congrArg (Prog.draw _) (funext fun v => (ih v _).trans ?_)
        congr 1
        · congr 1
          funext y
          by_cases c : y = z
          · subst c; exact (@update_self _ _ (_) _ _ _).trans (@update_self _ (fun z => Option (V₂ z)) _ y _ _).symm
          · rw [update_of_ne c]; exact @update_of_ne _ _ (_) _ _ (Sum.inr_injective.ne c) _ _
        · funext y; exact @update_of_ne _ _ (_) _ _ Sum.inl_ne_inr _ _
      · rw [kept_some _ _ e, kept_some _ _ (T := fun z => T (.inr z)) e]; exact ih v T
theorem aside_nested (ν : (z : Z₁ ⊕ Z₂) → PMF (Two V₁ V₂ z)) (P : Prog (Q ⊕ Z₁ ⊕ Z₂) (Two R (Two V₁ V₂)) α) :
    aside ν P = aside (fun z => ν (.inl z)) (aside (fun z => ν (.inr z)) (P.via nested)) := kept_nested ν P _
theorem aside_same (ν : (z : Z₁) → PMF (V₁ z)) {P P' : Prog (Q ⊕ Z₁) (Two R V₁) α} (e : P.Same P') : (aside ν P).Same (aside ν P') := (e.serve _ _).map _
end General

theorem feigning_same (eager : Eager) (renames : Renames) (inputs : CodedInputs) {α : Type} (x : Prog (Inner Y C) Inner.Val α) :
    (aside (V' := Two Extra.Val Coded.Spot.Val) (fun | .inl z => z.law | .inr z => z.law) x).Same
      (aside Ledger.Extra.law (sample (unif (Y.Streams C)) >>= fun T => x.via (feignedBy T))) := by
  rw [aside_nested]
  let _ : ∀ s : Label Y C, Fintype s.Val := spotFintype
  have _ : ∀ s : Label Y C, Nonempty s.Val := spotNonempty
  refine (aside_same _ (eager_by eager (tabs Y C) _ spot_law _)).trans ?_
  refine (renames _ _ _ _ _ _ _ Ledger.Extra.law _ Extra.read Extra.back (Extra.read_injective inputs) Extra.law_back _).trans (.of_eq ?_)
  rw [via_bind, via_sample]
  congr 2
  funext T
  rw [via_via, via_via]
  congr 1
  funext z
  rcases z with z | ((_ | _ | _ | _ | _) | _) | z <;> rfl

theorem simSame_of (eager : Eager) (renames : Renames) (follows : Follows) (inputs : CodedInputs) (a : SimProve) (b : SimAnswer) (c : SimRest) : SimSame := by
  intro p X _ Y _ C C' α A ok
  rw [unsworn, RobustTables.Sworn.unsworn_eq]
  refine (feigning_same eager renames inputs _).trans (aside_same _ ?_)
  simp only [RobustTables.Sworn.core, via_bind, via_sample]
  refine (Prog.Same.sample_swap _ _ _).trans (.right _ fun k => ?_)
  simp only [decoded, RobustTables.Sworn.lowered, serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
  refine .right _ fun T => ?_
  have run := follows _ _ _ _ _ α _ _
    (fun x (y : ((X.Front × Set Item × Prop) × Oath Y C) × (Y.accounting C).veils.Said × Y.Γ.Book p.N) =>
      (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> (feignedSteps (feigned C' x y.1) y.2.1 y.2.2).via (feignedBy T))
    (fun x (y : ((X.Front × Set Item × Prop) × Y.Oath C) × (Y.accounting C).Log × Y.Γ.Book p.N) => (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$>
      RobustTables.Sworn.lowered (own (V := Ledger.Extra.Val)) ((decoding T x).serve (feigned' C') y.1) y.2.1 y.2.2)
    (fun y => (y.1.1, y.1.2.read T, y.2.1, y.2.2)) (fun y => (y.1.1, y.1.2, y.2.1.said, y.2.2)) (fun y => y.1.2.Good) (by
      rintro x ⟨⟨s, O⟩, L, k⟩ ⟨⟨s', O'⟩, L', k'⟩ good e
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      have : SimCall fun _ => True := fun p X _ Y _ C C' T x s O L k ok _ good => by
        by_cases h : IsProve x
        · exact a p X Y C C' T x s O L k ok h good
        by_cases h' : IsAnswer x
        · exact b p X Y C C' T x s O L k ok h' good
        · exact c p X Y C C' T x s O L k ok ⟨h, h'⟩ good
      obtain ⟨e, y⟩ := this p X Y C C' T x s O L' k ok trivial good
      exact ⟨by simpa only [Functor.map_map] using e, Yields.map_iff.2 y⟩)
    A ((({}, ∅, False), {}), fun _ _ _ => none, k) ((({}, ∅, False), {}), .start, k) nofun rfl
  have end' := run.map Prod.fst
  simp only [Functor.map_map, feignedSteps, via_serve] at end'
  rw [feignedSteps, serve_three, serve_via, serve_three]
  simp only [via_map, via_serve, Functor.map_map, bind_pure_comp]
  exact end'

end RobustTables.Coded.Sworn
