import Flurry.Proof.Plan
import Flurry.Proof.MaskHost
import Common.Basic
import Common.MLDSA
import Common.Oracle
import Common.Prog
import Common.OracleGames.Proof.Relabel
import Common.Laws
import Common.OracleGames.Proof.Law
import Common.OracleGames.Proof.Move
import Common.Dist
import Common.Tools.Mean
import Common.OracleGames.Proof.Mean
/-! # Rebase, part 1: a shift of the functions on keep by values of other oracles keeps the probability

The values of the functions of pairs on keep are uniform tags, drawn apart from the other oracles. Let each value at a
share F be read at F + d, where d is read from the other oracles and not from F. Then the distribution of all oracles stays. So a
bound at each fixed oracle, between a game and a game on the shifted oracle, bounds the probabilities. -/
noncomputable section
open Common
namespace Flurry.Rebase
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α : Type}

/-- The points of the functions on keep: the two parties, grp, r, the digests and the named party, and the share. -/
abbrev Pt (G : Setting) := (Party G × Party G × Bytes × Vouch G × (Party G → Dig) × Party G) × Share
abbrev Ora (G : Setting) := (z : Bytes ⊕ Own G) → Plain G z
def IsKeep : Bytes ⊕ Own G → Prop | .inr (.hidden _ _ (.keep ..)) => True | _ => False
/-- The oracle g1, with the values at keep taken from g2. -/
def merge (g1 : Ora G) (g2 : Pt G → Tag) : Ora G
  | .inr (.hidden i j (.keep l grp r ds F)) => g2 ((i, j, grp, r, ds, l), F)
  | z => g1 z
/-- The values of g at keep. -/
def tags (g : Ora G) (x : Pt G) : Tag :=
  g (.inr (.hidden x.1.1 x.1.2.1 (.keep x.1.2.2.2.2.2 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.2)))
abbrev Offset (G : Setting) := Party G × Party G × Bytes × Vouch G × (Party G → Dig) × Party G → Share
def plus (d : Offset G) (x : Pt G) : Pt G := (x.1, x.2 + d x.1)
/-- The oracle g with each value at keep read at its share plus d. -/
def shifted (d : Offset G) (g : Ora G) : Ora G := merge g (tags g ∘ plus d)
theorem merge_other (g1 : Ora G) (g2 : Pt G → Tag) (z : Bytes ⊕ Own G) (h : ¬ IsKeep z) : merge g1 g2 z = g1 z := by
  rcases z with y | (x | ⟨st, d⟩ | ⟨i, j, (_ | _ | _ | _ | _)⟩) <;> first | rfl | exact (h trivial).elim
theorem merge_merge (g1 : Ora G) (g2 g3 : Pt G → Tag) : merge (merge g1 g2) g3 = merge g1 g3 := by
  funext z; rcases z with y | (x | ⟨st, d⟩ | ⟨i, j, (_ | _ | _ | _ | _)⟩) <;> rfl
theorem tags_merge (g1 : Ora G) (g2 : Pt G → Tag) : tags (merge g1 g2) = g2 := rfl

/-- The tags on keep as a family of their own. -/
abbrev Both (G : Setting) := Two (Plain G) fun _ : Pt G => Tag
def place : Bytes ⊕ Own G → (Bytes ⊕ Own G) ⊕ Pt G
  | .inr (.hidden i j (.keep l grp r ds F)) => .inr ((i, j, grp, r, ds, l), F)
  | z => .inl z
def back : (z : Bytes ⊕ Own G) → Both G (place z) → Plain G z
  | .inl _, v => v
  | .inr (.g _), v => v
  | .inr (.pad ..), v => v
  | .inr (.hidden _ _ (.deal ..)), v => v
  | .inr (.hidden _ _ (.keep ..)), v => v
  | .inr (.hidden _ _ (.mask ..)), v => v
  | .inr (.hidden _ _ (.tag ..)), v => v
  | .inr (.hidden _ _ (.key ..)), v => v
theorem place_injective : Injective (place (G := G)) := by
  have inv : ∀ z : Bytes ⊕ Own G, Sum.elim id (fun x : Pt G => Sum.inr
      (Own.hidden x.1.1 x.1.2.1 (.keep x.1.2.2.2.2.2 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.2))) (place z) = z := fun z => by
    rcases z with y | (x | ⟨st, d⟩ | ⟨i, j, (_ | _ | _ | _ | _)⟩) <;> rfl
  exact LeftInverse.injective inv
theorem back_law (z : Bytes ⊕ Own G) :
    (laws plainLaw (fun _ : Pt G => unif Tag) (place z)).map (back z) = plainLaw z := by
  rcases z with y | (x | ⟨st, d⟩ | ⟨i, j, (_ | _ | _ | _ | _)⟩) <;> exact PMF.map_id _

section
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type}
theorem fixed_renamed (e : Z → Z') (m : (z : Z) → V' (e z) → V z) (g : (z : Z') → V' z) (p : Prog Z V α) :
    Common.fixed g (renamed e m p) = Common.fixed (fun z => m z (g (e z))) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => exact ih _
theorem fixed_keeps (ν' : (z : Z') → PMF (V' z)) (g : (z : Z) → V z) (q : Prog (Z ⊕ Z') (Two V V') α) (T : Tab V') :
    Common.fixed g (Prod.fst <$> q.serve (keeps ν') T) = lazy ν' (q.via (side g)) T := by
  induction q generalizing T with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b T)
  | ask c k ih =>
    cases c with
    | inl z => exact ih _ T
    | inr z =>
      change Common.fixed g (Prod.fst <$> (keeps ν' (.inr z) T).bind fun r => (k r.1).serve (keeps ν') r.2) =
        lazy ν' (.ask z fun v => (k v).via (side g)) T
      cases h : T z with
      | some v => rw [lazy_ask_some _ h, ← ih v T]; simp only [keeps, h]; rfl
      | none =>
        rw [lazy_ask_none _ h]; simp only [keeps, h]
        exact congrArg (ν' z).bind (funext fun v => ih v _)
theorem fixed_side (g : (z : Z) → V z) (g' : (z : Z') → V' z) (q : Prog (Z ⊕ Z') (Two V V') α) :
    Common.fixed g' (q.via (side g)) = Common.fixed (V := Two V V') (fun | .inl z => g z | .inr z => g' z) q := by
  induction q with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask c k ih => cases c <;> exact ih _
end
/-- The program on the tags alone, with all other calls answered by g1. -/
def onTags (g1 : Ora G) (p : Prog (Bytes ⊕ Own G) (Plain G) α) : Prog (Pt G) (fun _ => Tag) α :=
  (renamed (V' := Both G) place back p).via (side g1)
theorem fixed_onTags (g1 : Ora G) (g2 : Pt G → Tag) (p : Prog (Bytes ⊕ Own G) (Plain G) α) :
    Common.fixed g2 (onTags g1 p) = Common.fixed (merge g1 g2) p := by
  rw [onTags, fixed_side, fixed_renamed]
  congr 1; funext z; rcases z with y | (x | ⟨st, d⟩ | ⟨i, j, (_ | _ | _ | _ | _)⟩) <;> rfl
theorem lazy_split (p : Prog (Bytes ⊕ Own G) (Plain G) α) : lazy plainLaw p (fun _ => none) =
    lazy plainLaw (aside (fun _ : Pt G => unif Tag) (renamed (V' := Both G) place back p)) fun _ => none := by
  rw [← lazy_renamed place_injective back_law p (fun _ => none) (fun _ => none) fun _ => rfl]
  refine Eq.symm ((Common.moved _ _ _ _ _ _ _ _ _ _).trans ?_)
  congr 1; funext c; cases c <;> rfl
instance countable_plain (z : Bytes ⊕ Own G) : Countable (Plain G z) := by
  rcases z with y | ((_ | _ | _ | _ | _ | ⟨_, (_ | _ | _ | _ | _)⟩) | ⟨st, d⟩ | ⟨i, j, (_ | _ | _ | _ | _)⟩) <;> infer_instance

/-- A bound at each fixed oracle, against the shifted oracle, bounds the probabilities, if the shift reads no value at keep. -/
theorem chance_shift (δ : Ora G → Offset G) (hδ : ∀ g1 g2, δ (merge g1 g2) = δ g1)
    (p p' : Prog (Bytes ⊕ Own G) (Plain G) Prop)
    (h : ∀ g, mean (Common.fixed g p) ind ≤ mean (Common.fixed (shifted (δ g) g) p') ind) : chance p ≤ chance p' := by
  rw [chance, chance, lazy_split p, lazy_split p', ← mean_ind_true, ← mean_ind_true]
  refine averaged _ _ _ _ plainLaw _ _ ind ind fun g1 => ?_
  have he : Injective (plus (δ g1)) := fun x y e => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
    simp only [plus] at h1 h2
    exact Prod.ext h1 (by rw [h1] at h2; exact add_right_cancel h2)
  rw [aside, aside, fixed_keeps, fixed_keeps]
  change mean (lazy _ (onTags g1 p) _) ind ≤ mean (lazy _ (onTags g1 p') _) ind
  rw [← lazy_renamed (ν' := fun _ : Pt G => unif Tag) (m := fun _ v => v) he (fun _ => PMF.map_id _) (onTags g1 p')
    (fun _ => none) (fun _ => none) fun _ => rfl]
  refine averaged _ _ _ _ (fun _ : Pt G => unif Tag) _ _ ind ind fun g2 => ?_
  rw [fixed_renamed, fixed_onTags, fixed_onTags]
  have := h (merge g1 g2)
  rwa [shifted, hδ, merge_merge, tags_merge] at this
end Flurry.Rebase
