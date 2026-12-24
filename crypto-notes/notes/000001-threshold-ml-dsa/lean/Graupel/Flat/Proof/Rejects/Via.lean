import Graupel.Flat.Proof.Plan.Lower
import Graupel.Proof.SignTableVia
/-! # Flat Graupel: the steps of an early attempt under a change of route -/
noncomputable section
namespace Graupel.Flat.Signer.Rejecting
open Classical Function Common Graupel.Proof
open Graupel.Proof.Sign (Caps Cover)
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (C : Caps) (G : Given)

section
variable (up : (z : Inner) → Prog Q R z.Ans)
theorem via_read (set y) : (read call set y).via up = read up set y := by
  unfold read; cases set y; exacts [via_call .., rfl]
theorem via_reading (z set) : (reading call z set).via up = reading up z set := by
  rcases z with (y | _) | z
  exacts [via_read .., via_call .., via_call ..]
end
variable (r : (x : Q) → Prog Q' R' (R x)) (H : Bytes → Prog Q R Out)
theorem via_firstPick (o) : (firstPick H o).via r = firstPick (fun y => (H y).via r) o := by
  simp only [firstPick, via_bind, via_map, via_pure, via_each]
theorem via_blind (d) : (blind G H d).via r = blind G (fun y => (H y).via r) d := by
  simp only [blind, pick, via_bind, via_each, via_firstPick]
  refine congrArg _ (funext fun p => ?_)
  cases p; exacts [rfl, via_map ..]
theorem via_telling (other : Try → Prog Q R (Option (Fin P4 × Try))) (d x) :
    (telling other d x).via r = telling (fun d => (other d).via r) d x := by
  unfold telling; dsimp only; split_ifs <;> rfl
theorem via_closing (x : Close) (d) (p : PMF x.Symbols) (masks) (s : σ) :
    (closing C x d (fun _ => (·, s) <$> sample p) masks s : Prog Q R _).via r =
      closing C x d (fun _ => (·, s) <$> sample p) masks s := by
  unfold closing; cases d.held
  · rfl
  · simp only [Option.elim]; split_ifs <;> rfl
theorem via_unlocked (M shut x d) (s : σ) : (unlocked C M shut x d s : Prog Q R _).via r = unlocked C M shut x d s := by
  unfold unlocked; split_ifs
  · exact congrArg (Prog.draw _) (funext fun uk => via_closing ..)
  · exact via_closing ..
theorem via_forges (pk freed o) : (forges pk H freed o).via r = forges pk (fun y => (H y).via r) freed o := by
  rcases o with _ | f
  · rfl
  · simp only [forges, Option.elim, via_bind, via_pure, Sign.Table.via_digest, Sign.Table.via_verify]
end Graupel.Flat.Signer.Rejecting
