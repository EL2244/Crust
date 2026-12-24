import Refine.RimeEarned.Proof.Session.Middle.Refine
import Refine.RimeEarned.Proof.Session.Middle.Reveal
/-! # Refine and Reveal -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {y : process.Process} {p : Process}
theorem refine_spec (C : Laws φ) (hy : IsProcess y p) (account) {u d f F} (b : Slice U8) (hu : IsOpened u d) (hF : IsFile f F)
    (hf : Fit p d.owner) (hk : F.Fits d.owner.gid d.owner.ρ) : session.Opened.refine u y account f b
      ⦃ (Ends (IsRefined False) u · (d.refine φ p (bytes account.val) F (bytes b.val)).1) ⦄ :=
  Middle.refine_spec C hy account b hu hF hf hk
theorem reveal_spec (C : Laws φ) (hy : IsProcess y p) (account) {u d} (gid) (ctx msg b : Slice U8) (hu : IsRefined False u d)
    (hf : Fit p d.owner) (hb : b.length < 2 ^ 31) : session.Refined.reveal u y account gid ctx msg b ⦃ (Ends IsRevealed u ·
      (d.reveal φ p (bytes account.val) (bytes gid.val) (bytes ctx.val) (bytes msg.val) (bytes b.val)).1) ⦄ :=
  Middle.reveal_spec C hy account gid ctx msg b hu hf hb
end Refine.RimeEarned
