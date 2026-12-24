import Refine.Frazil.Proof.Joined.Plan.Wide
import Refine.Frazil.Proof.Batch.Parts
/-! # What the program holds of nonces and kits -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region)
open Refine.SeedEngine.Batch.Build (word vec snoc Built Extends Has May Call readyOf)
open frazil.batch (Builder Lift Nonces Kits)
open frazil.profile (Profile)
open Refine.Frazil.Batch (ofNonces ofKits shownOf piecesOf)
variable {c c' : Program}

/-- The nonces of count attempts, which stand after round D. -/
structure NoncesAt (c : Program) (p : Profile) (D count : ℕ) (x : Nonces) : Prop where
  both : Wired c.plan x.x (.Z (Script.word (ringBits p 0))) (2816 * count) D ∧ IsOp c.plan x.x .Given ∧ Read c.plan x.x.val
  key : IsWire c.plan x.key.val (.Z (Script.word (ringBits p 0))) 2816 ∧ IsOp c.plan x.key .Given
  minus : IsWire c.plan x.minus.val (.Z (Script.word (ringBits p 0))) (256 * count) ∧ IsOp c.plan x.minus .Given
  lifts : 1 ≤ D ∧ ∀ a < 2, ∀ l ∈ ofNonces x a, Lft c (places a * count) D l
  shown : ∃ r, Told c.plan x.shown (.Z (Script.word (ringBits p 0))) (256 * count) r
  early : Wired c.plan x.key (.Z (Script.word (ringBits p 0))) 2816 0 ∧ Wired c.plan x.minus (.Z (Script.word (ringBits p 0))) (256 * count) 0
  added : ∀ a < 2, (∀ e ∈ shownOf x a, Told c.plan e .Bit (places a * count) D) ∧ ∀ u ∈ (piecesOf x a).zipIdx, Piece c u.1 (places a * count) (u.2 % p.n.val)
theorem Goes.nonces {p D count x} (g : Goes c c') (h : NoncesAt c p D count x) : NoncesAt c' p D count x :=
  have G := g.grows
  ⟨⟨G.wired h.both.1, G.isOp h.both.2.1, G.read h.both.2.2⟩, ⟨G.isWire h.key.1, G.isOp h.key.2⟩, ⟨G.isWire h.minus.1, G.isOp h.minus.2⟩,
    ⟨h.lifts.1, fun a ha l hl => g.lft (h.lifts.2 a ha l hl)⟩, h.shown.imp fun _ => G.told, ⟨G.wired h.early.1, G.wired h.early.2⟩,
    fun a ha => ⟨fun e he => G.told ((h.added a ha).1 e he), fun u hu => g.piece ((h.added a ha).2 u hu)⟩⟩
/-- The kits on these lanes. -/
structure KitsAt (c : Program) (lanes : ℕ) (x : Kits) : Prop where
  covered : IsOp c.plan x.covered .Given ∧ ∃ r, 1 ≤ r ∧ Wired c.plan x.covered (.Z 22#usize) lanes r ∧ ∀ l ∈ ofKits x, Lft c lanes r l
  shown : ∃ r, Told c.plan x.shown (.Z 22#usize) lanes r
  verdicts : ∀ w ∈ x.verdicts.val, (∃ r, Live c w .Bit lanes r) ∧ Kept c.plan w ∧ Marked c.plan w
theorem Goes.kits {lanes x} (g : Goes c c') (h : KitsAt c lanes x) : KitsAt c' lanes x :=
  have G := g.grows
  ⟨⟨G.isOp h.covered.1, let ⟨r, a, b, d⟩ := h.covered.2; ⟨r, a, G.wired b, fun l hl => g.lft (d l hl)⟩⟩, h.shown.imp fun _ => G.told,
    fun w hw => let ⟨a, b, d⟩ := h.verdicts w hw; ⟨a.imp fun _ => g.live, G.kept b, G.marked d⟩⟩

end Refine.Frazil.Joined
