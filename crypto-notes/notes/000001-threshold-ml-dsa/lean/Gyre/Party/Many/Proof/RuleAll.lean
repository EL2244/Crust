import Gyre.Party.Many.Proof.RuleTop
import Gyre.Party.Many.Proof.RuleMix
import Gyre.Party.Many.Proof.RuleDraw
import Gyre.Party.Many.Proof.RuleAhead
import Gyre.Party.Many.Proof.RuleHideTop
import Gyre.Party.Many.Proof.RuleClose
/-! # Seeds against quantum queries -/
namespace Gyre.Party.Many.Seeds.Lifted
open Common

theorem seedsByEach : Drawn.SeedsByEach := seedsBy_of begins mixes draws ahead (hidden_of draws) closes
/-- A delivery to one process is a move beside the hash. -/
theorem feeds_le {p} (n) (x : Move p) : (x.feeds n).toNat ≤ (!(x matches .hash _)).toNat := by
  cases x <;> first | exact Bool.toNat_le _ | exact Nat.zero_le _
theorem feeds_of {p α} {P : Run p α} {a c : ℕ} (h : Law.Calls (fun y => !(y matches .hash _)) P a) (l : a ≤ c) (n) : Law.Calls (Move.feeds n) P c := by
  induction P generalizing a c with
  | ret => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => have := feeds_le n x; exact ⟨this.trans (h.1.trans l), fun r => ih r (h.2 r) ((Nat.sub_le_sub_left this _).trans (Nat.sub_le_sub_right l _))⟩
theorem seedsBy : Drawn.SeedsBy := fun p κ K H E Ends dec wide NG N 𝒜 a x e hN ha pos hides =>
  seedsByEach p κ K H E Ends dec wide NG N 𝒜 a x e hN (fun k => feeds_of (hides k).1 (by omega)) pos hides
end Gyre.Party.Many.Seeds.Lifted
