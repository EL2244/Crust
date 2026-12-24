import Refine.RimeEarned.Proof.Groups.Deal.Dealer
/-! # The deal, for the dealer and for a party -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
omit [rime_earned.Ext] in
theorem deals_all : Deals := fun _ C => ⟨⟨Deal.Kept _, Deal.IsDigest, Deal.IsReceiver _⟩, Deal.ask_spec C, Deal.new_spec C,
  fun _ _ i h => Deal.drawn_call h i, fun _ _ v _ h hl => Deal.finish_spec C h v hl, fun _ _ b host h => Deal.take_spec C h b host,
  fun _ _ => ⟨rfl, rfl⟩⟩
end Refine.RimeEarned.Groups
