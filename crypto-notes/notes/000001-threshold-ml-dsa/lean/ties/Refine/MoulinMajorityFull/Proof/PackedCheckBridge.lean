import Refine.MoulinMajorityFull.Proof.PackedRunCheckFits
import MoulinMajority.Proof.Packed.SizeForms
open MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Finset

variable {G : Setup}

def coinList (t : MoulinMajority.Task G) (i : Party G) (n : ℕ) (o : PartyState G) : Vals :=
  if n = 0 then cat (8, 0) (narrow (ch t (vals t i o) true 0, 0))
    (narrow (ch t (vals t i o) true 8, (wide (skip (0, 2816 * t.candidates + 16) (Packed.points t i o true))).2))
  else narrow (ch t (vals t i o) true (8 * n + 8), 0)

theorem fit12 {t : MoulinMajority.Task G} (ht : Ok t) {l₁ : Party G → Vals} (hcut : ∀ j ∈ t.dealers, l₁ j = cut (16, 16) (l₁ j)) :
    if (Check.Cols G.point t.dealers t.f 8 fun j g => (l₁ j g).1) ∧
        (Check.Cols G.point t.dealers t.f 8 fun j g => (l₁ j (8 + g)).1) ∧ (Check.Cols G.point t.dealers t.f 16 fun j g => (l₁ j g).2)
    then ∃ c0, fit G.point t.dealers.toFinset t.f l₁ = some c0 ∧
      wide (c0 0) = (Check.quadAt (zp t l₁ 0) 0, coordsq.symm fun c => zq t l₁ c) ∧ quad (c0 0) 8 = Check.quadAt (zp t l₁ 8) 0
    else fit G.point t.dealers.toFinset t.f l₁ = none := by
  exact fit12' ht hcut

theorem fit14 {t : MoulinMajority.Task G} (ht : Ok t) {l₃ : Party G → Vals} (hcut : ∀ j ∈ t.dealers, l₃ j = cut (8, 0) (l₃ j)) :
    if Check.Cols G.point t.dealers t.f 8 fun j g => (l₃ j g).1
    then ∃ c1, fit G.point t.dealers.toFinset t.f l₃ = some c1 ∧
      (wide (c1 0)).1 = Check.quadAt (fun g => Check.zeroOf G.point t.dealers t.f fun j => (l₃ j g).1) 0
    else fit G.point t.dealers.toFinset t.f l₃ = none := by
  exact fit14' ht hcut
end Refine.MoulinMajorityFull.Packed
