import Refine.MoulinMajorityFull.Proof.CheckBase
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.PackedShowGame
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
import MoulinMajority.Proof.Packed.SizeForms
open MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

theorem read_got_good (V : Dealt) (γ : ℕ → Broadcast G) {s j : ℕ} (hj : j < 2 * attemptGroups t) :
    MoulinMajority.read V (got t γ s j).2 = ((γ 11).word (t.slots * j + s)).1 := by
  simp [MoulinMajority.read, got, hj]
  exact mul_one _

theorem clear_words (V : Dealt) (γ : ℕ → Broadcast G) (clr : List moulin_majority_full.field.Fp) (ht0 : 0 < t.slots)
    (hc : clr.map fpOf = (List.range (t.slots * openedIn t 11)).map (fun x => ((γ 11).word x).1))
    {P L : ℕ} (hPL : P + L ≤ 2 * attemptGroups t) (hsh : 2 * attemptGroups t ≤ openedIn t 11) :
    ((clr.drop (t.slots * P)).take (t.slots * L)).map fpOf = outsOf t V γ .Good 11 P L := by
  have hlen : clr.length = t.slots * openedIn t 11 := by simpa using congrArg List.length hc
  have hkl : t.slots * P + t.slots * L ≤ clr.length := by rw [hlen, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  unfold outsOf
  apply List.ext_getElem (by simp; omega)
  intro y h1 h2
  simp only [List.length_map, List.length_range] at h2
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
  have hq : P + y / t.slots < 2 * attemptGroups t := by
    have : y / t.slots < L := Nat.div_lt_of_lt_mul h2
    omega
  rw [read_got_good V γ hq]
  have := List.getElem_of_eq hc (by simp; omega : t.slots * P + y < (clr.map fpOf).length)
  simp only [List.getElem_map, List.getElem_range] at this
  rw [this]
  congr 2
  rw [Nat.mul_add, Nat.add_assoc, Nat.div_add_mod]
end Refine.MoulinMajorityFull.Packed
