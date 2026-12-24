import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.PackedDeal
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandVals
open MoulinMajority.Packed
open moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
open MoulinMajority.Check (le_per_mul)
variable {G : Setup} {t : MoulinMajority.Task G}
  {n : ℕ}

theorem cover_of_show {l : List Reveal} {r : Broadcast G} (hflat : flat l = opensIn t r n) {i : ℕ}
    (hi : i < l.length) {y : ℕ} (hy : y < (l[i]).covers.val.length) :
    ((l[i]).covers.val[y]).val = coverOf t r n ((flat (l.take i)).length + y) := by
  have hpre := flat_take_succ l hi
  have hlt : (flat (l.take i)).length + y < (flat (l.take (i + 1))).length := by rw [hpre]; simp; omega
  have a1 : (flat (l.take (i + 1)))[(flat (l.take i)).length + y]'hlt = ((l[i]).kind, ((l[i]).covers.val[y]).val) := by
    simp only [hpre]; rw [List.getElem_append_right (by omega)]; simp
  have a2 := List.getElem_of_eq (flat_take_prefix l (i + 1)) hlt
  rw [List.getElem_take] at a2
  have e2 : (flat l)[(flat (l.take i)).length + y]'(by have := flat_take_le l (i + 1); omega) =
      (kindAt t r n ((flat (l.take i)).length + y), coverOf t r n ((flat (l.take i)).length + y)) := by
    simp only [hflat, opensIn, List.getElem_map, List.getElem_range]
  rw [← a2, a1] at e2
  exact (congrArg Prod.snd e2)
theorem sum_lens {l : List Reveal} {r : Broadcast G} (ht : Ok t) (h3 : 3 ≤ n) (h11 : n ≤ 11)
    (hflat : flat l = opensIn t r n) : (l.map (·.covers.val.length)).sum = openedIn t n := by
  rw [← (sides_round ht r h3 h11).2, ← hflat]
  simp [flat, List.length_flatMap]

theorem kindOf_nx {n j : ℕ} (h : kindOf t n j = .Nx) : n = 6 ∧ j < polysPerVector t := by
  unfold kindOf at h; split_ifs at h with h1 h2 h3 <;> first | exact h3 | cases h
theorem kindOf_tie {n j : ℕ} (h : kindOf t n j = .Tie) : n = 11 ∧ 2 * attemptGroups t ≤ j := by
  unfold kindOf at h; split_ifs at h with h1 h2 h3 h4 h5 <;> first | exact ⟨h4, h5⟩ | cases h
theorem cover_tied (ht : Ok t) (r : Broadcast G) {n j : ℕ} (hn : 3 ≤ n ∧ n ≤ 11) (hj : j < openedIn t n)
    (hk : kindOf t n j = .Nx ∨ kindOf t n j = .Tie) :
    Packed.width t * mixing t ≤ coverOf t r n j ∧ coverOf t r n j < Packed.width t * (mixing t + tied t) := by
  have F := ht.facts
  have hW : 0 < Packed.width t := by
    obtain ⟨⟨-, hk2, -, hd, -, -⟩, -⟩ := sized ht
    unfold Packed.width; unfold deg at hd; omega
  have htied : 11 * polysPerUnit t * t.candidates + 242 * attemptGroups t ≤ Packed.width t * tied t := by
    unfold tied; exact le_per_mul _ _ hW
  have hm : Packed.width t * (mixing t + tied t) = Packed.width t * mixing t + Packed.width t * tied t := by ring
  rw [hm]
  rcases hk with hk | hk
  · obtain ⟨rfl, hB⟩ := kindOf_nx hk
    have e : coverOf t r 6 j = Packed.width t * mixing t + tiedOf t r 6 j := by
      unfold coverOf; rw [if_neg (by omega), if_pos (.inl (by simp [Packed.ahead]; exact hB))]
    have := F.tiedOf6 r j
    rw [e]; omega
  · obtain ⟨rfl, h2⟩ := kindOf_tie hk
    have e : coverOf t r 11 j = Packed.width t * mixing t + tiedOf t r 11 j := by
      unfold coverOf; rw [if_neg (by omega), if_pos (.inr ⟨rfl, h2⟩)]
    have hs : openedIn t 11 = 2 * attemptGroups t + 242 * attemptGroups t := by simp [openedIn, Packed.ahead, zeroed]
    rw [e, tiedOf11]; omega

end Refine.MoulinMajorityFull.Packed
