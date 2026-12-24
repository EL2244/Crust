import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.PackedDealFits
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
variable {G : Setup} {t : MoulinMajority.Task G}

theorem distinct_sPts (ht : Ok t) (m : ℕ) (hm : 128 < m) : Distinct m (sPts t) := by
  unfold Distinct
  have hnd : (0 :: sPts t).Nodup := by
    refine List.nodup_cons.2 ⟨fun h => ?_, pts_nodup ht false⟩
    obtain ⟨j, _, e⟩ := List.mem_map.1 h
    have := point_le ht.setup j; omega
  have hlt : ∀ x ∈ 0 :: sPts t, x < m := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx; have := point_le ht.setup j; omega
  exact hnd.map_on fun x hx y hy e => by
    have := (ZMod.natCast_eq_natCast_iff' x y m).1 e
    rwa [Nat.mod_eq_of_lt (hlt x hx), Nat.mod_eq_of_lt (hlt y hy)] at this

theorem res_words_p (vals : List U64) (g : List ℕ) (X : ℕ → Twin) (h : vals.map fpOf = g.map fun n => (X n).1) :
    Bits.residues fpLaws vals = Bits.wordsOf false g.length (fun y => X (g.getD y 0)) := by
  unfold Bits.residues Bits.wordsOf
  apply List.ext_getElem
  · have := congrArg List.length h; simp at this ⊢; exact this
  · intro n h1 h2
    have e := congrArg (fun l => l[n]?) h
    simp only [List.getElem?_map] at e
    have h1' : n < vals.length := by simpa using h1
    have hg : n < g.length := by have := congrArg List.length h; simp at this; omega
    rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem hg] at e
    simp only [Option.map_some, Option.some.injEq] at e
    simp only [List.getElem_map, List.getElem_range, if_false, Bool.false_eq_true, List.getD_eq_getElem _ _ hg]
    show (fpOf vals[n]).val = _
    rw [e]

theorem res_words_q (vals : List U32) (g : List ℕ) (X : ℕ → Twin) (h : vals.map fqOf = g.map fun n => (X n).2) :
    Bits.residues fqLaws vals = Bits.wordsOf true g.length (fun y => X (g.getD y 0)) := by
  unfold Bits.residues Bits.wordsOf
  apply List.ext_getElem
  · have := congrArg List.length h; simp at this ⊢; exact this
  · intro n h1 h2
    have e := congrArg (fun l => l[n]?) h
    simp only [List.getElem?_map] at e
    have h1' : n < vals.length := by simpa using h1
    have hg : n < g.length := by have := congrArg List.length h; simp at this; omega
    rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem hg] at e
    simp only [Option.map_some, Option.some.injEq] at e
    simp only [List.getElem_map, List.getElem_range, if_true, List.getD_eq_getElem _ _ hg]
    show (fqOf vals[n]).val = _
    rw [e]
end Refine.MoulinMajorityFull.Packed
