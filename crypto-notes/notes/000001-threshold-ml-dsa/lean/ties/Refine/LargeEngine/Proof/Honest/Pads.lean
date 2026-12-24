import Refine.LargeEngine.Statement.Honest
import Refine.LargeEngine.Proof.Macs.Pads
/-! # Pads cancel -/
noncomputable section
namespace Refine.LargeEngine.Proof.Ends
open Classical Rust Refine.SeedEngine Finset
open Pairs (mapM_some zip_sum)
open large_engine.base (Ring)

/-- A sum over all pairs in which the two ends have opposite signs is zero. -/
theorem signs_cancel (n : ℕ) (v : ℕ → ℕ → ℤ) (own : ∀ j, v j j = 0) (sym : ∀ j < n, ∀ l < n, v j l = v l j) :
    ∑ j ∈ range n, ∑ l ∈ range n, (if j < l then 1 else -1) * v j l = 0 := by
  rw [← CharZero.neg_eq_self_iff]
  conv_rhs => rw [sum_comm]
  simp only [← sum_neg_distrib]
  refine sum_congr rfl fun j hj => sum_congr rfl fun l hl => ?_
  rcases lt_trichotomy j l with c | rfl | c
  · rw [if_pos c, if_neg (by omega), sym j (mem_range.1 hj) l (mem_range.1 hl)]; ring
  · simp [own]
  · rw [if_neg (by omega), if_pos c, sym j (mem_range.1 hj) l (mem_range.1 hl)]; ring

theorem pads_chain (n : ℕ) (ρ : Ring) (s : ℕ → List Source) (x : ℕ → Grid) (y : ℕ → Grid × List Source) (planes count : ℕ) (A : Twin n s)
    (H : ∀ j < n, (x j).planes = planes ∧ (x j).count = count ∧ underPads ρ j (s j) (x j) = some (y j)) :
    (∀ c i, ∑ j ∈ range n, (y j).1.val c i = ∑ j ∈ range n, (x j).val c i) ∧ Twin n fun j => (y j).2 := by
  let z (j l : ℕ) : Option (List ℕ × Source) := ((s j)[l]?).bind fun u => if l = j then some ([], u) else drawPlane ρ (bitsOf ρ) (planes * count) u
  have zs : ∀ j < n, ∀ l < n, z j l = z l j := fun j hj l hl => by simp only [z, (A j hj).2 l hl, eq_comm (a := l)]
  have got : ∀ j < n, ∃ d : List (List ℕ × Source), d.length = n ∧ (∀ l < n, d[l]? = z j l) ∧ (y j).2 = d.map (·.2) ∧
      ∀ c i, (y j).1.val c i = (x j).val c i + ∑ l ∈ range n, (if j < l then 1 else -1) * (((((z j l).map (·.1)).getD []).getD (c * count + i) 0 : ℕ) : ℤ) := by
    intro j hj
    obtain ⟨p, q, e⟩ := H j hj
    obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨ld, hd⟩ := List.forall₂_iff_get.1 (mapM_some hd)
    have ln : d.length = n := by simpa [(A j hj).1] using ld.symm
    have one : ∀ l < n, d[l]? = z j l := fun l hl => by
      have := hd l (by simpa [(A j hj).1] using hl) (by omega)
      simp only [p, q, List.get_eq_getElem, List.getElem_zipIdx, Nat.zero_add] at this
      rw [List.getElem?_eq_getElem (by omega), ← this]
      simp only [z]
      rw [List.getElem?_eq_getElem (by rw [(A j hj).1]; exact hl)]; rfl
    refine ⟨d, ln, one, by rw [← e], fun c i => ?_⟩
    rw [← e]
    simp only [zip_sum, ln, q]
    refine congrArg _ (sum_congr rfl fun l hl => congrArg _ ?_)
    have hl := mem_range.1 hl
    rw [getElem!_pos d l (by omega), ← one l hl, List.getElem?_eq_getElem (by omega)]; rfl
  choose! d h1 h2 h3 h4 using got
  refine ⟨fun c i => ?_, fun j hj => ⟨by simp [h3 j hj, h1 j hj], fun l hl => ?_⟩⟩
  · have := signs_cancel n (fun j l => (((((z j l).map (·.1)).getD []).getD (c * count + i) 0 : ℕ) : ℤ))
      (fun j => by simp only [z, if_true]; cases (s j)[j]? <;> simp) (fun j hj l hl => by simp only [zs j hj l hl])
    rw [sum_congr rfl fun j hj => h4 j (mem_range.1 hj) c i, sum_add_distrib, this, add_zero]
  · simp only [h3 j hj, h3 l hl, List.getElem?_map, h2 j hj l hl, h2 l hl j hj, zs j hj l hl]

theorem padsCancel : PadsCancel := ⟨fun t K r g A j hj => ⟨by simp [padsOf, (A j hj).1], fun l hl => by
  simp only [padsOf, (A j hj).1, (A l hl).1, (A j hj).2.1, (A l hl).2.1, List.getElem?_map, List.getElem?_range hl, List.getElem?_range hj,
    Option.map_some, both, (A j hj).2.2 l hl, min_comm j l, max_comm j l]⟩, pads_chain⟩

end Refine.LargeEngine.Proof.Ends
