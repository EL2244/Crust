import Refine.Frazil.Statement.Options
import Refine.Frazil.Proof.Honest.Coins
/-! # Tags match -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Desk
open Common (Bytes)
open Refine.Mldsa (read)

namespace Tags
/-- Pads over K that both ends of each pair read alike drop out of the sum of the terms. -/
theorem xor_terms (S : ℕ) (pad : ℕ → ℕ → Tape) (sym : ∀ j ∈ members S, ∀ l ∈ members S, pad j l = pad l j) (t : ℕ → List K) {i : ℕ}
    (hi : ∀ j ∈ members S, i < (t j).length) :
    xorAt ((rising S).map fun j => paddedK (((rising S).filter (· ≠ j)).map fun l => (pad j l, decide (j < l))) (t j)) (32 * i) 32 =
      kBytes (∑ j ∈ members S, (t j)[i]!) := by
  let π j l := kOf (read (pad j l) (32 * i) 32)
  have e : cutAt ((rising S).map fun j => paddedK (((rising S).filter (· ≠ j)).map fun l => (pad j l, decide (j < l))) (t j)) (32 * i) 32 =
      (rising S).map fun j => kBytes ((t j)[i]! + (((rising S).filter (· ≠ j)).map fun l => signed (decide (j < l)) (π j l)).sum) := by
    rw [cutAt, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have := padded_cut (((rising S).filter (· ≠ j)).map fun l => (pad j l, decide (j < l))) (t j) [] (hi j (mem_iff.1 hj))
    rw [List.append_nil, List.map_map] at this
    simp only [Function.comp_def, this, signed_K, π]
  rw [xorAt, e, zeros_eq, fold_kBytes, zero_add, sum_rising, Finset.sum_add_distrib,
    cancel S π fun j hj l hl => by simp only [π, sym j hj l hl], add_zero]
theorem sum_others {S l : ℕ} (f : ℕ → K) : (((rising S).erase l).map f).sum = ∑ j ∈ members S, if l ≠ j then f j else 0 := by
  rw [← List.sum_toFinset f ((rising_nodup S).erase l), ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
  rw [List.mem_toFinset, (rising_nodup S).mem_erase_iff, mem_iff, Finset.mem_filter, and_comm, ne_comm]
end Tags
open Tags

theorem tags_hold : Tags := by
  refine ⟨fun k k' kid nm terms h h' pair mark => ?_, fun g named S f a ⟨x, e⟩ => ?_, fun g S s o f => ?_⟩
  · by_cases c : k'.me.val = k.me.val
    · simp only [layerKeys, ← terms, c, h, List.length_map, List.length_range, getElem!_pos, List.getElem_map, List.getElem_range, if_true]
    · simp only [layerKeys, ← terms, h, h', List.length_map, List.length_range, getElem!_pos, List.getElem_map, List.getElem_range, if_neg c,
        if_neg (Ne.symm c), tape, padTape, pairTape, nm, pair, mark, min_comm k.me.val, max_comm k.me.val]
  · have a1 : Guarded g.profile := by simp [Guarded, e]
    have a2 : Guarded { g.profile with guards := .Signers named } := by simp [Guarded]
    simp only [Board.started, a1, a2, if_true]; rfl
  · intro layer on card empty keys own sum
    let kid := bytes g.kid.val
    let pad j l := prf (layer j)[l]! "frazil/pad" (kid ++ f.d ++ le 1 1 ++ le 1 0 ++ le 1 (min j l) ++ le 1 (max j l))
    let τ j l := tagOf (layer j)[l]! kid f.d j l
    let t j := (List.range g.profile.t.val).map fun i => plainTerm (s j) (o j) i + if (rising S)[i]! ≠ j then τ j (rising S)[i]! else 0
    have sent : ((rising S).map fun j => (o j).coinKeys (s j)) =
        (rising S).map fun j => paddedK (((rising S).filter (· ≠ j)).map fun l => (pad j l, decide (j < l))) (t j) :=
      List.map_congr_left fun j hj => by
        obtain ⟨a, b, c, d, -⟩ := own j (mem_iff.1 hj)
        simp only [Opened.coinKeys, Opened.pads, Opened.tag, plainTerm, a, b, c, d, on, true_and, if_true, pad, t, τ, layer, kid]
    rw [Board.started, empty, keys, List.nil_append, if_pos on, sent]
    refine List.ext_getElem (by simp [card]) fun i h1 h2 => ?_
    have hi : i < (rising S).length := by simpa using h2
    have ml := mem_iff.1 (List.getElem_mem hi)
    obtain ⟨a, b, c, d, -⟩ := own _ ml
    rw [List.getElem_map, List.getElem_range, List.getElem_map, getElem!_pos _ i hi,
      xor_terms S pad (fun j hj l hl => by simp only [pad, (own j hj).2.2.2.2 l hl, min_comm j l, max_comm j l]) t
        fun j _ => by simpa [t, ← card] using hi]
    simp only [Opened.tagged, a, b, c, d, if_pos on, sum_others]
    rw [← sum i _ (List.getElem?_eq_getElem hi), ← Finset.sum_add_distrib]
    refine congrArg (chainStart _ _ <| kBytes ·) (Finset.sum_congr rfl fun j hj => ?_)
    rw [getElem!_pos _ i (by simpa [t, ← card] using hi), List.getElem_map, List.getElem_range, getElem!_pos _ i hi]
    refine congrArg _ (ite_congr rfl (fun c => ?_) fun _ => rfl)
    simp only [Opened.tag, a, b, d, if_neg (Ne.symm c), τ, (own j hj).2.2.2.2 _ ml, layer, kid]

end Refine.Frazil.Honest
