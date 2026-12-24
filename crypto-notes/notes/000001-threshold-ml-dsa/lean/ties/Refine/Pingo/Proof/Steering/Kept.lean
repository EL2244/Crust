import Refine.Pingo.Statement.Steering
import Refine.Glaze.Proof.Game.Twist
/-! # The vectors of a twist are those of kept words -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (retry sq)
open Glaze.Rotation (entries entries_le pad sq257_pad)
open _root_.Glaze.Game
namespace Ow

theorem fold_each {β : Type} [Inhabited β] (g : ℕ → ℕ → Option (β × ℕ)) (i₀ : ℕ) : ∀ n p, (List.range n).foldlM
    (fun (p : List β × ℕ) t => (g t p.2).map fun x => (p.1 ++ [x.1], x.2)) ([], i₀) = some p →
    p.1.length = n ∧ ∀ t < n, ∃ i j, g t i = some (p.1[t]!, j)
  | 0, p, h => by cases h; exact ⟨rfl, nofun⟩
  | n + 1, p, h => by
    rw [List.range_succ, List.foldlM_append] at h
    obtain ⟨q, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l, a⟩ := fold_each g i₀ n q e
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure] at h
    obtain ⟨x, e', rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨by simp [l], fun t ht => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos q.1 t (by omega)]
      exact a t ht
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega)]
      exact ⟨q.2, x.2, by simpa [l] using e'⟩
end Ow

theorem asKept : AsKept := by
  refine ⟨Glaze.Play.pair_eq, fun f T h => ?_⟩
  obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨-, a⟩ := Ow.fold_each (fun t i => retry (entries (257 - t) f) (fun x => ((257 - t : ℕ) : ℤ) * 2 ^ 56 ≤ 4 * sq x) i) 16 257 p e
  have : ∀ t : Fin 257, ∃ w, Scores.Kept t w ∧ ∀ n : Fin 257, Spec.vector t w n = pad t p.1[t.val]! n := fun t => by
    obtain ⟨i, j, e⟩ := a t t.isLt
    obtain ⟨keep, j', e⟩ := Glaze.retry_mem e
    obtain ⟨w, big, hw⟩ := Glaze.Play.words_of e
    have ht := t.isLt
    refine ⟨w, ⟨big, ?_⟩, hw⟩
    simp only [hw]
    rw [Fin.sum_univ_eq_sum_range (fun n => pad t p.1[t.val]! n ^ 2), show ∑ n ∈ Finset.range 257, pad t p.1[t.val]! n ^ 2 = _ from
      sq257_pad _ t (by rw [(entries_le e).1]; omega)]
    rwa [Nat.cast_sub ht.le] at keep
  choose ω k v using this
  exact ⟨⟨ω, k⟩, congrArg Squares.Vectors.mk (funext fun t => funext fun i => (v t i).symm)⟩

end Refine.Pingo
