import Refine.Nunatak.Statement.Total
import Refine.Nunatak.Statement.Signer
import Refine.Nunatak.Proof.Dealer.Tags
/-! # Tags whose words are in range are well formed -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical Exchange

theorem word_sum (v : ℕ) (h : v < 2 ^ 24) : ∑ i : Fin 24, v / 2 ^ i.val % 2 * 2 ^ i.val = v := by
  simp only [Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero, Finset.univ_eq_empty, Finset.sum_empty]
  omega
theorem word_inj {n : ℕ} {u v : Fin n → ZMod 2} (h : ∑ i, (u i).val * 2 ^ i.val = ∑ i, (v i).val * 2 ^ i.val) : u = v :=
  (finFunctionFinEquiv (m := 2) (n := n)).injective
    (Fin.ext ((finFunctionFinEquiv_apply _).trans (h.trans (finFunctionFinEquiv_apply _).symm)))
theorem encode_decodeQ {w x} (h : decodeQ w = some x) : encodeQ x = w := by
  unfold decodeQ at h
  dsimp only at h
  split_ifs at h with a
  obtain rfl := Option.some.inj h
  refine word_inj (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (word_sum _ (a.trans (by norm_num [q]))))
  rw [encodeQ, ZMod.val_natCast_of_lt a, ZMod.val_natCast, Nat.mod_mod]
theorem encode_decodeTag {w t} (h : decodeTag w = some t) : encodeTag t = w := by
  by_cases c : ∀ j, (decodeQ (w j)).isSome
  · rw [decodeTag, dif_pos c] at h
    funext j
    refine encode_decodeQ ?_
    rw [← congrFun (Option.some.inj h) j, Option.some_get]
  · rw [decodeTag, dif_neg c] at h; cases h
theorem encode_decodeAttempt {w : AttemptWords etaMac} {t} (e : decodeAttempt w = some t) : encodeAttempt t = w := by
  obtain ⟨a, e₁, e₂⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨b, e₃, rfl⟩ := Option.map_eq_some_iff.1 e₂
  exact Prod.ext (encode_decodeTag e₁) (Prod.ext (encode_decodeTag e₃) rfl)
theorem flat_length (n : ℕ) (f : ℕ → Bytes) {c : ℕ} (h : ∀ k, (f k).length = c) : ((List.range n).flatMap f).length = c * n := by
  simp [List.length_flatMap, h, Nat.mul_comm]
theorem flat_ofFn {m : ℕ} [NeZero m] (f : Fin m → Bytes) :
    ((List.range m).flatMap fun k => f (.ofNat m k)) = (List.ofFn f).flatten := by
  rw [List.ofFn_eq_map, ← List.flatMap_def, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  simp only [Fin.ofNat_val_eq_self]
theorem tagged_of {n : ℕ} (hn : n ≤ 64) {y : nunatak.engine.Prepared} (l : y.plan.attempts.val.length = n)
    (h : (bytes y.tags.val).length = 6912 + 86 * n) (c₁ : ∀ k, (decodeTag ((tagsOf n (bytes y.tags.val) 0).1 k)).isSome)
    (c₂ : ∀ a, (decodeAttempt ((tagsOf n (bytes y.tags.val) 0).2 a)).isSome) : WellTagged y := by
  choose U hU using fun k => Option.isSome_iff_exists.1 (c₁ k)
  choose T hT using fun a => Option.isSome_iff_exists.1 (c₂ a)
  have w : tagsOf n (bytes y.tags.val) 0 = (fun k => encodeTag (U k), fun a => if a.val < n then encodeAttempt (T a) else 0) := by
    refine Prod.ext (funext fun k => (encode_decodeTag (hU k)).symm) (funext fun a => ?_)
    by_cases d : a.val < n
    · exact (encode_decodeAttempt (hT a)).symm.trans (if_pos d).symm
    · exact (if_neg d).trans (if_neg d).symm
  have z := Agree.eq h (by
    rw [List.length_append, flat_length _ _ fun _ => tagBytes_length _, flat_length _ _ fun _ => attemptBytes_length _])
    (Agree.of_tags hn (w.trans (tagsOf_bytes U T n).symm))
  refine ⟨U, (List.range n).map fun t => ((T (toCap t)).1, (T (toCap t)).2.1, (T (toCap t)).2.2),
    (List.length_map _).trans (List.length_range.trans l.symm), z.trans ?_⟩
  exact congrArg₂ (· ++ ·) (flat_ofFn fun k => tagBytes (U k)) (List.flatMap_map ..).symm
theorem wellTagged {I : In} {P} {y : nunatak.engine.Prepared} (ok : I.rq.plan.Ok)
    (l : y.plan.attempts.val.length = I.rq.plan.attempts.length) (h : HoldsTags I P (bytes y.tags.val))
    (t : (Part.tags gfField etaMac P).isSome) : WellTagged y := by
  have e : tagsOf I.rq.plan.attempts.length (List.replicate 224 0 ++ bytes y.tags.val) (0 + 224) =
      tagsOf I.rq.plan.attempts.length (bytes y.tags.val) 0 := Agree.tags (Agree.right (List.length_replicate ..) _)
  have h₂ := h.2
  rw [tailOf_eq, e] at h₂
  dsimp only at h₂
  suffices c : (∀ k, (decodeTag ((tagsOf _ (bytes y.tags.val) 0).1 k)).isSome) ∧
      ∀ a, (decodeAttempt ((tagsOf _ (bytes y.tags.val) 0).2 a)).isSome from tagged_of ok.2.2.1 l h.1 c.1 c.2
  by_contra c
  rw [h₂] at c
  unfold Part.tags at t
  cases P <;> exact absurd t (by dsimp only; rw [dif_neg c]; simp)

end Refine.Nunatak.Engine
