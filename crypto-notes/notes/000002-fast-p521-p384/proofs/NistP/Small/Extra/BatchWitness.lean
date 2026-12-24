import NistP.Small.Witness
/-! # The premises on the runs of a batch, and on the run that joins two sums, can be met -/
namespace NistP.Small.Extra
variable [rt : Routines]
open Classical NistP.SmallBase Expect
variable {C : Curve} {R : C.S} {K : Consts} (k : K.Of C R)
include k

/-- STATUS: witness: run 46 has inputs that meet the premise of `Says`. -/
theorem meets_join (few : ∀ i < 4, (K.shape i).count < 50) : ∃ ι, Meets C K ι 46 := by
  let x : C.F := C.gx
  let y : C.F := C.gy
  obtain ⟨t, T, -⟩ := has_comb k few (i := 0) (by decide)
  let l : List (ℕ × List ℕ) := [(20, [(x * 1 ^ 2).val]), (21, [(2 * y * 1 ^ 3).val]), (22, [((1 : C.F) ^ 2).val]), (23, [((1 : C.F) ^ 3).val]), (30, [(startOf (K.shape 0) t).1.val]), (31, [(startOf (K.shape 0) t).2.val])]
  exact ⟨_, fun h => by
    have := h [] t 1 C.G 1 _ T (inputs_picked t l _) ⟨rfl, rfl⟩ C.n_prime.one_lt one_ne_zero one_ne_zero ⟨x, y, C.G_isAff, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    simp at this⟩

/-- STATUS: witness: so have the runs of a batch; P-384 has no run 56. -/
theorem meets_batch (curve : C.bits = 384 ∧ C.bytes = 48 ∨ C.bits = 521 ∧ C.bytes = 66) (i : ℕ) (hi : i ∈ List.range' 50 12) (third : i = 56 → C.bits = 521) : ∃ ι, Meets C K ι i := by
  have : NeZero C.n := ⟨C.n_prime.ne_zero⟩
  have pn := C.n_prime.pos
  let u := ((K.rr : C.S) / 2).val
  let ι (c : ℕ) (h : ℕ) : List ℕ := if 100 ≤ h ∧ h < 1000 then values (beBytes C.bytes 0) else if h = 1 then values (.replicate 16 0) else if h = 13 then [c] else if h = 14 then [u] else [(0 : C.F).val]
  have read (c n) (hn : n ≤ 100) : Batch.Read C (ι c) n fun _ => 0 := fun j hj => ⟨_, if_pos (by omega), length_beBytes .., beNat_beBytes (by positivity)⟩
  have zero (c h) (a : h < 100 ∨ 1000 ≤ h) (b : h ≠ 1 ∧ h ≠ 13 ∧ h ≠ 14) : ι c h = [(0 : C.F).val] := by simp only [ι]; rw [if_neg (by omega), if_neg b.1, if_neg b.2.1, if_neg b.2.2]
  have pairs (c a n) (ha : 1000 ≤ a) : Batch.Pairs (C := C) (ι c) a (.replicate n (0, 0)) := fun j _ => by
    rw [List.getElem_replicate]; exact ⟨zero _ _ (by omega) (by omega), zero _ _ (by omega) (by omega)⟩
  have z (c h) (a : h < 100 := by decide) (b : h ≠ 1 ∧ h ≠ 13 ∧ h ≠ 14 := by decide) : ι c h = [0] := (zero c h (.inl a) b).trans (by simp)
  have g : K.bits / 128 ∈ [3, 4] := by rw [k.bits]; rcases curve with h | h <;> rw [h.1] <;> decide
  have few (j) (a : j < 2 ∨ j = 2 ∧ C.bits = 521) : stripOf K.bits * j < 64 * (K.bits / 128) := by
    rw [k.bits]; rcases curve with h | h <;> simp only [h.1, stripOf] at a ⊢ <;> simp <;> omega
  obtain ⟨a, b⟩ := List.mem_range'_1.1 hi
  interval_cases i <;> simp only [Meets, Says, Batch.Says]
  · exact ⟨ι 0, fun h => by have := h [] _ (by omega) (read _ _ (by decide)); simp at this⟩
  · refine ⟨ι (C.n + 1 - 2 ^ 0), fun h => ?_⟩
    have := h [] _ (.replicate 16 0) 0 0 u 0 0 (by decide) (read _ _ (by decide)) pn pn rfl (by simp) (z _ 11) (z _ 12) pn pn rfl rfl
      ⟨ZMod.val_lt _, by simp only [u, ZMod.natCast_zmod_val]; field_simp [two_S]⟩
    simp at this
  · exact ⟨ι 0, fun h => nomatch h []⟩
  · refine ⟨ι K.b, fun h => ?_⟩
    have := h [] _ (0, 0) g (read _ _ (by simp at g; omega)) (fun _ _ => C.p_prime.pos) rfl ⟨rfl, rfl⟩
    simp at this
  · exact ⟨ι 0, fun h => by have := h [] 0 _ g (few 0 (by omega)) rfl (List.length_replicate ..) (pairs _ _ _ le_rfl); simp at this⟩
  · exact ⟨ι 0, fun h => by have := h [] 0 _ g (few 1 (by omega)) rfl (List.length_replicate ..) (pairs _ _ _ le_rfl); simp at this⟩
  · exact ⟨ι 0, fun h => by have := h [] 0 _ g (few 2 (.inr ⟨rfl, third rfl⟩)) rfl (List.length_replicate ..) (pairs _ _ _ le_rfl); simp at this⟩
  · exact ⟨ι 0, fun h => nomatch h [] _ _ rfl rfl⟩
  · exact ⟨ι 0, fun h => by have := h [] 0 _ _ rfl (List.length_replicate ..) (List.length_replicate ..) (pairs _ _ _ le_rfl) (pairs _ _ _ (by decide)); simp at this⟩
  · refine ⟨ι 0, fun h => ?_⟩
    have := h [] (0, 0) 0 _ ⟨rfl, rfl⟩ ⟨by simpa using z 0 22, by simpa using z 0 23⟩ (List.length_replicate ..) (pairs _ _ _ le_rfl)
    simp at this
  · exact ⟨ι 0, fun h => nomatch h [] (0, 0) ⟨rfl, rfl⟩⟩
  · exact ⟨ι 0, fun h => nomatch h [] 0 0 (z _ 10) (z _ 11) (by positivity)⟩

end NistP.Small.Extra
