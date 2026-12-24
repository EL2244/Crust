import NistP.Small.Witness
import NistP.Small.Extra.Api
/-! # The premises on the further programs and functions can be met -/
namespace NistP.Small.Extra
variable [rt : Routines]
open NistP.SmallBase Expect
variable {C : Curve} {R : C.S} {K : Consts} (k : K.Of C R) (few : ∀ i < 4, (K.shape i).count < 50)
include k few

/-- STATUS: witness: the programs 20, 21, 22 and 98 have inputs that meet the premise of `Says`, whatever the strings are. -/
theorem meets (i : ℕ) (hi : i ∈ [20, 21, 22, 98]) (d c : Bytes) (l : d.length = if i = 20 then C.bytes else 8 * if i = 98 then K.stride else C.bytes) (l' : c.length = 8 * C.bytes)
    (lt : i = 98 → ∀ j < 8, beNat ((part K.stride d j).take C.bytes) < 2 * C.n) : ∃ ι, ι 0 = values d ∧ ι 1 = values c ∧ Meets C K ι i := by
  obtain ⟨t1, -, T1⟩ := has_comb k few (i := 1) (by decide)
  obtain ⟨t2, -, T2⟩ := has_comb k few (i := 2) (by decide)
  let L : List (ℕ × List ℕ) := [(0, values d), (1, values c), (24, [1]), (25, [1]), (26, [(startOf (K.shape 2) t2).1.val]), (27, [(startOf (K.shape 2) t2).2.val])] ++ eight.map fun j => (50 + j, [0])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> simp only [Meets, Says]
  · exact ⟨inputs t2 L 0 0, rfl, rfl, fun h => by have := h [] d _ rfl l C.G_ne_zero (T2 _ _ _ nofun fun _ => rfl); split at this <;> simp [refusal] at this⟩
  · exact ⟨inputs t1 L 0 0, rfl, rfl, fun h => by have := h [] d rfl l (T1 _ _ _ nofun nofun); split at this <;> simp [refusal] at this⟩
  · refine ⟨inputs t1 L 0 0, rfl, rfl, fun h => ?_⟩
    have := h [] d c (fun _ => 0) rfl rfl (fun j hj => ⟨by interval_cases j <;> rfl, C.n_prime.pos⟩) l l' (T1 _ _ _ nofun nofun)
    split at this <;> simp [refusal] at this
  · exact ⟨inputs t1 L 0 0, rfl, rfl, fun h => nomatch h [] d rfl l (lt rfl)⟩

/-- STATUS: witness: each function has inputs, for all strings of the right lengths. -/
theorem strings (a n : ℕ) (d c h x y r : Bytes) (ld : d.length = if a = 6 then C.bytes else 8 * C.bytes) (lc : c.length = 8 * C.bytes) (lh : h.length = 8 * n)
    (lx : x.length = C.bytes) (ly : y.length = C.bytes) (lr : 32 ≤ r.length) : ∃ ι, Strings C K ι n d c h x y r a := by
  obtain ⟨t1, -, T1⟩ := has_comb k few (i := 1) (by decide)
  exact ⟨inputs t1 [(0, values d), (1, values c), (2, values h), (3, values x), (4, values y), (5, values r)] 0 0, fun e => ⟨rfl, by rw [ld, if_pos e]⟩,
    fun e => ⟨rfl, by rw [ld, if_neg (by simp at e; omega)]⟩, fun _ => ⟨rfl, lc⟩, fun _ => ⟨rfl, lh⟩, fun _ => ⟨⟨rfl, lx⟩, rfl, ly⟩, fun _ => ⟨rfl, lr⟩, fun _ => T1 _ _ _ nofun nofun⟩

omit rt k few in
/-- STATUS: the side conditions of `api_real` hold on both curves, for every length that sign8 takes and for 2, 3 and 6 multiples. -/
theorem sides : ∀ C ∈ [P384, P521], (∀ n ≤ longest C.bits, 8 * min n C.bytes ≤ C.bits) ∧
    ∀ n ∈ [2, 3, 6], C.n < 256 ^ C.bytes ∧ ∀ j ∈ List.range' 1 (n - 1), 2 ^ place C.bits n j < C.n := by
  simp only [List.forall_mem_cons]
  refine ⟨⟨fun n _ => ?_, by decide +kernel⟩, ⟨fun n h => ?_, by decide +kernel⟩, nofun⟩
  · show 8 * min n 48 ≤ 384; omega
  · have : n ≤ 65 := h
    show 8 * min n 66 ≤ 521; omega

end NistP.Small.Extra
