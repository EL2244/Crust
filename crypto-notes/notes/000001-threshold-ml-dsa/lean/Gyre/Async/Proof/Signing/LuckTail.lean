import Gyre.Async.Proof.Signing.LuckDef
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base.Luck
open Classical Function Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Whole.Chain
variable {L : Type} [Field L] [Algebra Fq L]

section Chain
variable {R : Type} [CommRing R]
theorem hMasked_congr {m : ℕ} {rnd rnd' : List R → R} {tm : (Fin m → R) → ℕ → R} {mask : ℕ → R}
    (htm : ∀ j (r r' : Fin m → R), (∀ b : Fin m, 2 * b.1 + 2 ≤ j → r b = r' b) → tm r j = tm r' j) :
    ∀ n, (∀ b < m, 2 * b + 2 < n → rnd' ((hMasked rnd tm mask n).take (2 * b + 2)) =
      rnd ((hMasked rnd tm mask n).take (2 * b + 2))) → hMasked rnd' tm mask n = hMasked rnd tm mask n
  | 0, _ => rfl
  | n + 1, h => by
    have e : ∀ b, 2 * b + 2 ≤ n → (hMasked rnd tm mask (n + 1)).take (2 * b + 2) = (hMasked rnd tm mask n).take (2 * b + 2) :=
      fun b hb => by rw [hMasked, List.take_append_of_le_length (by rw [hMasked_length]; exact hb)]
    have ih : hMasked rnd' tm mask n = hMasked rnd tm mask n :=
      hMasked_congr htm n fun b hb hn => by rw [← e b hn.le]; exact h b hb (by omega)
    have e2 := htm n (fun b => rnd' ((hMasked rnd tm mask n).take (2 * b.1 + 2)))
      (fun b => rnd ((hMasked rnd tm mask n).take (2 * b.1 + 2))) fun b hb => by
        rw [← e b hb]; exact h b b.2 (by omega)
    rw [hMasked, hMasked, ih, e2]
end Chain

theorem chainMasked_take {ι : Type} {m : ℕ} {rnd rnd' : List (V L) → V L} (xw yw : ℕ → AForm Fq (V L) ι) (mk : ℕ → ι)
    (x : ι → V L) (n : ℕ) (h : ∀ b < m, 2 * b + 2 < n → rnd' ((chainMasked m rnd xw yw mk x).take (2 * b + 2)) =
      rnd ((chainMasked m rnd xw yw mk x).take (2 * b + 2))) :
    (chainMasked m rnd' xw yw mk x).take n = (chainMasked m rnd xw yw mk x).take n := by
  wlog hn : n ≤ 2 * m + 2 generalizing n
  · have e := this (2 * m + 2) (fun b hb h2 => h b hb (by omega)) le_rfl
    rw [List.take_of_length_le (by rw [chainMasked_length]), List.take_of_length_le (by rw [chainMasked_length])] at e
    rw [e]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
  have e : ∀ rnd : List (V L) → V L, (chainMasked m rnd xw yw mk x).take n = hMasked rnd (fun r j => trueMasked m r
      (fun t => evL x (xw t)) (fun t => evL x (yw t)) (x (mk (2 * m + 2))) (x (mk (2 * m + 3))) j) (fun n => x (mk n)) n :=
    fun rnd => by rw [← hMasked_prefix _ _ _ n d, ← hd]; rfl
  rw [e, e]
  refine hMasked_congr (trueMasked_prefix _ _ _ _ _) n fun b hb h2 => ?_
  rw [← e, List.take_take, min_eq_left h2.le]
  exact h b hb h2

section Tail
variable (rp lp : List (V L) → Place (V L))
def tail (v : List (V L)) : List (Place (V L)) :=
  rnds rp (v.take 58) ++ [if v.length ≤ 58 then lp v else rp (v.take 58)]
theorem rnds_get (v : List (V L)) {b : ℕ} (hb : b < (v.length - 1) / 2) : (rnds rp v)[b]? = some (rp (v.take (2 * b + 2))) := by
  simp [rnds, hb]
theorem rnds_length (v : List (V L)) : (rnds rp v).length = (v.length - 1) / 2 := by simp [rnds]
theorem tail_get (v : List (V L)) (b : ℕ) : (tail rp lp v)[b]? =
    if b < (min 58 v.length - 1) / 2 then some (rp (v.take (2 * b + 2)))
    else if b = (min 58 v.length - 1) / 2 then
      some (if v.length ≤ 58 then lp (v.take (2 * b + 2)) else rp (v.take (2 * b + 2))) else none := by
  have hl : (rnds rp (v.take 58)).length = (min 58 v.length - 1) / 2 := by rw [rnds_length, List.length_take]
  unfold tail
  by_cases h1 : b < (min 58 v.length - 1) / 2
  · rw [if_pos h1, List.getElem?_append_left (hl ▸ h1), rnds_get _ _ (by rw [List.length_take]; exact h1), List.take_take,
      min_eq_left (show 2 * b + 2 ≤ 58 by omega)]
  rw [if_neg h1]
  by_cases h2 : b = (min 58 v.length - 1) / 2
  · rw [if_pos h2, List.getElem?_append_right (by omega), hl, ← h2, Nat.sub_self]
    by_cases h3 : v.length ≤ 58
    · rw [if_pos h3, if_pos h3, List.take_of_length_le (show v.length ≤ 2 * b + 2 by omega)]
      rfl
    · rw [if_neg h3, if_neg h3, show 2 * b + 2 = 58 by omega]
      rfl
  · rw [if_neg h2]
    exact List.getElem?_eq_none (by simp only [List.length_append, hl, List.length_singleton]; omega)
theorem tail_take {v v' : List (V L)} (hl : v'.length = v.length) {j : ℕ} (h : v'.take (2 * j + 2) = v.take (2 * j + 2)) :
    (tail rp lp v').take (j + 1) = (tail rp lp v).take (j + 1) := by
  refine List.ext_getElem? fun b => ?_
  rw [List.getElem?_take, List.getElem?_take]
  split_ifs with hb
  · have e : v'.take (2 * b + 2) = v.take (2 * b + 2) := by
      have := congrArg (List.take (2 * b + 2)) h
      rwa [List.take_take, List.take_take, min_eq_left (by omega)] at this
    rw [tail_get, tail_get, hl, e]
  · rfl
variable {rp lp} {cls : Place (V L) → Prop} {τ τ' : Tb L}
theorem tail_rnd (hr : ∀ w, cls (rp w) → w.length ≤ 58) (ho : OffBy cls τ τ') {v : List (V L)} {j : ℕ}
    (h : ∀ y ∈ (tail rp lp v).take j, τ' y = τ y) {b : ℕ} (hb : 2 * b + 2 < v.length) (hj : b < j) :
    τ' (rp (v.take (2 * b + 2))) = τ (rp (v.take (2 * b + 2))) := by
  by_cases h58 : 2 * b + 2 ≤ 58
  · refine h _ (List.mem_of_getElem? (i := b) ?_)
    rw [List.getElem?_take, if_pos hj, tail_get]
    split_ifs <;> first | rfl | omega
  · exact ho _ fun hc => by have := hr _ hc; rw [List.length_take] at this; omega
theorem tail_last (hr : ∀ w, cls (lp w) → w.length ≤ 58) (ho : OffBy cls τ τ') {v : List (V L)}
    (h : ∀ y ∈ tail rp lp v, τ' y = τ y) : τ' (lp v) = τ (lp v) := by
  by_cases h58 : v.length ≤ 58
  · exact h _ (by simp [tail, h58])
  · exact ho _ fun hc => h58 (hr _ hc)
end Tail

end Gyre.Async.Base.Luck
