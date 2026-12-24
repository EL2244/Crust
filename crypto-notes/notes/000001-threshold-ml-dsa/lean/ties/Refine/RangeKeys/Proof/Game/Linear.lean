import Refine.RangeKeys.Proof.Game.Shares
import Refine.RangeKeys.Proof.DecodeMath
/-! # Interpolation and scores -/
noncomputable section
namespace Refine.RangeKeys.Bridge
open Common Rust Spec Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call bodyBytes padBytes)
open _root_.RangeKeys (Setting Party Label Op Cover Coins Request Ask Need act real Full.poly Full.Point Full.Move Full.host)

open Polynomial Finset in
/-- The Lagrange weights carry a polynomial of small degree from the points to z. -/
theorem lagrange_eval {p : Vals} (hd : p.Nodup) {n : ℕ} (hn : p.length = n + 1) {P : Fq[X]} (hP : P.natDegree ≤ n) (z : Fq) :
    ∑ j ∈ range (n + 1), (lagrange p z)[j]! * P.eval p[j]! = P.eval z := by
  obtain ⟨L, h1, h2, h3⟩ := interpolant p ((List.range (n + 1)).map fun j => P.eval p[j]!) hd n hn
  have : L = P := by
    refine eq_of_natDegree_lt_card_of_eval_eq L P (f := fun j : Fin (n + 1) => p[j.val]!)
      (fun i j e => Fin.ext (get_inj hd (i.isLt.trans_eq hn.symm) (j.isLt.trans_eq hn.symm) e)) (fun j => ?_) (by simp; omega)
    rw [h2 j j.isLt, range_map_get _ j.isLt]
  rw [← this, ← h3, Spec.inner, lagrange_length, hn]
  exact sum_congr rfl fun j hj => by rw [range_map_get _ (mem_range.1 hj), this]
theorem blend_length (rows : List Vals) (w : Vals) (a n : ℕ) : (blend rows w a n).length = n := by simp [blend]
theorem blend_get (rows : List Vals) (w : Vals) (a : ℕ) {n k : ℕ} (h : k < n) :
    (blend rows w a n)[k]! = ∑ j ∈ Finset.range w.length, w[j]! * (rows[j]!)[a + k]! := range_map_get _ h
theorem base_length (g : Group) (i : ℕ) : (g.base i).length = g.f + 1 := by simp [Group.base]
theorem small_nodup {S : List ℕ} (hd : S.Nodup) (h : ∀ x ∈ S, x ≤ 128) : (points S).Nodup :=
  hd.map_on fun x hx y hy e => (cast_inj (by have := h x hx; rw [q_val]; omega) (by have := h y hy; rw [q_val]; omega)).1 e
theorem base_nodup {g : Group} (hg : g.Ok) (i : ℕ) : (g.base i).Nodup ∧ ∀ x ∈ g.base i, x ≤ g.n := by
  obtain ⟨a, b, c, d, -⟩ := group_sizes hg
  refine ⟨List.nodup_cons.2 ⟨by simp, List.nodup_range.map_on fun x hx y hy e => ?_⟩, fun x hx => ?_⟩
  · have hx := List.mem_range.1 hx; have hy := List.mem_range.1 hy
    have := (Nat.ModEq.add_left_cancel' i (Nat.succ_injective e : (i + x) % g.n = (i + y) % g.n))
    exact Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega)
  · rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact Nat.mod_lt _ (by omega)
theorem base_points {g : Group} (hg : g.Ok) (i : ℕ) : (points (g.base i)).Nodup :=
  small_nodup (base_nodup hg i).1 fun x hx => ((base_nodup hg i).2 x hx).trans (group_sizes hg).2.1
theorem points_get (S : List ℕ) (j : ℕ) : (points S)[j]! = ((S[j]! : ℕ) : Fq) := by
  by_cases h : j < S.length
  · simp [points, h]
  · simp [points, h]; rfl
/-- At a point of the base the weights pick the row of that point. -/
theorem pointsAt_base {g : Group} (hg : g.Ok) (i : ℕ) (rows : List Vals) {j : ℕ} (hj : j < g.f + 1)
    (hl : rows[j]!.length = rows[0]!.length) : pointsAt g i rows (g.base i)[j]! = rows[j]! := by
  refine list_ext! (by rw [pointsAt, blend_length, hl]) fun k hk => ?_
  rw [pointsAt, blend_length] at hk
  obtain ⟨L, -, h2, h3⟩ := interpolant (points (g.base i)) ((List.range (g.f + 1)).map fun j => (rows[j]!)[k]!) (base_points hg i) g.f
    (by simp [points, base_length])
  have := h3 (points (g.base i))[j]!
  rw [h2 j hj, range_map_get _ hj, points_get] at this
  rw [pointsAt, blend_get _ _ _ hk, ← this, Spec.inner, Nat.zero_add]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [range_map_get _ (by simpa [points, base_length] using hm)]
/-- Rows on polynomials of degree f give the values of these polynomials. -/
theorem pointsAt_poly {g : Group} (hg : g.Ok) (i : ℕ) (rows : List Vals) (P : ℕ → Polynomial Fq) (hP : ∀ k, (P k).natDegree ≤ g.f)
    (h : ∀ j < g.f + 1, ∀ k < rows[0]!.length, (rows[j]!)[k]! = (P k).eval (((g.base i)[j]! : ℕ) : Fq)) (m : ℕ) {k : ℕ}
    (hk : k < rows[0]!.length) : (pointsAt g i rows m)[k]! = (P k).eval (m : Fq) := by
  rw [pointsAt, blend_get _ _ _ hk, ← lagrange_eval (base_points hg i) (n := g.f) (by simp [points, base_length]) (hP k),
    lagrange_length, show (points (g.base i)).length = g.f + 1 by simp [points, base_length]]
  exact Finset.sum_congr rfl fun j hj => by rw [Nat.zero_add, h j (Finset.mem_range.1 hj) k hk, points_get]

theorem scores_length (v : Vals) (n : ℕ) (w : Vals) : (scores v n w).length = 8 := by simp [scores]
theorem scores_get {v : Vals} {n : ℕ} (hv : 1314 * n ≤ v.length) (w : Vals) {r : ℕ} (hr : r < 8) : (scores v n w)[r]! =
    v[1314 * n + r]! + ∑ a ∈ Finset.range n, w[r * (1314 + n) + 1314 + a]! *
      ∑ k ∈ Finset.range 1314, v[1314 * a + k]! * w[r * (1314 + n) + k]! := by
  rw [scores, range_map_get _ hr, score]
  simp only [List.length_range, Nat.add_zero, Nat.sub_zero]
  refine congrArg _ (Finset.sum_congr rfl fun a ha => ?_)
  have ha := Finset.mem_range.1 ha
  have e : (List.range n)[a]! = a := by simp [ha]
  rw [e, Spec.inner, cut_length, min_eq_left (by omega)]
  exact congrArg _ (Finset.sum_congr rfl fun k hk => by rw [cut_get _ _ _ _ (Finset.mem_range.1 hk), cut_get _ _ _ _ (Finset.mem_range.1 hk)])
/-- Scores are linear. -/
theorem scores_blend {rows : List Vals} {u : Vals} {n : ℕ} (h : ∀ j < u.length, 1314 * n ≤ rows[j]!.length) (w : Vals) :
    scores (blend rows u 0 (1314 * n + 8)) n w = blend (rows.map (scores · n w)) u 0 8 ∨ rows.length < u.length := by
  refine (lt_or_ge rows.length u.length).symm.imp (fun hl => ?_) id
  refine list_ext! (by rw [scores_length, blend_length]) fun r hr => ?_
  rw [scores_length] at hr
  have e : ∀ j ∈ Finset.range u.length, u[j]! * ((rows.map (scores · n w))[j]!)[0 + r]! = u[j]! * (rows[j]!)[1314 * n + r]! +
      ∑ a ∈ Finset.range n, u[j]! * (w[r * (1314 + n) + 1314 + a]! *
        ∑ k ∈ Finset.range 1314, (rows[j]!)[1314 * a + k]! * w[r * (1314 + n) + k]!) := fun j hj => by
    have hj := Finset.mem_range.1 hj
    rw [Nat.zero_add, getElem!_pos (rows.map _) j (by simp; omega), List.getElem_map, ← getElem!_pos rows j (by omega),
      scores_get (h j hj) _ hr, mul_add, Finset.mul_sum]
  rw [scores_get (by rw [blend_length]; omega) _ hr, blend_get _ _ _ hr, Finset.sum_congr rfl e, blend_get _ _ _ (by omega),
    Finset.sum_add_distrib]
  simp only [Nat.zero_add, Finset.mul_sum]
  refine congrArg _ (Eq.symm ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 ha; have := Finset.mem_range.1 hk
  rw [blend_get _ _ _ (by omega), Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Nat.zero_add]; ring
/-- The linear map of the weights gives the scores of a holding. -/
theorem weighing_eq {G : Setting} (sam : Sampler G) (w : Vals) (σ : Fin G.Λ → Op) (v : Fin G.Λ → Share) (m : Fin 8 → Fq) :
    List.ofFn (m + weighing sam w fun b => (σ b, v b)) = scores (flat σ v ++ List.ofFn m) G.Λ w := by
  refine list_ext! (by rw [scores_length, List.length_ofFn]) fun r hr => ?_
  rw [List.length_ofFn] at hr
  rw [scores_get (by rw [List.length_append, flat_length]; omega) _ hr, ofFn_get _ ⟨r, hr⟩, append_get!, flat_length,
    if_neg (by omega), Nat.add_sub_cancel_left, ofFn_get _ ⟨r, hr⟩, Finset.sum_range]
  simp only [weighing, Pi.add_apply, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.proj_apply, LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => congrArg _ ?_)
  rw [show 1314 = 17 + 17 + 5 * 256 from rfl, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range, Finset.sum_range,
    Finset.sum_range, show 17 + 17 + 5 * 256 = 1314 from rfl]
  have := shareAt_flat σ v (List.ofFn m) a
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> refine Finset.sum_congr rfl fun k _ => ?_
  · have := k.isLt
    rw [flat_get _ _ _ _ (by omega), List.append_assoc, append_get!, if_pos (by rw [List.length_ofFn]; omega), ofFn_get, mul_comm]
  · rw [← this, mul_comm, add_assoc, ← add_assoc (1314 * _)]; rfl
  · rw [← this, mul_comm, add_assoc, ← add_assoc (1314 * _)]; rfl
/-- Scores at the base follow from the scores at the first f + 1 parties. -/
theorem atBase_eq {g : Group} (hg : g.Ok) (i : ℕ) {rows : List Vals} {n N : ℕ} (hN : N = g.n) (hl : rows.length = g.f + 1)
    (h : ∀ j < g.f + 1, rows[j]!.length = 1314 * n + 8) (w : Vals) (sc : Fin N → Fin 8 → Fq)
    (hs : ∀ j, List.ofFn (sc j) = scores (pointsAt g i rows (j.val + 1)) n w) : rows.map (scores · n w) = atBase g i sc := by
  obtain ⟨a, b, c, d, -⟩ := group_sizes hg
  have len : ∀ z, (lagrange (points (g.base i)) z).length = g.f + 1 := fun z => by simp [points, base_length]
  refine list_ext! (by simp [atBase, hl, base_length]) fun j hj => ?_
  rw [List.length_map, hl] at hj
  rw [atBase, getElem!_pos (List.map _ (g.base i)) j (by simpa [base_length] using hj), List.getElem_map,
    ← getElem!_pos (g.base i) j (by simpa [base_length] using hj)]
  refine list_ext! (by rw [blend_length, getElem!_pos _ j (by simpa [hl] using hj), List.getElem_map, scores_length]) fun r hr => ?_
  have hr : r < 8 := by rwa [getElem!_pos _ j (by simpa [hl] using hj), List.getElem_map, scores_length] at hr
  obtain ⟨L, h1, h2, h3⟩ := interpolant (points (g.base i)) ((List.range (g.f + 1)).map fun j => ((rows.map (scores · n w))[j]!)[r]!)
    (base_points hg i) g.f (by simp [points, base_length])
  have := h2 j hj
  rw [range_map_get _ hj, points_get] at this
  rw [← this, blend_get _ _ _ hr, ← lagrange_eval (p := points (List.range' 1 (g.f + 1))) (small_nodup List.nodup_range' fun x hx => by
    have := List.mem_range'_1.1 hx; omega) (n := g.f) (by simp [points]) h1, lagrange_length,
    show (points (List.range' 1 (g.f + 1))).length = g.f + 1 by simp [points]]
  refine Finset.sum_congr rfl fun k hk => congrArg _ ?_
  have hk := Finset.mem_range.1 hk
  rw [take_get! _ _ _ hk, ofFn_get _ ⟨k, by omega⟩, hs, pointsAt, h 0 (by omega),
    (scores_blend (fun j hj => by rw [h j (len _ ▸ hj)]; omega) w).resolve_right (by rw [len]; omega), Nat.zero_add,
    blend_get _ _ _ hr, points_get, ← h3, Spec.inner, show (List.range' 1 (g.f + 1))[k]! = k + 1 by simp [hk, add_comm 1 k]]
  exact Finset.sum_congr rfl fun m hm => by rw [range_map_get _ (len _ ▸ Finset.mem_range.1 hm), Nat.zero_add]

end Refine.RangeKeys.Bridge
