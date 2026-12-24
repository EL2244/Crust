import Refine.Freshet.Statement.Prepare.Bridge
import Refine.Freshet.Proof.Finds
import Refine.RangeKeys.Proof.DecodeMath
/-! # Decoding the rows of a party outside the base -/
noncomputable section
namespace Refine.Freshet.Prepare.Laying
open Common Rust Classical Spec Polynomial
open Refine.RangeKeys.Spec (Vals cut inner lagrange points blend)
open Refine.RangeKeys (range_map_get interpolant get_inj cast_inj list_ext!)
variable {O : Oracles} {g : Group}

theorem parties_nodup : g.s.parties.Nodup := List.nodup_range' 1
theorem points_nodup {S : List ℕ} (hd : S.Nodup) (h : ∀ i ∈ S, 1 ≤ i ∧ i ≤ 128) : (points S).Nodup :=
  hd.map_on fun x hx y hy e => (cast_inj ((h x hx).2.trans_lt (by decide)) ((h y hy).2.trans_lt (by decide))).1 e
theorem map_get {α : Type} [Inhabited α] (S : List ℕ) (f : ℕ → α) {k : ℕ} (h : k < S.length) : (S.map f)[k]! = f S[k]! := by
  simp [h]
theorem count_places (S : List ℕ) (p : ℕ → Bool) : ((List.range S.length).filter fun k => p S[k]!).length = (S.filter p).length := by
  have e : S = (List.range S.length).map (S[·]!) := list_ext! (by simp) fun i hi => (range_map_get (S[·]!) hi).symm
  conv_rhs => rw [e, List.filter_map, List.length_map]
  rfl

/-- If few values miss a polynomial of degree f, the senders on it are kept. -/
theorem sift_eq {S : List ℕ} (nd : S.Nodup) (hS : ∀ i ∈ S, 1 ≤ i ∧ i ≤ 128) (y : ℕ → Fq) {Q : Fq[X]} (hQ : Q.natDegree ≤ g.s.f)
    (few : 2 * (S.filter fun l : ℕ => Q.eval (l : Fq) ≠ y l).length + g.s.f + 1 ≤ S.length) :
    sift g S y = S.filter fun l : ℕ => Q.eval (l : Fq) = y l := by
  obtain ⟨L, hL, -, eL⟩ := interpolant (points (S.take (g.s.f + 1))) (S.map y)
    (points_nodup (nd.sublist (List.take_sublist _ _)) fun i hi => hS i (List.mem_of_mem_take hi)) g.s.f (by simp [points]; omega)
  have near := decodes S (S.map fun l : ℕ => y l - L.eval (l : Fq)) g.s.f (Q - L) nd hS (by simp)
    ((natDegree_sub_le _ _).trans (max_le hQ hL)) (by
      rw [← count_places] at few
      rwa [List.filter_congr fun k hk => by
        rw [map_get _ _ (List.mem_range.1 hk), eval_sub, decide_eq_decide.2 (not_congr sub_left_inj)]])
  simp only [sift, eL, near, eval_sub, sub_left_inj]

/-- Values on polynomials of degree below the number of points give their coefficients. -/
theorem coefficients_eq {S : List ℕ} (nd : S.Nodup) (hS : ∀ i ∈ S, 1 ≤ i ∧ i ≤ 128) {f len : ℕ} (hl : S.length = f + 1)
    (p : ℕ → Fq[X]) (hp : ∀ k, (p k).natDegree ≤ f) (v : ℕ → Vals)
    (hv : ∀ l ∈ S, v l = (List.range len).map fun k => (p k).eval (l : Fq)) :
    coefficients (S.map v) (points S) 0 len = (List.range (f + 1)).map fun e => (List.range len).map fun k => (p k).coeff e := by
  have lp : (points S).length = f + 1 := by simp [points, hl]
  have inj : Set.InjOn ((points S)[·]!) (Finset.range (f + 1) : Finset ℕ) := fun i hi j hj e =>
    get_inj (points_nodup nd hS) (by simpa [lp] using hi) (by simpa [lp] using hj) e
  simp only [coefficients, toCoefficients, lp, List.map_map]
  refine List.map_congr_left fun e _ => List.map_congr_left fun k hk => ?_
  have deg : (p k).degree < (Finset.range (f + 1)).card := by
    rw [Finset.card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le (hp k))
  rw [Lagrange.eq_interpolate inj deg, Lagrange.interpolate_apply, finsetSum_coeff, List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  have hm : S[j]! ∈ S := by rw [getElem!_pos S j (by omega)]; exact List.getElem_mem _
  rw [range_map_get _ hj, map_get _ _ (by omega), hv _ hm, Nat.zero_add, range_map_get _ (List.mem_range.1 hk), coeff_C_mul,
    mul_comm, points, map_get _ _ (by omega)]

/-- The same for the folded values of senders, of which 2f + 1 are true and at most f are false. -/
theorem fold_eq {S : List ℕ} (hS : S.Sublist g.s.parties) (ok : g.s.Ok) {len : ℕ} (p : ℕ → Fq[X]) (hp : ∀ k, (p k).natDegree ≤ g.s.f)
    (sent right : ℕ → Vals) (hr : ∀ l, right l = (List.range len).map fun k => (p k).eval (l : Fq)) (w : Vals)
    (many : 2 * g.s.f < (S.filter fun l => sent l = right l).length) (few : (S.filter fun l => sent l ≠ right l).length ≤ g.s.f) :
    (if 2 * g.s.f < S.length then sift g S fun l => inner (sent l) w else S) =
      S.filter fun l => inner (right l) w = inner (sent l) w := by
  have split := List.length_eq_length_filter_add (l := S) fun l => sent l = right l
  let Q : Fq[X] := ∑ k ∈ Finset.range len, p k * C w[k]!
  have eQ : ∀ l : ℕ, Q.eval (l : Fq) = inner (right l) w := fun l => by
    rw [hr, RangeKeys.Spec.inner, eval_finsetSum, List.length_map, List.length_range]
    exact Finset.sum_congr rfl fun k hk => by rw [range_map_get _ (Finset.mem_range.1 hk), eval_mul, eval_C]
  have sub : (S.filter fun l : ℕ => Q.eval (l : Fq) ≠ inner (sent l) w).length ≤ (S.filter fun l => sent l ≠ right l).length :=
    (List.monotone_filter_right S fun l h => by
      simp only [eQ, decide_eq_true_eq] at h ⊢
      exact fun e => h (by rw [e])).length_le
  simp only [← decide_not] at split
  rw [if_pos (by omega), sift_eq (Q := Q) (parties_nodup.sublist hS)
    (fun i hi => (mem_parties.1 (hS.subset hi)).imp_right (·.trans ok.2)) _
    (natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_mul_C_le _ _).trans (hp k)) (by simp only [ne_eq] at *; omega)]
  simp only [eQ]

theorem rowsDecode (O : Oracles) : RowsDecode O := by
  intro g x columns seed p ok len sent right wrong pos hp many few part
  have keep : ∀ (S : List ℕ) (w : Vals), (S.filter fun l => inner (right l) w = inner (sent l) w).filter (fun l => sent l = right l) =
      S.filter fun l => sent l = right l := fun S w => by
    rw [List.filter_filter]
    exact List.filter_congr fun l _ => by by_cases c : sent l = right l <;> simp [c]
  have s0 : (g.s.parties.filter (sent · ≠ [])).filter (fun l => sent l = right l) = g.s.parties.filter fun l => sent l = right l := by
    rw [List.filter_filter]
    refine List.filter_congr fun l _ => ?_
    by_cases c : sent l = right l
    · simp [c, right]; omega
    · simp [c]
  have w0 : ((g.s.parties.filter (sent · ≠ [])).filter fun l => sent l ≠ right l) = wrong := by
    rw [List.filter_filter]
    exact List.filter_congr fun l _ => by rw [Bool.decide_and, Bool.and_comm]
  have f0 := fold_eq List.filter_sublist ok p hp sent right (fun _ => rfl) ((coins O seed (2 * len)).drop (len * 0))
    (s0 ▸ many) (w0 ▸ few)
  have f1 := fold_eq (List.filter_sublist.trans List.filter_sublist) ok p hp sent right (fun _ => rfl) ((coins O seed (2 * len)).drop (len * 1))
    (by rw [keep _ ((coins O seed (2 * len)).drop (len * 0)), s0]; exact many)
    (((List.filter_sublist.filter _).length_le).trans (w0 ▸ few))
  have last : ((g.s.parties.filter (sent · ≠ [])).filter fun l => inner (right l) ((coins O seed (2 * len)).drop (len * 0)) =
      inner (sent l) ((coins O seed (2 * len)).drop (len * 0))).filter (fun l =>
      inner (right l) ((coins O seed (2 * len)).drop (len * 1)) = inner (sent l) ((coins O seed (2 * len)).drop (len * 1))) =
      g.s.parties.filter fun l => sent l = right l := by
    rw [← s0, List.filter_filter]
    refine List.filter_congr fun l hl => ?_
    by_cases c : sent l = right l
    · simp [c]
    · obtain ⟨r, hr, ne⟩ := part l (w0 ▸ List.mem_filter.2 ⟨hl, by simpa using c⟩)
      have : r = 0 ∨ r = 1 := by omega
      rcases this with rfl | rfl <;> simp only [c, ne.symm, decide_false, Bool.and_false, Bool.false_and]
  rw [← f0] at f1 last
  rw [← f1] at last
  have close : ∀ S : List ℕ, S = g.s.parties.filter (fun l => sent l = right l) → (if S.length ≤ 2 * g.s.f then .error .Columns else
      .ok (coefficients ((S.take (g.s.f + 1)).map sent) (points (S.take (g.s.f + 1))) 0 len) : Except Spec.Abort _) =
      .ok ((List.range (g.s.f + 1)).map fun e => (List.range len).map fun k => (p k).coeff e) := by
    rintro _ rfl
    rw [if_neg (by omega)]
    refine congrArg _ (coefficients_eq ((parties_nodup.filter _).sublist (List.take_sublist _ _)) (fun i hi => ?_)
      (by rw [List.length_take]; omega) p hp sent fun l hl => ?_)
    · exact (mem_parties.1 (List.mem_filter.1 (List.mem_of_mem_take hi)).1).imp_right (·.trans ok.2)
    · simpa using (List.mem_filter.1 (List.mem_of_mem_take hl)).2
  exact close _ last

end Refine.Freshet.Prepare.Laying
