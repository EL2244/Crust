import Refine.RangeKeys.Proof.Game.Linear
import Refine.RangeKeys.Proof.Decode
/-! # Decoding beside f false senders -/
noncomputable section
namespace Refine.RangeKeys.Bridge
open Common Rust Spec Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call bodyBytes padBytes)
open _root_.RangeKeys (Setting Party Label Op Cover Coins Request Ask Need act real Full.poly Full.Point Full.Move Full.host)

open Polynomial

theorem pick_at {α : Type} [Inhabited α] (l : List α) (t : List ℕ) {k : ℕ} (h : k < t.length) : (pick l t)[k]! = l[t[k]!]! := by
  rw [pick_get _ _ h, getElem!_pos t k h]
/-- One sifting keeps the listed places whose weighted sum lies on the true polynomial. -/
theorem sift_finds {x : Vals} (hd : x.Nodup) (rows : List Vals) (f : ℕ) (w : Vals) (P : Fq[X]) (hP : P.natDegree ≤ f)
    {S : List ℕ} (hS : S.Nodup) (hin : ∀ j ∈ S, j < x.length) (T : Finset ℕ) (hT : ∀ j ∈ T, j ∈ S ∧ P.eval x[j]! = Spec.inner rows[j]! w)
    (h1 : 2 * f + 1 ≤ T.card) (h2 : S.length ≤ T.card + f) :
    sift x rows f w S = some (S.filter fun j => P.eval x[j]! = Spec.inner rows[j]! w) := by
  have e : pick S ((List.range (pick x S).length).filter fun k => P.eval (pick x S)[k]! =
      ((pick rows S).map (Spec.inner · w))[k]!) = S.filter fun j => P.eval x[j]! = Spec.inner rows[j]! w := by
    conv_rhs => rw [← List.map_id S, map_eq_range S id, List.filter_map]
    rw [pick_length, pick]
    refine congrArg _ (List.filter_congr fun k hk => ?_)
    have hk := List.mem_range.1 hk
    rw [pick_at _ _ hk, getElem!_pos (List.map _ _) k (by simpa using hk), List.getElem_map,
      ← getElem!_pos (pick rows S) k (by simpa using hk), pick_at _ _ hk]
    rfl
  have l : T.card ≤ (S.filter fun j => P.eval x[j]! = Spec.inner rows[j]! w).length := by
    rw [← List.toFinset_card_of_nodup (hS.filter _)]
    exact Finset.card_le_card fun j hj => List.mem_toFinset.2 (List.mem_filter.2 ⟨(hT j hj).1, by simpa using (hT j hj).2⟩)
  rw [← e, pick_length] at l
  rw [sift, agreeing_finds (pick x S) _ f (hS.map_on fun i hi j hj e => get_inj hd (hin i hi) (hin j hj) e) (by simp) P hP _ rfl
    (h1.trans l) ((pick_length x S).trans_le (h2.trans (Nat.add_le_add_right l f))), ← e]
  rfl

theorem decodes : Decodes := fun x rows f len w p T hx hr hl hw hp hT h1 h2 => by
  intro right hon
  have hd : (points x).Nodup := small_nodup (hx.1.imp Nat.ne_of_lt) fun a ha => (hx.2 a ha).2
  have xl : (points x).length = x.length := by simp [points]
  let P (u : Vals) : Fq[X] := ∑ k ∈ Finset.range len, C u[k]! * p k
  have deg : ∀ u, (P u).natDegree ≤ f := fun u =>
    natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_le ..).trans (hp k)
  have ev : ∀ u (j : ℕ), (P u).eval (points x)[j]! = Spec.inner (right j) u := fun u j => by
    simp only [P, eval_finsetSum, eval_mul, eval_C, Spec.inner, right, List.length_map, List.length_range, points_get]
    exact Finset.sum_congr rfl fun k hk => by rw [range_map_get _ (Finset.mem_range.1 hk), mul_comm]
  have half : w.length / 2 = len := by omega
  have s1 := sift_finds hd rows f (w.take len) _ (deg (w.take len)) List.nodup_range (fun j hj => xl ▸ List.mem_range.1 hj) T
    (fun j hj => ⟨List.mem_range.2 (hT j hj), by rw [ev, hon j hj]⟩) h1 (by simpa using h2)
  have s2 := sift_finds hd rows f (w.drop len) _ (deg (w.drop len)) (List.nodup_range.filter fun j =>
    (P (w.take len)).eval (points x)[j]! = Spec.inner rows[j]! (w.take len)) (fun j hj => xl ▸ List.mem_range.1 (List.mem_filter.1 hj).1) T
    (fun j hj => ⟨List.mem_filter.2 ⟨List.mem_range.2 (hT j hj), by rw [ev, hon j hj]; simp⟩, by rw [ev, hon j hj]⟩) h1
    ((List.length_filter_le ..).trans (by simpa using h2))
  generalize hk : List.filter _ (List.filter _ (List.range x.length)) = kept at s2
  have mem : ∀ j, j ∈ kept ↔ j < x.length ∧ Spec.inner (right j) (w.take len) = Spec.inner rows[j]! (w.take len) ∧
      Spec.inner (right j) (w.drop len) = Spec.inner rows[j]! (w.drop len) := fun j => by
    simp only [← hk, List.mem_filter, List.mem_range, ev, decide_eq_true_eq, and_assoc]
  have nd : kept.Nodup := hk ▸ (List.nodup_range.filter _).filter _
  have sub : ∀ j ∈ T, j ∈ kept := fun j hj => (mem j).2 ⟨hT j hj, by rw [hon j hj], by rw [hon j hj]⟩
  refine ⟨atZero (pick (points x) (kept.take (f + 1))) (pick rows (kept.take (f + 1))) (f + 1),
    pick x ((List.range x.length).filter (· ∉ kept)), by simp only [robust, half, s1, s2, bind, Option.bind, pure], fun j hj c => ?_, fun bad => ?_⟩
  · obtain ⟨i, hi, e⟩ := List.mem_map.1 c
    rw [List.mem_filter, List.mem_range] at hi
    have := get_inj hd (xl ▸ hi.1) (xl ▸ hT j hj) (by rw [points_get, points_get, e])
    exact (by simpa using hi.2 : i ∉ kept) (this ▸ sub j hj)
  have same : ∀ j, j ∈ kept ↔ j ∈ T := fun j => ⟨fun h => by_contra fun c =>
    (bad j ((mem j).1 h).1 c).elim (fun k => k ((mem j).1 h).2.1.symm) fun k => k ((mem j).1 h).2.2.symm, sub j⟩
  refine ⟨?_, by simp only [same]⟩
  have big : f + 1 ≤ kept.length := by
    rw [← List.toFinset_card_of_nodup nd]
    exact le_trans (by omega) (Finset.card_le_card fun j hj => List.mem_toFinset.2 (sub j hj))
  have tl : (kept.take (f + 1)).length = f + 1 := by simp [big]
  have onT : ∀ k < f + 1, (kept.take (f + 1))[k]! ∈ T := fun k hk => (same _).1 (List.mem_of_mem_take (by
    rw [getElem!_pos (kept.take (f + 1)) k (hk.trans_eq tl.symm)]; exact List.getElem_mem _))
  have r0 : (pick rows (kept.take (f + 1)))[0]!.length = len := by
    rw [pick_at _ _ (by omega), hon _ (onT 0 (by omega))]; simp [right]
  have pn : (pick (points x) (kept.take (f + 1))).Nodup := (nd.sublist (List.take_sublist ..)).map_on fun i hi j hj e =>
    get_inj hd (xl ▸ ((mem i).1 (List.mem_of_mem_take hi)).1) (xl ▸ ((mem j).1 (List.mem_of_mem_take hj)).1) e
  rw [atZero, r0, List.take_of_length_le (l := pick (points x) _) (by rw [pick_length, tl])]
  refine List.map_congr_left fun k hk => ?_
  rw [← lagrange_eval pn (n := f) (by rw [pick_length, tl]) (hp k), lagrange_length, pick_length, tl]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [pick_at _ _ (hj.trans_eq tl.symm), pick_at _ _ (hj.trans_eq tl.symm), hon _ (onT j hj), Nat.zero_add, range_map_get _ (List.mem_range.1 hk), points_get]

end Refine.RangeKeys.Bridge
