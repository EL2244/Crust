import Potluck.Spec.StaticSketch
import Potluck.Threshold.Lagrange
import Potluck.Checks.Combine
/-! The table and the sketch release nothing about hidden nodes. -/
namespace Faest.Static.Sketch
open Checks Ctx UPoly
open GF (sumOver)
variable {G : Group} {m : Nat} {ι κ : Type}

theorem total_nil (f : ι → GF m) : total [] f = 0 := rfl
theorem total_zero (l : List ι) : total l (fun _ => (0 : GF m)) = 0 := Thr.Shamir.sumL_zero fun _ _ => rfl
theorem total_append (l l' : List ι) (f : ι → GF m) : total (l ++ l') f = total l f + total l' f := by
  induction l with
  | nil => exact (GF.zero_add _).symm
  | cons a l ih => rw [List.cons_append, total_cons, total_cons, ih, GF.add_assoc]
theorem total_flatMap (l : List ι) (g : ι → List κ) (f : κ → GF m) :
    total (l.flatMap g) f = total l fun i => total (g i) f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, total_append, ih, total_cons]
theorem total_comm (l : List ι) (l' : List κ) (f : ι → κ → GF m) :
    total l (fun i => total l' (f i)) = total l' fun j => total l (f · j) := by
  induction l with
  | nil => exact (total_zero _).symm
  | cons a l ih => simp only [total_cons, ih, total_add]

theorem sum_padded (l : List ι) (f g : ι → GF m) (n : Nat) (h : l.length ≤ n) :
    (sumOver fun j : Fin n => (l.map f).getD j 0 * (l.map g).getD j 0) = total l fun i => f i * g i := by
  induction l generalizing n with
  | nil => exact Thr.Shamir.sumL_zero fun _ _ => GF.zero_mul _
  | cons a l ih =>
    cases n with
    | zero => cases h
    | succ n =>
      rw [total_cons, ← ih n (Nat.le_of_succ_le_succ h)]
      simp only [sumOver, List.finRange_succ, List.foldr_cons, List.foldr_map]; rfl

theorem visible_get (ch3) (v : G.Nodes) {j} (h : G.C.hidden (BitVec.setWidth _ ch3) (j + 1) = false) :
    (visible G ch3 v).getD j 0 = v.getD j 0 := by
  by_cases hj : j < 2 * G.C.P.L - 2
  · rw [vgetD _ hj, vgetD _ hj]; simp [visible, h]
  · simp [Vector.getD, hj]

theorem table_release (ch3) (v : G.Nodes) : (Code.table G).release ch3 v = G.select v ch3 := by
  simp only [Code.release, Code.table, Group.select, List.map_map]
  refine List.map_congr_left fun c hc => ?_
  obtain ⟨h0, h1, -⟩ := (mem_revealed _ _).1 hc
  have hj : c - 1 < 2 * G.C.P.L - 2 := by omega
  simp only [Function.comp, Fin.getElem_fin, Vector.getElem_ofFn]
  refine (Thr.Shamir.sumL_single (List.nodup_finRange _) (List.mem_finRange ⟨c - 1, hj⟩) fun i hi => ?_).trans ?_
  · rw [ite_eq_right fun e => hi (Fin.ext (by simp only; omega)), GF.zero_mul]
  · rw [ite_eq_left (Nat.sub_add_cancel h0), GF.one_mul, vgetD _ hj]

theorem table_safe : (Code.table G).Safe := fun ch3 v _ => by
  rw [table_release, table_release]
  refine List.map_congr_left fun c hc => ?_
  obtain ⟨h0, -, h, -⟩ := (mem_revealed _ _).1 hc
  exact (visible_get ch3 v (by rwa [Nat.sub_add_cancel h0])).symm

/-! ### A layer has few hidden nodes -/

theorem anc_gap {a b c : Nat} (ha : isAnc a c = true) (hb : isAnc b c = true) (h : a < b) : 2 * a + 1 ≤ b := by
  induction c using Nat.strongRecOn with
  | _ c ih =>
    have := isAnc_le hb
    rcases (isAnc_iff _ _).1 ha with e | ⟨_, ha'⟩
    · omega
    rcases (isAnc_iff _ _).1 hb with e | ⟨_, hb'⟩
    · have := isAnc_le ha'; omega
    · exact ih _ (by omega) ha' hb'

theorem edge_succ (P : Params) (h) : edge P (h + 1) = edge P h / 2 := by
  rw [edge, edge, Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem length_le_of_owner {R : Nat → Nat → Prop} (n : Nat) (l : List Nat) (hl : l.Nodup) (h : ∀ a ∈ l, ∃ i, i < n ∧ R a i)
    (hu : ∀ a ∈ l, ∀ b ∈ l, ∀ i, R a i → R b i → a = b) : l.length ≤ n := by
  induction n generalizing l with
  | zero => cases l with
    | nil => exact Nat.le_refl _
    | cons a l => obtain ⟨_, h, _⟩ := h a List.mem_cons_self; omega
  | succ n ih =>
    obtain ⟨x, hx⟩ : ∃ x, ∀ a ∈ l, R a n → a = x := by
      by_cases e : ∃ x ∈ l, R x n
      · exact e.imp fun x hx a ha r => hu a ha x hx.1 n r hx.2
      · exact ⟨0, fun a ha r => (e ⟨a, ha, r⟩).elim⟩
    have := ih (l.erase x) (hl.erase x) (fun a ha => by
      obtain ⟨ne, ha⟩ := hl.mem_erase_iff.1 ha
      obtain ⟨i, hi, r⟩ := h a ha
      exact ⟨i, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) fun e => ne (hx a ha (e ▸ r)), r⟩)
      fun a ha b hb => hu a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb)
    rw [List.length_erase] at this; split at this <;> omega

theorem hidden_count (C : Ctx) (δ h) : ((layer C.P h).filter (C.hidden δ)).length ≤ rank C.P h := by
  refine Nat.le_min.2 ⟨Nat.le_trans (List.length_filter_le ..) (by simp [layer]), ?_⟩
  refine length_le_of_owner (R := fun a i => isAnc a (C.P.pos i (C.idx δ i)) = true) _ _
    (List.Pairwise.filter _ (List.nodup_range' ..)) (fun a ha => (hidden_iff δ a).1 (List.mem_filter.1 ha).2)
    fun a ha b hb i ra rb => ?_
  have ha := List.mem_range'_1.1 (List.mem_filter.1 ha).1
  have hb := List.mem_range'_1.1 (List.mem_filter.1 hb).1
  have := anc_gap ra rb; have := anc_gap rb ra; have := edge_succ C.P h
  omega

/-! ### The locator -/

theorem locator_length {δ h p} (hp : p ∈ layer G.C.P h) (hh : G.C.hidden δ p = true) :
    (locator G δ h p).length ≤ rank G.C.P h := by
  have hm := List.mem_filter.2 ⟨hp, hh⟩
  refine Nat.le_trans ?_ (hidden_count G.C δ h)
  rw [← Nat.sub_add_cancel (List.length_pos_of_mem hm), ← List.length_erase_of_mem hm, locator]
  induction ((layer G.C.P h).filter (G.C.hidden δ)).erase p with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [List.foldr_cons, length_addCoeffs, List.length_map, List.length_cons] at ih ⊢; omega

theorem locator_root {δ h p a} (ha : a ∈ layer G.C.P h) (hh : G.C.hidden δ a = true) (ne : a ≠ p) :
    evalLow (locator G δ h p) (point G h a) = 0 := by
  have hm := (List.mem_erase_of_ne ne).2 (List.mem_filter.2 ⟨ha, hh⟩)
  rw [locator]
  generalize ((layer G.C.P h).filter (G.C.hidden δ)).erase p = l at hm
  induction l with
  | nil => cases hm
  | cons b l ih =>
    simp only [List.foldr_cons, evalLow_addCoeffs, evalLow_map_mul, evalLow_cons, GF.zero_add] at ih ⊢
    rcases List.mem_cons.1 hm with rfl | hm
    · exact GF.add_self _
    · rw [ih hm, GF.mul_zero, GF.mul_zero, GF.add_zero]

theorem evalLow_total (x : GF m) (p : List (GF m)) (n : Nat) (h : p.length ≤ n) :
    total (List.range n) (fun j => p.getD j 0 * x ^ j) = evalLow p x := by
  induction p generalizing n with
  | nil => exact Thr.Shamir.sumL_zero fun _ _ => GF.zero_mul _
  | cons a p ih =>
    cases n with
    | zero => cases h
    | succ n =>
      rw [List.range_succ_eq_map, total_cons, total_map, evalLow_cons, ← ih n (Nat.le_of_succ_le_succ h), ← total_mul]
      refine congr (congrArg _ (GF.mul_one a)) (total_congr fun j _ => ?_)
      show p.getD j 0 * (x ^ j * x) = _
      rw [GF.mul_comm x, GF.mul_assoc]

theorem pow_pow (x : GF m) (i j : Nat) : (x ^ i) ^ j = x ^ (i * j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [GF.pow_succ, ih, Nat.mul_succ, Thr.Shamir.pow_add]

theorem horner_eq (x : GF m) (f : Nat → GF m) (s n : Nat) :
    (List.range' s n).foldr (fun a acc => f a + acc * x) 0 = total (List.range' s n) fun a => f a * x ^ (a - s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.foldr_cons, total_cons, ih, Nat.sub_self, GF.pow_zero, GF.mul_one, GF.mul_comm, ← total_mul]
    refine congrArg _ (total_congr fun a ha => ?_)
    rw [show a - s = a - (s + 1) + 1 by have := List.mem_range'_1.1 ha; omega, GF.pow_succ, GF.mul_comm x, GF.mul_assoc]

theorem syndrome_eq (v : G.Nodes) (h b j) :
    syndrome G v h b j = total (layer G.C.P h) fun a => v.getD (2 * a + b) 0 * point G h a ^ j :=
  (horner_eq _ _ _ _).trans (total_congr fun a _ => by rw [point, pow_pow, pow_pow, Nat.mul_comm j])

theorem apply_eq (v : G.Nodes) (h b) {n : List G.K} (hn : n.length ≤ rank G.C.P h) :
    total (List.range (rank G.C.P h)) (fun j => n.getD j 0 * ((List.range (rank G.C.P h)).map (syndrome G v h b)).getD j 0) =
      total (layer G.C.P h) fun a => v.getD (2 * a + b) 0 * evalLow n (point G h a) := by
  simp only [← evalLow_total _ n _ hn, ← total_mul]
  rw [total_comm]
  refine total_congr fun j hj => ?_
  rw [show ((List.range (rank G.C.P h)).map (syndrome G v h b)).getD j 0 = syndrome G v h b j by
    simp [List.mem_range.1 hj], syndrome_eq, ← total_mul]
  exact total_congr fun a _ => by rw [← GF.mul_assoc, ← GF.mul_assoc, GF.mul_comm (n.getD j 0)]

def slots (P : Params) : List (Nat × Nat × Nat) :=
  (heights P).flatMap fun h => (List.range (rank P h)).flatMap fun j => [(h, 0, j), (h, 1, j)]

theorem slots_length (P) : (slots P).length = width P := by
  simp [slots, width, List.map_const', Nat.mul_comm]

theorem layout_dot (hw : width G.C.P ≤ 2 * G.C.P.L - 2) (f g) :
    (sumOver fun n : Fin (2 * G.C.P.L - 2) => (layout G f)[n] * (layout G g)[n]) = total (heights G.C.P) fun h =>
      total [0, 1] fun b => total (List.range (rank G.C.P h)) fun j => (f h b).getD j 0 * (g h b).getD j 0 := by
  have e (f) (n : Fin (2 * G.C.P.L - 2)) :
      (layout G f)[n] = ((slots G.C.P).map fun x => (f x.1 x.2.1).getD x.2.2 0).getD n 0 := by
    simp only [layout, slots, Fin.getElem_fin, Vector.getElem_ofFn, List.map_flatMap, List.map_cons, List.map_nil]
  simp only [e]
  rw [sum_padded _ _ _ _ (by rwa [slots_length]), slots, total_flatMap]
  exact total_congr fun h _ => by rw [total_flatMap, total_comm [0, 1]]; rfl

theorem sketch_safe (hw : width G.C.P ≤ 2 * G.C.P.L - 2) : (Code.sketch G).Safe := fun ch3 v _ => by
  simp only [Code.release, Code.sketch, List.map_map]
  refine List.map_congr_left fun c hc => ?_
  obtain ⟨h0, -, hc, hp⟩ := (mem_revealed _ _).1 hc
  simp only [Function.comp, layout_dot hw]
  refine total_congr fun h _ => total_congr fun b _ => ?_
  split
  · next e =>
    rw [apply_eq _ _ _ (locator_length e.2 hp), apply_eq _ _ _ (locator_length e.2 hp)]
    refine total_congr fun a ha => ?_
    cases hh : G.C.hidden (ch3.setWidth _) (2 * a + b + 1)
    · rw [visible_get ch3 v hh]
    · have hb := e.1
      have par := hidden_parent hh
      rw [show (2 * a + b + 1 - 1) / 2 = a by omega] at par
      rw [locator_root ha par fun ea => ?_, GF.mul_zero, GF.mul_zero]
      rw [show 2 * a + b + 1 = c by omega, hc] at hh; cases hh
  · exact total_congr fun _ _ => (GF.zero_mul _).trans (GF.zero_mul _).symm

open Thr.Shamir

theorem normal_scalar [GF.IsField m] {k : Nat} {pt : Fin k → GF m} (hi : ∀ i j, pt i = pt j → i = j) (h0 : ∀ i, pt i ≠ 0)
    (M : Fin k → GF m) :
    let Z (y : GF m) := sumOver fun p => M p * GF.prodOver fun o =>
      ((if o = p then 0 else pt o) + y) * ((if o = p then 0 else pt o) + pt p).inverse
    Deg (k + 1) Z ∧ Z 0 = 0 ∧ ∀ p, Z (pt p) = M p := by
  refine ⟨Deg.sum _ fun p => Deg.smul ?_ _, sumL_zero fun p _ => ?_, fun p => ?_⟩
  · simp only [GF.add_mul]
    exact (Deg.prod (List.finRange k) _ _).mono (by simp)
  · exact (congrArg _ (prodL_zero (List.mem_finRange p) (by rw [ite_eq_left rfl, GF.add_zero, GF.zero_mul]))).trans (GF.mul_zero _)
  · refine (sumL_single (List.nodup_finRange k) (List.mem_finRange p) fun o ho => ?_).trans ?_
    · exact (congrArg _ (prodL_zero (List.mem_finRange p)
        (by rw [ite_eq_right (Ne.symm ho), GF.add_self, GF.zero_mul]))).trans (GF.mul_zero _)
    · refine (congrArg _ (prodL_one fun o => GF.mul_inverse fun e => ?_)).trans (GF.mul_one _)
      replace e := GF.add_eq_zero_iff.1 e
      split at e
      · exact h0 p e.symm
      · exact ‹¬o = p› (hi _ _ e)

theorem alg (a b p : GF m) : b + p = a + p + (a + b) := by rw [GF.add_comm a p, ← GF.add_assoc, add_twice, GF.add_comm]

def poly {k : Nat} (x : GF m) (z : Fin k → GF m) (y : GF m) : GF m := x + sumOver fun d => z d * y ^ (d.val + 1)
theorem poly_deg {k} (x : GF m) (z : Fin k → GF m) : Deg (k + 1) (poly x z) :=
  ((Deg.const _).mono (by omega)).add (Deg.sum _ fun d : Fin k => ((Deg.pow _).smul _).mono (by omega))
theorem poly_zero {k} (x : GF m) (z : Fin k → GF m) : poly x z 0 = x :=
  (congrArg _ (sumL_zero fun d _ => by rw [GF.pow_succ, GF.mul_zero, GF.mul_zero])).trans (GF.add_zero _)
theorem shareOf_get (x : Vector G.K m) (r i) {c} (hc : c < m) :
    (G.shareOf x r i)[c] = poly x[c] (fun d : Fin (G.t - 1) => r[d][c]) (G.point i) := Vector.getElem_ofFn hc

section
variable [GF.IsField G.C.P.lam] (hn : G.n < 2 ^ G.C.P.lam) {head : Vector G.Party (G.t - 1)} (hh : head.toList.Nodup)
include hn hh

omit [GF.IsField G.C.P.lam] in
theorem head_inj (i j : Fin (G.t - 1)) (h : G.point head[i] = G.point head[j]) : i = j :=
  Fin.ext ((List.Nodup.getElem_inj (hi := by simp) (hj := by simp) hh).1 (by simpa using point_inj hn h))

theorem normalise_eq (M : G.Party → Vector G.K m) {c} (hc : c < m) : ∃ Z, (Deg (G.t - 1 + 1) Z ∧ Z 0 = 0 ∧
    ∀ p : Fin (G.t - 1), Z (G.point head[p]) = (M head[p])[c]) ∧ ∀ i, (normalise G head M i)[c] = (M i)[c] + Z (G.point i) :=
  ⟨_, normal_scalar (head_inj hn hh) (fun _ => point_ne_zero hn _) fun p => (M head[p])[c], fun _ => Vector.getElem_ofFn hc⟩

theorem normal_exists (x : Vector G.K m) (pad : G.Party → Vector G.K m) :
    ∃ r', ∀ p : Fin (G.t - 1), G.shareOf x r' head[p] = pad head[p] := by
  have (c : Fin m) : ∃ z : Fin (G.t - 1) → G.K, ∀ p : Fin (G.t - 1), poly x[c.val] z (G.point head[p]) = (pad head[p])[c.val] := by
    obtain ⟨Z, ⟨d, z0, zp⟩, -⟩ := normalise_eq hn hh (fun i => G.plus (pad i) x) c.isLt
    obtain ⟨z, hz⟩ := d.coeffs
    refine ⟨z, fun p => ?_⟩
    have := hz (G.point head[p])
    rw [z0, GF.zero_add, zp, plus_get] at this
    rw [poly, ← this, GF.add_comm, add_twice]
  obtain ⟨z, hz⟩ := Classical.axiomOfChoice this
  refine ⟨Vector.ofFn fun d => Vector.ofFn fun c => z c d, fun p => Vector.ext fun c hc => ?_⟩
  rw [shareOf_get, ← hz ⟨c, hc⟩ p]
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]

theorem normal_public (x : Vector G.K m) (pad : G.Party → Vector G.K m) (r')
    (h : ∀ p : Fin (G.t - 1), G.shareOf x r' head[p] = pad head[p]) (r i) :
    G.plus (G.shareOf x r' i) (pad i) = normalise G head (fun i => G.plus (G.shareOf x r i) (pad i)) i := by
  refine Vector.ext fun c hc => ?_
  obtain ⟨Z, ⟨d, z0, zp⟩, e⟩ := normalise_eq hn hh (fun i => G.plus (G.shareOf x r i) (pad i)) hc
  have := (((poly_deg x[c] fun d : Fin (G.t - 1) => r[d][c]).add (poly_deg x[c] fun d : Fin (G.t - 1) => r'[d][c])).add d).vanish
    (pt := Fin.cases 0 fun p => G.point head[p]) (fun a b => ?_) (fun a => ?_) (G.point i)
  · rw [e, plus_get, plus_get, ← GF.add_eq_zero_iff.1 this, shareOf_get, shareOf_get]
    exact alg ..
  · cases a using Fin.cases <;> cases b using Fin.cases <;> simp only [Fin.cases_zero, Fin.cases_succ]
    · exact fun _ => trivial
    · exact fun e => (point_ne_zero hn _ e.symm).elim
    · exact fun e => (point_ne_zero hn _ e).elim
    · exact fun e => congrArg _ (head_inj hn hh _ _ e)
  · cases a using Fin.cases <;> simp only [Fin.cases_zero, Fin.cases_succ]
    · rw [poly_zero, poly_zero, z0, GF.add_self, GF.add_zero]
    · rw [zp, plus_get, ← h, shareOf_get, shareOf_get, GF.add_self]
end

end Faest.Static.Sketch
