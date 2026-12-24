import Refine.Freshet.Proof.Carry.Values.Rows
import Freshet.Dealing.Proof.Packed
/-! # Scores and polynomials through the points -/
noncomputable section
namespace Refine.Freshet.Whole.Rows
open Common Rust Spec Prepare Classical Function Polynomial Finset
open Refine.RangeKeys (list_ext! range_map_get cut_get append_get! take_get! drop_get! cut_length get_inj)
open Refine.RangeKeys.Bridge (blend_get blend_length points_get ofFn_get flatten_get flatten_length)
open Refine.RangeKeys.Spec (Vals cut lagrange points blend)
open _root_.Freshet
open Refine.Freshet.Prepare.Sharing

/-- The weights in product form give the scores of a row whose values are u, with zeros past its end. -/
theorem masked_score {A K R len : ℕ} {row : Vals} (hl : row.length = len + R) (hA : (len + K - 1) / K = A)
    (w : Fin R → (Fin A → Fq) × (Fin K → Fq)) (m : Fin R → Fq) (u : Fin A → Fin K → Fq) (hm : ∀ r : Fin R, row[len + r.val]! = m r)
    (hu : ∀ a p, u a p = if K * a.val + p.val < len then row[K * a.val + p.val]! else 0) :
    maskedScores row K R (List.ofFn fun r => List.ofFn (w r).2 ++ List.ofFn (w r).1).flatten =
      .ofFn fun r => _root_.RangeKeys.Progress.score (w r) (m r) u := by
  refine list_ext! (by rw [maskedScores_length, List.length_ofFn]) fun r hr => ?_
  rw [maskedScores_length] at hr
  have get : ∀ j < K + A, ((List.ofFn fun r => List.ofFn (w r).2 ++ List.ofFn (w r).1).flatten.drop (weightCount len K * r))[j]! =
      (List.ofFn (w ⟨r, hr⟩).2 ++ List.ofFn (w ⟨r, hr⟩).1)[j]! := fun j hj => by
    rw [drop_get!, weightCount, hA]
    exact flatten_get (m := K + A) _ (fun _ => by simp) ⟨r, hr⟩ hj
  rw [maskedScores_get hl _ _ hr, ofFn_get _ ⟨r, hr⟩, _root_.RangeKeys.Progress.score, hm ⟨r, hr⟩, hA, sum_range]
  refine congrArg _ (sum_congr rfl fun a _ => ?_)
  rw [mul_sum]
  refine Eq.trans ?_ ((sum_subset (s₁ := range (min K (len - K * a.val))) (s₂ := range K) (range_subset_range.2 (min_le_left ..))
    (f := fun k => if h : k < K then (w ⟨r, hr⟩).1 a * ((w ⟨r, hr⟩).2 ⟨k, h⟩ * u a ⟨k, h⟩) else 0) fun k hk hk' => ?_).trans
      (by rw [sum_range]; exact sum_congr rfl fun k _ => dif_pos k.isLt))
  · refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    have c : k < K := by omega
    rw [dif_pos c, hu, if_pos (by dsimp only; omega), get _ (by have := a.isLt; omega), get _ (by omega), append_get!, append_get!,
      List.length_ofFn, if_neg (by omega), if_pos c, Nat.add_sub_cancel_left, ofFn_get, ofFn_get _ ⟨k, c⟩, mul_assoc]
  · have hk := mem_range.1 hk
    rw [dif_pos hk, hu, if_neg (fun c => hk' (mem_range.2 (by dsimp only at c; omega))), mul_zero, mul_zero]
/-- The blend of values of a polynomial of low degree is its value. -/
theorem blend_of_poly {base : Vals} (nd : base.Nodup) {n : ℕ} (hn : base.length = n + 1) {rows : List Vals} {P : Fq[X]} (hP : P.natDegree ≤ n)
    {a k len : ℕ} (hk : k < len) (h : ∀ j < n + 1, (rows[j]!)[a + k]! = P.eval base[j]!) (z : Fq) :
    (blend rows (lagrange base z) a len)[k]! = P.eval z := by
  obtain ⟨L, h1, h2, h3⟩ := blend_poly nd hn rows (a + k)
  rw [h3 z a k len hk rfl, eq_of_natDegree_lt_card_of_eval_eq L P (f := fun j : Fin (n + 1) => base[j.val]!)
    (fun i j e => Fin.ext (get_inj nd (i.isLt.trans_eq hn.symm) (j.isLt.trans_eq hn.symm) e)) (fun j => (h2 j j.isLt).trans (h j j.isLt)) (by simp; omega)]
section Model
variable {G : Dealing.Setting}
theorem poly_eval (v : Fq) (coef : Fin G.f → Fq) : ∃ P : Fq[X], P.natDegree ≤ G.f ∧ P.eval 0 = v ∧
    ∀ l : Dealing.Party G, Dealing.poly v coef l = P.eval ((l.val + 1 : ℕ) : Fq) := by
  refine ⟨C v + ∑ k : Fin G.f, C (coef k) * X ^ (k.val + 1), ?_, by simp [eval_finsetSum], fun l => ?_⟩
  · refine (natDegree_add_le ..).trans (max_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun k _ => ?_))
    exact (natDegree_C_mul_X_pow_le ..).trans k.isLt
  · simp only [Dealing.poly, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X, smul_eq_mul, mul_comm]
theorem eval_poly {P : Fq[X]} (hP : P.natDegree ≤ G.f) (l : Dealing.Party G) :
    P.eval ((l.val + 1 : ℕ) : Fq) = Dealing.poly (P.coeff 0) (fun k : Fin G.f => P.coeff (k.val + 1)) l := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP), sum_range_succ', pow_zero, mul_one, add_comm, sum_range, Dealing.poly]
  exact congrArg _ (sum_congr rfl fun k _ => mul_comm ..)
theorem eval_packed (hq : G.ν + G.f + 1 < Common.q) {P : Fq[X]} (hP : P.natDegree < G.ν + G.f) (l : Dealing.Party G) :
    P.eval ((l.val + 1 : ℕ) : Fq) =
      Dealing.packedAt (fun u => P.eval (Views.slotq (St := G.views) u), fun k => P.eval (Dealing.extraq k)) l := by
  have i1 : Injective (Views.slotq (St := G.views)) := fun u u' e => by
    have a : u.val < G.ν := u.isLt; have b : u'.val < G.ν := u'.isLt
    have := Dealing.natCast_inj_of_lt (by omega) (by omega) (neg_injective e)
    exact Fin.ext (by omega)
  have i2 : Injective (Dealing.extraq (G := G)) := fun u u' e => by
    have a := u.isLt; have b := u'.isLt
    have := Dealing.natCast_inj_of_lt (by omega) (by omega) (neg_injective e)
    exact Fin.ext (by omega)
  have hd : Disjoint (univ.image (Views.slotq (St := G.views))) (univ.image (Dealing.extraq (G := G))) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨u, -, rfl⟩ := mem_image.1 hx
    obtain ⟨k, -, e⟩ := mem_image.1 hx'
    have a : u.val < G.ν := u.isLt; have b := k.isLt
    have := Dealing.natCast_inj_of_lt (by omega) (by omega) (neg_injective e)
    omega
  have card : (Dealing.givenPts G).card = G.ν + G.f := by
    rw [Dealing.givenPts, card_union_of_disjoint hd, card_image_of_injective _ i1, card_image_of_injective _ i2, card_univ, card_univ,
      Fintype.card_fin, Fintype.card_fin]; rfl
  have e : ∑ p ∈ Dealing.givenPts G, Dealing.lagGiven G p (Views.ptq (St := G.views) l) * P.eval p = P.eval (Views.ptq (St := G.views) l) :=
    Dealing.sum_lag_of_degree _ P (degree_le_natDegree.trans_lt (by rw [card]; exact_mod_cast hP)) _
  conv_lhs at e => arg 1; unfold Dealing.givenPts
  rw [sum_union hd, sum_image i1.injOn, sum_image i2.injOn] at e
  exact e.symm
end Model

variable [Lock] {Y : Setting} {g : Group}
/-- The values that the test of degree f reads are those of the low row. -/
theorem low_get (h : Dealing.Holding Y.G) (m : Masks Y) (a : Fin (Dealing.Witness.chunksOf Y.lots Y.shape.keyLots Y.G.V)) (p : Fin 128) :
    h.low a p = if 128 * a.val + p.val < 17 * Y.lots + 17 * Y.shape.keyLots + 17 + 36 * Y.G.V then (lowOf h m)[128 * a.val + p.val]! else 0 := by
  have := keyLots_le (Y := Y)
  show ((Dealing.Witness.layOf Y.lots Y.shape.keyLots Y.G.V a p).map fun x => h.degF x.1 x.2).getD 0 = _
  obtain ⟨n, hn⟩ : ∃ n, 128 * a.val + p.val = n := ⟨_, rfl⟩
  unfold Dealing.Witness.layOf
  simp only [hn]
  split
  · rename_i c
    have e := lowOf_seed h m ⟨n / 17, by omega⟩ ⟨n % 17, by omega⟩
    rw [Nat.div_add_mod] at e
    rw [if_pos (by omega), e]; rfl
  split
  · rename_i c1 c2
    have e := lowOf_op h m ⟨n / 17 - Y.lots, by omega⟩ (by dsimp only; omega) ⟨n % 17, by omega⟩
    rw [show 17 * Y.lots + 17 * (n / 17 - Y.lots) + n % 17 = n by omega] at e
    rw [dif_pos (by omega), if_pos (by omega), e]; rfl
  split
  · rename_i c1 c2 c3
    have e := lowOf_master h m ⟨n % 17, by omega⟩
    rw [show 17 * Y.lots + 17 * Y.shape.keyLots + n % 17 = n by omega] at e
    rw [if_pos (by omega), e]; rfl
  split
  · rename_i c1 c2 c3 c4
    obtain ⟨k, hk⟩ : ∃ k, n - (17 * Y.lots + 17 * Y.shape.keyLots + 17) = k := ⟨_, rfl⟩
    simp only [hk]
    have e := lowOf_rows h m (show k < 36 * Y.G.V by omega)
    have e' := rowVals_get h.rows ⟨k / 36, by omega⟩ ⟨k % 36 / 9, by omega⟩ ⟨k % 9, by omega⟩
    rw [show 36 * (k / 36) + 9 * (k % 36 / 9) + k % 9 = k by omega] at e'
    rw [show 17 * Y.lots + 17 * Y.shape.keyLots + 17 + k = n by omega] at e
    rw [if_pos (by omega), e, e']
    exact dif_pos (show k % 9 < 9 by omega)
  · rw [if_neg (by omega)]; rfl
theorem scores_eq (ok : Y.Ok) (hg : g.s = Y.s) (h : Dealing.Holding Y.G) (m : Masks Y) (w : Dealing.Weights Y.G) :
    let low := 16 * weightCount (Y.shape.low g - 16) 128
    (weightVals w).length = low + 10 * weightCount (Y.shape.high g - 10) g.s.width ∧
    maskedScores (lowOf h m) 128 16 ((weightVals w).take low) = List.ofFn (h.scores w m).1 ∧
    maskedScores (highOf h m) g.s.width 10 ((weightVals w).drop low) = List.ofFn (h.scores w m).2 := by
  intro low
  obtain ⟨-, -, -, -, -, -, -, -, -, -, gr, -⟩ := ok.size.sizes
  have wd : 0 < Y.s.width := by unfold Spec.Setting.width; omega
  have e1 : (17 * Y.lots + 17 * Y.shape.keyLots + 17 + 36 * Y.G.V + 128 - 1) / 128 = Y.G.chunks := rfl
  have e2 : (Y.s.width * Y.lots + Y.s.width - 1) / Y.s.width = Y.lots := by
    rw [Nat.add_sub_assoc wd, Nat.mul_add_div wd, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have l1 : (List.ofFn fun r => List.ofFn (w.f r).2 ++ List.ofFn (w.f r).1).flatten.length = low := by
    rw [flatten_length (m := 128 + Y.G.chunks) _ fun _ => by rw [List.length_append, List.length_ofFn, List.length_ofFn], mul_comm]
    show _ = 16 * weightCount _ _
    rw [low_eq hg, Nat.add_sub_cancel, weightCount, e1]
  have l2 : (List.ofFn fun r => List.ofFn (w.e r).2 ++ List.ofFn (w.e r).1).flatten.length = 10 * weightCount (Y.shape.high g - 10) g.s.width := by
    rw [flatten_length (m := Y.s.width + Y.lots) _ fun _ => by rw [List.length_append, List.length_ofFn, List.length_ofFn, width_eq], mul_comm,
      high_eq hg, Nat.add_sub_cancel, weightCount, hg, e2]
  refine ⟨by rw [weightVals, List.length_append, l1, l2], ?_, ?_⟩
  · rw [weightVals, List.take_left' l1]
    exact masked_score (lowOf_len h m) e1 w.f m.1 h.low (lowOf_mask h m) (low_get h m)
  · rw [weightVals, List.drop_left' l1, hg]
    have := masked_score (K := Y.G.views.Gp * 256) (highOf_len h m) (by rw [width_eq]; exact e2) w.e m.2 h.packed (highOf_mask h m)
      fun b j => by rw [if_pos (by rw [← width_eq]; exact index_lt b j), ← highOf_packed h m, ← width_eq]
    rw [← width_eq]; exact this
theorem scoresIn_onPolys (ok : Y.Ok) (hg : g.s = Y.s) (i : Party Y) (front : Bytes) : (scoresIn (Y := Y) g (i + 1) front).OnPolys := by
  have hs : g.s.Ok := hg ▸ ok.size
  obtain ⟨-, f2, -, -, -, -, s2, -, dg, -⟩ := ok.size.sizes
  refine ⟨fun r => ?_, fun r => ?_⟩
  · obtain ⟨L, h1, -, h3⟩ := blend_poly (lowBase_facts hs (i + 1)).1 (lowBase_facts hs (i + 1)).2 _ r.val
    rw [hg] at h1
    exact ⟨_, _, fun j => (h3 _ 0 r 16 r.isLt (Nat.zero_add _)).trans (eval_poly (G := Y.G) h1 j)⟩
  · obtain ⟨L, h1, -, h3⟩ := blend_poly (highBase_facts hs (i + 1)).1 (highBase_facts hs (i + 1)).2 _ r.val
    rw [hg] at h1
    exact ⟨_, fun j => (h3 _ 0 r 10 r.isLt (Nat.zero_add _)).trans (eval_packed (G := Y.G)
      (by show Y.s.slots + Y.s.f + 1 < 8380417; omega) (by show _ < Y.s.slots + Y.s.f; omega) j)⟩
theorem through_poly (ok : Y.Ok) (v : Op) (coef : Fin Y.G.f → Op) (l : Party Y) :
    through v (fun c => Dealing.poly (G := Y.G) v coef c) l = Dealing.poly (G := Y.G) v coef l := by
  funext k
  have app : ∀ j : Party Y, Dealing.poly (G := Y.G) v coef j k = Dealing.poly (G := Y.G) (v k) (fun i => coef i k) j := fun j => by
    simp [Dealing.poly, Finset.sum_apply]
  obtain ⟨P, h1, h2, h3⟩ := poly_eval (G := Y.G) (v k) fun i => coef i k
  have len : (Y.C.sort (· ≤ ·)).length = Y.s.f := (length_sort _).trans ok.corrupt
  have nd : ((Y.C.sort (· ≤ ·)).map (·.val + 1)).Nodup := (sort_nodup ..).map fun _ _ e => Fin.ext (Nat.succ_injective e)
  rw [app, h3]
  refine blend_of_poly (n := Y.s.f) (zero_nodup nd fun x hx => ?_) (by rw [List.length_cons, points_length, List.length_map, len]) h1 k.isLt
    (fun j hj => ?_) _
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    have := c.isLt; have := ok.size.2; omega
  · rw [Nat.zero_add]
    cases j with
    | zero => rw [List.getElem!_cons_zero, List.getElem!_cons_zero, ofFn_get, h2]
    | succ j =>
      have hj : j < (Y.C.sort (· ≤ ·)).length := by omega
      rw [List.getElem!_cons_succ, List.getElem!_cons_succ, points_get, getElem!_pos (List.map ..) j (by simpa using hj),
        getElem!_pos (List.map ..) j (by simpa using hj), List.getElem_map, List.getElem_map, ofFn_get]
      exact (app _).trans (h3 _)

end Refine.Freshet.Whole.Rows
