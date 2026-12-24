import Refine.Freshet.Witness.Honest.Run
import Refine.Freshet.Witness.Honest.Values
/-! # Sums over spares lie on one polynomial -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Common Rust Spec Classical Polynomial
open Refine.RangeKeys.Spec (Vals cut zeros pack seedBytes shuffled bodyOf blend lagrange points inner packedLen numbers)
open Refine.RangeKeys.Honest (Curve Low cut_flatMap length_flatMap map_at)
open Refine.RangeKeys (list_ext! range_map_get cut_get append_get! take_get! drop_get! cut_length lagrange_length pack_length)
open Refine.RangeKeys.Bridge (blend_get blend_length points_get)
open Refine.Nilas (label byteList bodyBytes)
open Sharing
variable {R : Run}

/-- A score of values on polynomials lies on a polynomial. -/
theorem score_poly {ι : Type} (pt : ι → Fq) (v : ι → Vals) {len d : ℕ} (hl : ∀ x, (v x).length = len)
    (h : ∀ k < len, ∃ P : Fq[X], P.natDegree ≤ d ∧ ∀ x, (v x)[k]! = P.eval (pt x)) (width : ℕ) (w : Vals) :
    ∃ Q : Fq[X], Q.natDegree ≤ d ∧ ∀ x, score (v x) width w = Q.eval (pt x) := by
  choose! P h1 h2 using h
  refine ⟨∑ a ∈ Finset.range ((len + width - 1) / width), ∑ k ∈ Finset.range (min width (len - width * a)),
    C (w[width + a]! * w[k]!) * P (width * a + k), natDegree_sum_le_of_forall_le _ _ fun a _ =>
      natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_le _ _).trans (h1 _ ?_), fun x => ?_⟩
  · have := Finset.mem_range.1 hk; omega
  rw [score, hl, eval_finsetSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Refine.RangeKeys.Spec.inner, cut_length, hl, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  rw [cut_get _ _ _ _ (by omega), h2 _ (by omega), eval_mul, eval_C]
  ring

/-- Values on a polynomial of degree e with the values z at the slots meet the test. -/
theorem meets {g : Group} (hs : g.s.Ok) {x : List ℕ} (hx : g.s.Rising x) (hn : g.s.f ≤ x.length) {Q : Fq[X]}
    (hQ : Q.natDegree ≤ g.s.degree) {y z : Vals} (hy : ∀ j < x.length, y[j]! = Q.eval ((x[j]! : ℕ) : Fq))
    (hz : z = (List.range g.s.slots).map fun u => Q.eval (slot u)) {k : ℕ} (hk : k < x.length) : Meets g x y z k := by
  obtain ⟨f1, -, -, -, -, s1, -, -, dg, -⟩ := hs.sizes
  have small : ∀ i ∈ x, 1 ≤ i ∧ i ≤ 128 := fun i hi => ⟨(hx.2 i hi).1, (hx.2 i hi).2.trans hs.2⟩
  obtain ⟨n1, -, n3⟩ := List.nodup_append.1 (slots_nodup hs (rising_nodup hx) small)
  have at_ : ∀ u < g.s.slots, (slotPoints g.s)[u]! = slot u := fun u hu => range_map_get _ hu
  obtain ⟨L, l1, l2, l3⟩ := Refine.RangeKeys.interpolant (slotPoints g.s) z n1 (g.s.slots - 1) (by rw [slotPoints_length]; omega)
  have dvd : ∏ u ∈ Finset.range g.s.slots, (X - C (slot u)) ∣ Q - L := by
    refine Finset.prod_dvd_of_coprime (fun u hu v hv ne => isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.2 fun e => ne ?_)))
      fun u hu => dvd_iff_isRoot.2 ?_
    · have hu := Finset.mem_range.1 (Finset.mem_coe.1 hu); have hv := Finset.mem_range.1 (Finset.mem_coe.1 hv)
      exact Refine.RangeKeys.get_inj n1 (by rwa [slotPoints_length]) (by rwa [slotPoints_length]) (by rw [at_ u hu, at_ v hv, e])
    · have hu := Finset.mem_range.1 hu
      have := l2 u (by omega)
      rw [at_ u hu, hz, range_map_get _ hu] at this
      rw [IsRoot, eval_sub, this, sub_self]
  obtain ⟨p, hp⟩ := dvd
  have mon : (∏ u ∈ Finset.range g.s.slots, (X - C (slot u))).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have deg : p.natDegree ≤ g.s.f - 1 := by
    by_cases c : p = 0
    · rw [c, natDegree_zero]; omega
    have := (natDegree_sub_le Q L).trans (max_le hQ (l1.trans (by omega)))
    rw [hp, mon.natDegree_mul' c, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _] at this
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at this
    omega
  have rest : ∀ j < x.length, (y[j]! - inner z (lagrange (slotPoints g.s) (points x)[j]!)) *
      (∏ u ∈ Finset.range g.s.slots, ((points x)[j]! - slot u))⁻¹ = p.eval ((x[j]! : ℕ) : Fq) := fun j hj => by
    have e := congrArg (eval ((x[j]! : ℕ) : Fq)) hp
    rw [eval_sub, eval_mul, eval_prod] at e
    simp only [eval_sub, eval_X, eval_C] at e
    rw [inner_comm (by rw [lagrange_length, slotPoints_length, hz, List.length_map, List.length_range]), l3, points_get, hy j hj, e,
      mul_comm _ (p.eval _), mul_assoc, mul_inv_cancel₀, mul_one]
    refine Finset.prod_ne_zero_iff.2 fun u hu => sub_ne_zero.2 fun c => n3 (slot u) ?_ _ ?_ c.symm
    · exact List.mem_map_of_mem (List.mem_range.2 (Finset.mem_range.1 hu))
    · exact List.mem_map_of_mem (Laying.pick_mem hj)
  refine ⟨p, decodes x _ _ p (rising_nodup hx) small (by simp) deg ?_, by rw [range_map_get _ hk, rest k hk, points_get]⟩
  rw [List.filter_eq_nil_iff.2 fun j hj => by
    have hj := List.mem_range.1 hj
    rw [range_map_get _ hj, rest j hj]; simp]
  simp only [List.length_nil]; omega

theorem flat_places {β : Type} (l : List ℕ) (f : ℕ → List β) : ((List.range l.length).flatMap fun y => f l[y]!) = l.flatMap f := by
  conv_rhs => rw [show l = (List.range l.length).map (l[·]!) from list_ext! (by simp) fun i hi => (range_map_get (l[·]!) hi).symm,
    List.flatMap_map]
theorem cut_cut {α : Type} (x : List α) {a m b n : ℕ} (h : b + n ≤ m) : cut (cut x a m) b n = cut x (a + b) n := by
  rw [cut, cut, cut, List.drop_take, List.take_take, List.drop_drop, min_eq_left (by omega)]
theorem cut_drop {α : Type} (x : List α) (a b n : ℕ) : cut (x.drop a) b n = cut x (a + b) n := by rw [cut, cut, List.drop_drop]
/-- A part of piece j of pieces of one length. -/
theorem cut_piece {α β : Type} [Inhabited α] {L : List α} {f : α → List β} {m : ℕ} (h : ∀ a ∈ L, (f a).length = m) {j b n : ℕ}
    (hj : j < L.length) (hb : b + n ≤ m) : cut (L.flatMap f) (m * j + b) n = cut (f L[j]!) b n := by
  rw [← cut_flatMap h hj, cut_cut _ hb]
theorem spare_lt {t : Sorted} {g : Group} {sh : Shape} (h : t.Ok g sh) : ∀ a ∈ t.spare, a < sh.lots g := fun a ha => by
  rw [← List.take_append_drop (sh.keys * sh.spareKeys) t.spare, List.mem_append] at ha
  rcases ha with c | c
  · have := h.2.2.2.2.1 a c; unfold Shape.lots; omega
  · exact (h.2.2.2.2.2 a (List.mem_append_left _ c)).2
theorem lot_room {g : Group} {sh : Shape} {a : ℕ} (h : a < sh.lots g) : g.s.width * a + g.s.width ≤ sh.high g := by
  have := Nat.mul_le_mul_left g.s.width (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at this
  unfold Shape.high; omega
theorem gather_length (V : R.Values) (i l : ℕ) :
    (gather R.g (R.high i l) (R.lots i).spare).length = R.g.s.width * (R.lots i).spare.length :=
  length_flatMap fun a ha => by have := lot_room (spare_lt (V.sorted i).1 a ha); rw [cut_length, V.highLen]; omega

/-- The sums of the parties and those at the slots lie on one polynomial of degree e. -/
theorem sums_poly (h : R.Fair) (V : R.Values) (i : ℕ) {r : ℕ} (hr : r < 2) : ∃ Q : Fq[X], Q.natDegree ≤ R.g.s.degree ∧
    (∀ l : ℕ, (R.sums i l)[r]! = Q.eval (l : Fq)) ∧ ∀ u < R.g.s.slots,
      (spotSums R.O R.g R.sh R.dealt i ((R.lots i).spare.flatMap fun a => (R.lot i a).atSlot R.g.s u))[r]! = Q.eval (slot u) := by
  have w0 : 0 < R.g.s.width := by have := h.ok.sizes; unfold Setting.width; omega
  let v : ℕ ⊕ Fin R.g.s.slots → Vals := Sum.elim (fun l => gather R.g (R.high i l) (R.lots i).spare)
    fun u => (R.lots i).spare.flatMap fun a => (R.lot i a).atSlot R.g.s u
  have hl : ∀ x, (v x).length = R.g.s.width * (R.lots i).spare.length := by
    rintro (l | u)
    · exact gather_length V i l
    · exact length_flatMap fun _ _ => atSlot_length ..
  obtain ⟨Q, q1, q2⟩ := score_poly (d := R.g.s.degree) (Sum.elim (fun l : ℕ => (l : Fq)) fun u : Fin R.g.s.slots => slot u) v hl
    (fun k hk => by
      have hy : k / R.g.s.width < (R.lots i).spare.length := (Nat.div_lt_iff_lt_mul w0).2 (by rwa [Nat.mul_comm])
      have ha := spare_lt (V.sorted i).1 _ (Laying.pick_mem hy)
      obtain ⟨P, p1, p2, p3⟩ := V.high i _ ha (k % R.g.s.width) (Nat.mod_lt _ w0)
      have get : ∀ f : ℕ → Vals, (∀ a ∈ (R.lots i).spare, (f a).length = R.g.s.width) →
          ((R.lots i).spare.flatMap f)[k]! = (f (R.lots i).spare[k / R.g.s.width]!)[k % R.g.s.width]! := fun f hf => by
        rw [← cut_flatMap hf hy, cut_get _ _ _ _ (Nat.mod_lt _ w0), Nat.div_add_mod]
      refine ⟨P, p1, ?_⟩
      rintro (l | u)
      · refine (get _ fun a ha => ?_).trans ((cut_get _ _ _ _ (Nat.mod_lt _ w0)).trans (p2 l))
        have := lot_room (spare_lt (V.sorted i).1 a ha); rw [cut_length, V.highLen]; omega
      · exact (get _ fun _ _ => atSlot_length ..).trans (p3 u u.isLt).symm) R.g.s.width
    ((valsG R.O "freshet/spot" (R.dealt ++ le 1 i) 0 (2 * weightCount (R.g.s.width * R.sh.spares) R.g.s.width)).drop
      (weightCount (R.g.s.width * (R.lots i).spare.length) R.g.s.width * r))
  refine ⟨Q, q1, fun l => ?_, fun u hu => ?_⟩
  · rw [Run.sums, spotSums, range_map_get _ hr, gather_length V]; exact q2 (.inl l)
  · rw [spotSums, range_map_get _ hr, length_flatMap fun _ _ => atSlot_length ..]; exact q2 (.inr ⟨u, hu⟩)

end Refine.Freshet.Prepare.Honest
