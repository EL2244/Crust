import Refine.Freshet.Witness.Honest.Run
import Refine.Freshet.Witness.Honest.Spares.Meets
/-! # The test on spares passes -/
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

theorem spare_room {g : Group} {sh : Shape} {t : Sorted} (h : t.Ok g sh) : (∀ a ∈ t.spare, 17 * a + 17 ≤ sh.low g) ∧
    (∀ a ∈ t.spare.take (sh.keys * sh.spareKeys), sh.openingsAt g + 17 * a + 17 ≤ sh.low g) ∧
    (t.spare.take (sh.keys * sh.spareKeys)).length = sh.keys * sh.spareKeys ∧
    ∀ y < t.spare.length, t.spare[y]! < sh.keyLots → y < sh.keys * sh.spareKeys := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, by rw [List.length_take, h.2.1, Shape.spares]; omega, fun y hy c => not_le.1 fun n => ?_⟩
  · have := spare_lt h a ha
    unfold Shape.low Shape.locksAt Shape.masterAt Shape.openingsAt; omega
  · have := h.2.2.2.2.1 a ha
    unfold Shape.low Shape.locksAt Shape.masterAt; omega
  · have m : t.spare[y]! ∈ t.spare.drop (sh.keys * sh.spareKeys) := by
      have := Laying.pick_mem (l := t.spare.drop (sh.keys * sh.spareKeys)) (i := y - sh.keys * sh.spareKeys)
        (by rw [List.length_drop]; omega)
      rwa [drop_get!, Nat.add_sub_cancel' n] at this
    have := (h.2.2.2.2.2 _ (List.mem_append_left _ m)).1
    omega
theorem opens_curve (V : R.Values) (i : ℕ) : Curve R.g.s.f R.sh.opened (R.opens i) := by
  have ok := (V.sorted i).1
  obtain ⟨r1, r2, r3, -⟩ := spare_room ok
  have a := Curve.flatMap (L := (R.lots i).spare) (r := fun a l => cut (R.low i l) (17 * a) 17) fun a ha => (V.curve i).cut (r1 a ha)
  have b := Curve.flatMap (L := (R.lots i).spare.take (R.sh.keys * R.sh.spareKeys))
    (r := fun a l => cut (R.low i l) (R.sh.openingsAt R.g + 17 * a) 17) fun a ha => (V.curve i).cut (r2 a ha)
  have c := a.append b
  rw [r3, ok.2.1, ← Nat.mul_add] at c
  have e : R.opens i = fun l => ((R.lots i).spare.flatMap fun a => cut (R.low i l) (17 * a) 17) ++
      ((R.lots i).spare.take (R.sh.keys * R.sh.spareKeys)).flatMap fun a => cut (R.low i l) (R.sh.openingsAt R.g + 17 * a) 17 :=
    funext fun l => by simp only [Run.opens, seedsOf, cut_drop]
  exact e ▸ c
theorem sums_length (i l : ℕ) : (R.sums i l).length = 2 := by simp [Run.sums, spotSums]
/-- The opened values of a dealer are the seeds of its spares and the openings of its spare key lots. -/
theorem opens_zero (V : R.Values) (i : ℕ) {y : ℕ} (hy : y < (R.lots i).spare.length) :
    cut (R.opens i 0) (17 * y) 17 = cut (R.fresh i) (17 * (R.lots i).spare[y]!) 17 ∧ ((R.lots i).spare[y]! < R.sh.keyLots →
      cut (R.opens i 0) (17 * ((R.lots i).spare.length + y)) 17 = (R.lot i (R.lots i).spare[y]!).vals) := by
  have ok := (V.sorted i).1
  obtain ⟨r1, r2, r3, r4⟩ := spare_room ok
  have l1 : ∀ a ∈ (R.lots i).spare, (cut (R.low i 0) (17 * a) 17).length = 17 := fun a ha => by
    have := r1 a ha; rw [cut_length, (V.curve i).1]; omega
  have l2 : ∀ a ∈ (R.lots i).spare.take (R.sh.keys * R.sh.spareKeys), (cut ((R.low i 0).drop (R.sh.openingsAt R.g)) (17 * a) 17).length = 17 :=
    fun a ha => by have := r2 a ha; rw [cut_length, List.length_drop, (V.curve i).1]; omega
  refine ⟨?_, fun c => ?_⟩
  · rw [← V.seeds i _ (spare_lt ok _ (Laying.pick_mem hy)), ← cut_flatMap l1 hy]
    have := cut_within [] (seedsOf (R.low i 0) (R.lots i).spare) (seedsOf ((R.low i 0).drop (R.sh.openingsAt R.g))
      ((R.lots i).spare.take (R.sh.keys * R.sh.spareKeys))) (m := 0) (k := 17 * y) (n := 17) rfl
      (by rw [seedsOf, length_flatMap l1]; omega)
    rwa [Nat.zero_add] at this
  · have hy' := r4 y hy c
    rw [← V.vals i _ c, ← cut_drop, ← take_get! _ _ _ hy', ← cut_flatMap l2 (r3.symm ▸ hy'), Nat.mul_add, ← cut_drop, Run.opens,
      seedsOf, List.drop_left' (length_flatMap l1)]
    rfl

theorem examine_eq (h : R.Fair) (V : R.Values) (C : R.Checks) {j : ℕ} (hj : j < R.S.length) :
    R.judging.examine R.O R.g j = R.examined[j]! := by
  obtain ⟨s0, s1, s2, s3, s4⟩ := h.sizes
  have hi : R.S[j]! ∈ R.S := Laying.pick_mem hj
  rw [Run.examined, map_at _ hj]
  unfold Judging.examine
  extract_lets c sh i spare o places lot good z misfits
  have ei : i = R.S[j]! := rfl
  rw [← ei] at hi ⊢
  have es : spare = (R.lots i).spare := congrArg Sorted.spare ((V.sorted i).2 hi)
  have ok := (V.sorted i).1
  have piece : ∀ b, b + 17 ≤ R.sh.opened → cut R.judging.seeds (o + b) 17 = cut (R.opens i 0) b 17 := fun b hb =>
    cut_piece (L := R.S) (f := (R.opens · 0)) (fun a _ => (opens_curve V a).1 0) hj hb
  have sl : spare.length = R.sh.spares := es ▸ ok.2.1
  have el : ∀ y < spare.length, lot y = R.lot i spare[y]! := fun y hy => by
    simp only [lot]
    rw [piece _ (by unfold Shape.opened; omega), (opens_zero V i (es ▸ hy)).1, ← es]; rfl
  obtain ⟨p1, p2, -⟩ := C.parts i hi
  have hg : good := fun y hy => by
    have hy := List.mem_range.1 hy
    have ha : spare[y]! < R.sh.lots R.g := spare_lt ok _ (es ▸ Laying.pick_mem hy)
    rw [el y hy]
    refine ⟨(p2 _ ha).1.symm, fun c => ⟨(congrArg (cut · _ 64) p1).trans ((V.digests i).2 _ c), ?_⟩⟩
    have := (spare_room ok).2.2.2 y (es ▸ hy) (es ▸ c)
    rw [piece _ (by unfold Shape.opened; omega), es, (opens_zero V i (es ▸ hy)).2 (es ▸ c)]
  have fl : ∀ {β : Type} (φ : ℕ → Lot → List β), (places.flatMap fun y => φ spare[y]! (lot y)) =
      (R.lots i).spare.flatMap fun a => φ a (R.lot i a) := fun φ => by
    rw [List.flatMap_congr fun y hy => congrArg (φ _) (el y (List.mem_range.1 hy)), ← es]
    exact flat_places spare fun a => φ a (R.lot i a)
  have hm : misfits = [] := by
    simp only [misfits]
    rw [List.filter_eq_nil_iff.2 fun k hk => ?_, List.map_nil]
    rw [decide_eq_true_eq, not_not]
    intro r hr
    obtain ⟨Q, q1, q2, q3⟩ := sums_poly h V i hr
    refine meets h.ok (x := R.S) h.rising (by omega) q1 (fun m hm => ?_) ?_ (List.mem_range.1 hk)
    · rw [show R.judging.sums = R.S.map fun l => R.S.flatMap (R.sums · l) from rfl, List.map_map, map_at _ hm, ← q2, Function.comp,
        ← cut_get _ _ 2 _ hr, cut_flatMap (fun a _ => sums_length a _) hj, ei]
    · refine List.map_congr_left fun u hu => Eq.trans ?_ (q3 u (List.mem_range.1 hu))
      rw [fl fun _ t => t.atSlot R.g.s u]; rfl
  rw [hm, fl fun a t => if a < sh.keyLots then [] else t.op, decide_eq_true (⟨hg, by
    show _ ≤ R.S.length - 0; omega⟩ : good ∧ _), decide_eq_false (not_not.2 hg)]
  rfl

theorem spares (h : R.Deals) (G : R.Greets) (V : R.Values) (C : R.Checks) : R.Spares := by
  have F := h.toFair
  refine ⟨fun l hl => ?_, ?_, fun j hj => examine_eq F V C hj⟩
  · have e : ∀ i ∈ R.S, (R.held l).low[i - 1]! = R.low i l ∧ (R.held l).high[i - 1]! = R.high i l ∧
        (sortAll R.O R.g R.sh R.dealt R.S)[i - 1]! = R.lots i := fun i hi =>
      ⟨on_mem F.rising _ _ hi, on_mem F.rising _ _ hi, (V.sorted i).2 hi⟩
    have on : (R.echoed l).session.on R.g = .ok () := if_pos rfl
    have hold : (R.echoed l).held.links.hold R.O R.g (R.echoed l).deal (R.tags R.dealt l) = .ok () := G.hold _ l hl
    simp only [DealEchoed.spares, on, hold, bind, Except.bind, pure, Except.pure]
    refine congrArg (fun v => Except.ok (R.spared l, pack v, _)) (congrArg₂ (· ++ ·) (List.flatMap_congr fun i hi => ?_)
      (List.flatMap_congr fun i hi => ?_)) <;> simp only [Run.echoed, Run.session, e i hi] <;> rfl
  · have c := Curve.flatMap (L := R.S) (r := fun i l => R.opens i l) fun i _ => opens_curve V i
    have s : ∀ l, (R.S.flatMap (R.sums · l)).length = 2 * R.S.length := fun l => length_flatMap fun a _ => sums_length a l
    have v := V.vectors (fun l => R.S.flatMap (R.opens · l) ++ R.S.flatMap (R.sums · l)) (R.sh.opened * R.S.length + 2 * R.S.length)
      (by have := F.sizes; omega) fun l => by rw [List.length_append, c.1, s]
    have r := V.decodes _ _ (coins R.O (R.seed 0 6) (2 * (R.sh.opened * R.S.length))) c (valsG_length ..)
    have v : vectors R.g (R.all R.spareReply) (R.counted.dealt.shape.opened * R.counted.dealers.length + 2 * R.counted.dealers.length) =
      _ := v
    have t : ∀ l, (R.S.flatMap (R.opens · l)).length = R.counted.dealt.shape.opened * R.counted.dealers.length := c.1
    simp only [Counted.spares, v, List.map_map, Function.comp_def, List.take_left' (t _), List.drop_left' (t _)]
    rw [show R.counted.dealt.shape.opened * R.counted.dealers.length = R.sh.opened * R.S.length from rfl, r]
    rfl

end Refine.Freshet.Prepare.Honest
