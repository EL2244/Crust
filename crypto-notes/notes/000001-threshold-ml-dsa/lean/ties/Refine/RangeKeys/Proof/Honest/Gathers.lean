import Refine.RangeKeys.Proof.Honest.Plan
/-! # The shares of any f + 1 lots, and their openings -/
noncomputable section
namespace Refine.RangeKeys.Honest
open Common Rust Spec Bridge Classical
variable {R : Run}

theorem lot_lengths (hg : R.g.Ok) (i : ℕ) {a : ℕ} (ha : a < R.sh.lots R.g) :
    (R.lot i a).σ.length = 17 ∧ (R.lot i a).op.length = 17 ∧ (R.lot i a).cm.length = 64 := by
  obtain ⟨a1, a2, a3, -⟩ := form_lengths (O := R.O) hg R.sh R.sid i a (cut (R.fresh i) (17 * a) 17)
  refine ⟨?_, a2, a3⟩
  rw [Run.lot, a1, cut_length, Run.fresh, vals, List.length_map, List.length_range]
  omega
/-- The digest of a lot is the commitment on its opening. -/
theorem lot_cm (i a : ℕ) : (R.lot i a).cm = if a < R.sh.keyLots then (commitKey R.O R.sid i a (seedBytes (R.lot i a).op)).1
    else (commitNonce R.O R.g.b R.sid i a (seedBytes (R.lot i a).op)).1 := by
  unfold Run.lot form; split <;> rfl
theorem held_points {i : ℕ} (h : R.g.Rising R.S) (hi : i ∈ R.S) (l : ℕ) : (R.held l).points[i - 1]! = R.pts i l :=
  (parties_at _ (rising_mem h hi)).trans (if_pos hi)
theorem held_digests {i : ℕ} (h : R.g.Rising R.S) (hi : i ∈ R.S) (l : ℕ) : (R.held l).digests[i - 1]! = (R.dealing i).cms :=
  (fill_at _ (rising_mem h hi)).trans (if_pos hi)
theorem dealt_get (I : R.Invites) {i a k : ℕ} (hi : i ∈ R.S) (ha : a < R.sh.lots R.g) (hk : k < 1314) :
    (R.pts i 0)[1314 * a + k]! = (R.lot i a).values[k]! := by
  rw [← (I.values i hi a ha).1, cut_get _ _ _ _ hk]
theorem seedBytes_flatMap {ι : Type} (L : List ι) (f : ι → Vals) : seedBytes (L.flatMap f) = L.flatMap fun e => seedBytes (f e) := by
  simp only [seedBytes, List.flatMap_assoc]
theorem modq_list {ι : Type} (L : List ι) (x : ι → Pair) (k : Fin (5 * 256)) :
    modq (L.map x).sum.1 k = (L.map fun e => modq (x e).1 k).sum := by
  induction L with
  | nil => simp [modq]
  | cons a L ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Prod.fst_add, modq_add, Pi.add_apply, ih]

section
variable (h : R.Deals) (I : R.Invites) {L : List (ℕ × ℕ)} (hL : R.Places L)
include h I hL
omit I in
theorem share_get (l : ℕ) : (R.share L l).length = 1280 ∧
    ∀ k < 1280, (R.share L l)[k]! = (L.map fun e => (R.pts e.1 l)[1314 * e.2 + 34 + k]!).sum := by
  unfold Run.share Holdings.gather
  dsimp only
  generalize 1280 = n
  refine ⟨by rw [List.length_map, List.length_range], fun k hk => ?_⟩
  rw [range_map_get _ hk]
  exact congrArg List.sum (List.map_congr_left fun e he => by rw [held_points h.rising (hL.2 e he).1])
theorem share_curve : Curve R.g.f 1280 (R.share L) :=
  .of_lt (fun l => (share_get h hL l).1) fun k hk => by
    simp only [fun l => (share_get h hL l).2 k hk]
    exact Low.listSum L (φ := fun e l => (R.pts e.1 l)[1314 * e.2 + 34 + k]!) fun e he => (I.curve _ (hL.2 e he).1).2 _
theorem share_zero : R.share L 0 = List.ofFn (modq (R.total L).1) := by
  refine list_ext! (by rw [(share_get h hL 0).1, List.length_ofFn]) fun k hk => ?_
  rw [(share_get h hL 0).1] at hk
  rw [(share_get h hL 0).2 k hk, show k = (⟨k, hk⟩ : Fin (5 * 256)).val from rfl, ofFn_get, Run.total, modq_list]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  obtain ⟨a, b, -⟩ := lot_lengths h.ok e.1 (hL.2 e he).2
  rw [Nat.add_assoc, dealt_get I (hL.2 e he).1 (hL.2 e he).2 (by show 34 + k < _; omega), Lot.values, append_get!,
    List.length_append, a, b, if_neg (by show ¬ 34 + k < _; omega), Nat.add_sub_cancel_left, ofFn_get]
omit I in
theorem opening_eq (l : ℕ) : R.opening L l = L.flatMap fun e => cut (R.pts e.1 l) (1314 * e.2 + 17) 17 :=
  List.flatMap_congr fun e he => by rw [held_points h.rising (hL.2 e he).1]
theorem opening_curve : Curve R.g.f (17 * (R.g.f + 1)) (R.opening L) := by
  rw [funext (opening_eq h hL), ← hL.1]
  refine Curve.flatMap (r := fun (e : ℕ × ℕ) l => cut (R.pts e.1 l) (1314 * e.2 + 17) 17) fun e he =>
    (I.curve _ (hL.2 e he).1).cut ?_
  have := (hL.2 e he).2
  rw [Shape.values]; omega
theorem opening_zero : R.opening L 0 = L.flatMap fun e => (R.lot e.1 e.2).op := by
  rw [opening_eq h hL]
  refine List.flatMap_congr fun e he => ?_
  obtain ⟨a, b, -⟩ := lot_lengths h.ok e.1 (hL.2 e he).2
  have := (I.curve _ (hL.2 e he).1).1 0
  have := (hL.2 e he).2
  refine list_ext! (by rw [cut_length, b]; unfold Shape.values at *; omega) fun k hk => ?_
  have hk : k < 17 := by rw [cut_length] at hk; omega
  rw [cut_get _ _ _ _ hk, Nat.add_assoc, dealt_get I (hL.2 e he).1 (hL.2 e he).2 (by omega), Lot.values, append_get!,
    List.length_append, a, b, if_pos (by omega), append_get!, a, if_neg (by omega), Nat.add_sub_cancel_left]
omit I in
theorem ops_facts : (R.ops L).length = 51 * (R.g.f + 1) ∧ SeedsFit (R.ops L) ∧
    ∀ j < R.g.f + 1, cut (R.ops L) (51 * j) 51 = seedBytes (R.lot L[j]!.1 L[j]!.2).op := by
  have len : ∀ e ∈ L, (seedBytes (R.lot e.1 e.2).op).length = 51 := fun e he => by
    rw [seedBytes_length, (lot_lengths h.ok e.1 (hL.2 e he).2).2.1]
  refine ⟨?_, seedsFit_seedBytes _, fun j hj => ?_⟩
  · rw [Run.ops, seedBytes_flatMap, length_flatMap len, hL.1]
  · rw [Run.ops, seedBytes_flatMap, cut_flatMap len (hL.1 ▸ hj)]
omit I in
theorem true_openings (C : R.Checks) : R.counted.falseOpening R.O R.g L (R.ops L) = none := by
  rw [Counted.falseOpening, Option.map_eq_none_iff, List.find?_eq_none]
  rintro ⟨e, j⟩ hm
  obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hm)
  dsimp only at hj he ⊢
  have mem : e ∈ L := he ▸ List.getElem_mem hj
  have ej : L[j]! = e := (getElem!_pos L j hj).trans he
  rw [decide_eq_true_eq, not_not, (C.parts _ (hL.2 e mem).1 _ (hL.2 e mem).2).1, (ops_facts h hL).2.2 j (hL.1 ▸ hj), ej]
  exact lot_cm ..
end

theorem gathers (h : R.Deals) (I : R.Invites) (C : R.Checks) (D : R.Decodes) : R.Gathers := by
  refine ⟨fun L hL => ⟨share_curve h I hL, share_zero h I hL⟩, fun L hL l => List.flatMap_congr fun e he => ?_,
    fun L seed hL => ?_, fun L hL => ops_facts h hL⟩
  · rw [held_digests h.rising (hL.2 e he).1, (I.values _ (hL.2 e he).1 _ (hL.2 e he).2).2]
  · have cv := opening_curve h I hL
    have s := h.toFair.sizes
    unfold Counted.openings
    dsimp only
    rw [Run.all, D.vectors R.S _ _ h.rising (by omega) cv.1]
    dsimp only
    rw [D.robust _ _ _ cv (by simp [own, vals]; omega)]
    dsimp only
    rw [opening_zero h I hL, ← Run.ops, true_openings h hL C]

end Refine.RangeKeys.Honest
