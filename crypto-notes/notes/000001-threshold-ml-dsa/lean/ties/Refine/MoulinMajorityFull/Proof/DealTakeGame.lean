import Refine.MoulinMajorityFull.Proof.CheckFit
import Refine.MoulinMajorityFull.Proof.DealTakeBase
import Refine.MoulinMajorityFull.Proof.DealTakePairs
import Refine.MoulinMajorityFull.Proof.Landed
open Common Moulin MoulinMajority MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem pts_dealers_take (t : MoulinMajority.Task G) : t.dealers = (allParties t).take (dealersEnd t) := by
  have := placesOf_parties t .Dealers; simpa [placesOf, sideParties, allParties] using this.symm

omit X in
theorem pts_deal_sources (t : MoulinMajority.Task G) (b : Bool) (j : Party G) :
    (Field.deal b).sources t j = t.dealers.filter fun d => decide (t.Unseeded b d j) := by
  unfold Field.sources Field.senders Field.targets
  apply List.filter_congr; intro d _
  simp only [List.mem_filter, decide_eq_decide, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩

omit X in
theorem pts_idxOf_filter {α : Type} [DecidableEq α] (p : α → Bool) :
    ∀ (l : List α), l.Nodup → ∀ k (hk : k < l.length), p l[k] → (l.filter p).idxOf l[k] = ((l.take k).filter p).length
  | [], _, k, hk, _ => absurd hk (by simp)
  | a :: l, hl, 0, _, hp => by simp only [List.getElem_cons_zero] at hp; simp [List.filter_cons, hp]
  | a :: l, hl, k + 1, hk, hp => by
    have hne : l[k]'(by simpa using hk) ≠ a := by
      intro e; exact (List.nodup_cons.1 hl).1 (e ▸ List.getElem_mem _)
    have ih := pts_idxOf_filter p l (List.nodup_cons.1 hl).2 k (by simpa using hk) hp
    simp only [List.getElem_cons_succ, List.take_succ_cons, List.filter_cons]
    split <;> simp [List.idxOf_cons_ne _ (Ne.symm hne), ih]

omit X in
theorem pts_take_filter_length {α : Type} (A : List α) (z : α) (p : α → Bool) (k : ℕ) (hk : k ≤ A.length) :
    ((A.take k).filter p).length = ((List.range k).filter fun k' => p (A.getD k' z)).length := by
  have e : A.take k = (List.range k).map fun k' => A.getD k' z := by
    apply List.ext_getElem (by simp; omega); intro n h1 h2
    simp at h1 h2; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n < A.length by omega)]
  rw [e, List.filter_map, List.length_map]; rfl

omit X in
theorem pts_dealsOf_iff (ok : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) (b : Bool) {me k : ℕ} (hme : me < (allParties t).length)
    (hk : k < (allParties t).length) :
    dealsOf t b me k = true ↔ t.Unseeded b (allParties t)[k] (allParties t)[me] := by
  rw [← deals_unseeded ok ht b hk hme]; simp [dealsOf]

omit X in
theorem pts_idx_sources (ok : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) (b : Bool) {me : ℕ} (hme : me < (allParties t).length)
    {k : ℕ} (hk : k < dealersEnd t) (hdk : dealsOf t b me k = true) :
    ((Field.deal b).sources t (allParties t)[me]).idxOf ((allParties t)[k]'(by have := dealersEnd_le t; simp [allParties] at *; omega)) =
      sentBefore me (dealsOf t b me) k := by
  have hA := allParties_nodup ht
  have hDl := dealersEnd_le t
  have hkA : k < (allParties t).length := by simp [allParties] at *; omega
  rw [pts_deal_sources, pts_dealers_take]
  have hkD : k < ((allParties t).take (dealersEnd t)).length := by simp; omega
  have e : ((allParties t).take (dealersEnd t))[k] = (allParties t)[k] := List.getElem_take
  have hpk : decide (t.Unseeded b (allParties t)[k] (allParties t)[me]) = true := by
    simpa using (pts_dealsOf_iff ok ht b hme hkA).1 hdk
  rw [← e, pts_idxOf_filter _ _ (hA.sublist (List.take_sublist _ _)) k hkD (e ▸ hpk), List.take_take,
    min_eq_left hk.le, pts_take_filter_length _ (allParties t)[me] _ k hkA.le, sentBefore]
  congr 1
  apply List.filter_congr
  intro k' hk'
  simp only [List.mem_range] at hk'
  have hk'A : k' < (allParties t).length := by omega
  rw [List.getD_eq_getElem _ _ hk'A]
  by_cases h : dealsOf t b me k' = true
  · have hu := (pts_dealsOf_iff ok ht b hme hk'A).1 h
    have hne : k' ≠ me := by simp [dealsOf] at h; exact h.2.2.1
    simp [hu, hne, h]
  · have hu : ¬ t.Unseeded b (allParties t)[k'] (allParties t)[me] := fun u => h ((pts_dealsOf_iff ok ht b hme hk'A).2 u)
    simp [hu, h]
omit X in
theorem pts_taken_getD {m} (b n N : ℕ) (y : Bytes) (g : ℕ) (hn : g < n) (hN : g < N) :
    ((Bits.taken b N y).map (Nat.cast : ℕ → ZMod m)).getD g 0 = ((Bits.taken b n y)[g]'(by simp [Bits.taken]; omega) : ZMod m) := by
  simp [Bits.taken, List.getD_eq_getElem?_getD, hN]

omit X in
theorem pts_read_vector_p (t : MoulinMajority.Task G) (b : Bool) (d : Bytes) (hd : dealSize t b ≤ d.length) {g : ℕ}
    (hg : g < ceilDiv (t.plan.count t b).1 t.width) :
    (readVals 44 ((d.drop (dealStart t b Moulin.P)).take (dealLength t b Moulin.P)) : List (ZMod Moulin.P)).getD g 0 =
      (MoulinMajority.unpack (dealForm t b) d g).1 := by
  have e0 : dealStart t b Moulin.P = Form.size ([] : Form) := by simp [dealStart, Form.size]
  have e1 : dealLength t b Moulin.P = Form.size [(false, (ceilDiv (t.plan.count t b).1 t.width))] := by
    simp [dealLength, dealCount, show Moulin.P ≠ q by norm_num [q, Moulin.P]]
  have hv := Check.unpack_vector (false, (ceilDiv (t.plan.count t b).1 t.width)) [(true, (ceilDiv (t.plan.count t b).2 t.width))] [] d
  have hform : dealForm t b = [] ++ (false, (ceilDiv (t.plan.count t b).1 t.width)) :: [(true, (ceilDiv (t.plan.count t b).2 t.width))] := rfl
  rw [← hform] at hv
  set y := (d.drop (dealStart t b Moulin.P)).take (dealLength t b Moulin.P) with hy
  have hfs : Form.size [(false, (ceilDiv (t.plan.count t b).1 t.width))] ≤ dealSize t b := by
    unfold dealSize dealForm Form.size
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have hyl : y.length = Form.size [(false, (ceilDiv (t.plan.count t b).1 t.width))] := by
    rw [hy, e0, e1, List.length_take, List.length_drop]
    have : Form.size ([] : Form) = 0 := rfl
    rw [this, Nat.sub_zero]; exact min_eq_left (hfs.trans hd)
  rw [e0, e1] at hy
  have hu := congrFun hv g
  rw [← hy] at hu
  have ht := Bits.taken_unpack false hyl (i := g) (by simp [Bits.taken]; exact hg)
  rw [ht] at hu
  simp only [cut, skip, span, Form.span, Bool.false_eq_true, if_false] at hu
  have hr : g < 8 * y.length / 44 := by
    rw [hyl]; have := pts_read_enough (ceilDiv (t.plan.count t b).1 t.width) 44 (by norm_num); simp [Form.size, width] at this ⊢; omega
  rw [readVals, pts_taken_getD 44 (ceilDiv (t.plan.count t b).1 t.width) _ y g hg hr]
  have := congrArg Prod.fst hu; simpa [hg, width] using this
omit X in
theorem pts_read_vector_q (t : MoulinMajority.Task G) (b : Bool) (d : Bytes) (hd : dealSize t b ≤ d.length) {g : ℕ}
    (hg : g < ceilDiv (t.plan.count t b).2 t.width) :
    (readVals 23 ((d.drop (dealStart t b q)).take (dealLength t b q)) : List (ZMod q)).getD g 0 =
      (MoulinMajority.unpack (dealForm t b) d g).2 := by
  have hqP : q ≠ Moulin.P := by norm_num [q, Moulin.P]
  have e0 : dealStart t b q = Form.size [(false, ceilDiv (t.plan.count t b).1 t.width)] := by simp [dealStart, hqP]
  have e1 : dealLength t b q = Form.size [(true, ceilDiv (t.plan.count t b).2 t.width)] := by
    simp [dealLength, dealCount, hqP]
  have hv := Check.unpack_vector (true, ceilDiv (t.plan.count t b).2 t.width) [] [(false, ceilDiv (t.plan.count t b).1 t.width)] d
  have hform : dealForm t b = [(false, ceilDiv (t.plan.count t b).1 t.width)] ++ (true, ceilDiv (t.plan.count t b).2 t.width) :: [] := rfl
  rw [← hform] at hv
  set y := (d.drop (dealStart t b q)).take (dealLength t b q) with hy
  have hfs : Form.size [(false, ceilDiv (t.plan.count t b).1 t.width)] + Form.size [(true, ceilDiv (t.plan.count t b).2 t.width)] ≤
      dealSize t b := by
    unfold dealSize dealForm Form.size
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have hyl : y.length = Form.size [(true, ceilDiv (t.plan.count t b).2 t.width)] := by
    rw [hy, e0, e1, List.length_take, List.length_drop]; omega
  rw [e0, e1] at hy
  have hu := congrFun hv g
  rw [← hy] at hu
  have ht := Bits.taken_unpack true hyl (i := g) (by simp [Bits.taken]; exact hg)
  rw [ht] at hu
  simp only [cut, skip, span, Form.span, if_true] at hu
  have hr : g < 8 * y.length / 23 := by
    rw [hyl]; have := pts_read_enough (ceilDiv (t.plan.count t b).2 t.width) 23 (by norm_num); simp [Form.size, width] at this ⊢; omega
  rw [readVals, pts_taken_getD 23 (ceilDiv (t.plan.count t b).2 t.width) _ y g hg hr]
  have := congrArg Prod.snd hu; simpa [hg, width, span] using this
omit X in
theorem pts_fieldForms_deal (t : MoulinMajority.Task G) (j : Party G) (fs : List (MoulinMajority.Field G)) (i : ℕ) (b : Bool)
    (hfi : fs[i]? = some (.deal b)) :
    fieldForms (privateForms t j) fs i = List.replicate ((Field.deal b).sources t j).length (dealForm t b, 0) := by
  simp [fieldForms, hfi, privateForms, Field.piece, List.map_const']

omit X in
theorem pts_received_bytes (t : MoulinMajority.Task G) (b : Bool) (m me : ℕ) (deals : ℕ → Bool) (got : Bytes) (k : ℕ)
    (hsl : dealStart t b m + dealLength t b m ≤ dealSize t b) :
    receivedBytes me deals (dealSize t b) (dealStart t b m) (dealLength t b m) got k =
      ((((got.drop (sentBefore me deals k * dealSize t b)).take (dealSize t b)).drop (dealStart t b m)).take
        (dealLength t b m)) := by
  unfold receivedBytes
  rw [Nat.mul_comm, List.drop_take, List.take_take, min_eq_left (by omega)]
omit X in
theorem pts_bytes_length (t : MoulinMajority.Task G) (j : Party G) (fs : List (MoulinMajority.Field G)) (i : ℕ) (hi : i < fs.length) (b : Bool)
    (hfi : fs[i]? = some (.deal b)) (private' : Bytes) (hp : PrivateFits t j fs private') :
    (bytesOf (privateForms t j) fs i private').length = ((Field.deal b).sources t j).length * dealSize t b := by
  have hs := formsOf_split (privateForms t j) fs i hi
  have e : formsSize (fieldForms (privateForms t j) fs i) = ((Field.deal b).sources t j).length * dealSize t b := by
    rw [pts_fieldForms_deal t j fs i b hfi]; simp [formsSize, dealSize]
  unfold PrivateFits at hp
  rw [hs] at hp
  simp only [formsSize_append] at hp
  unfold bytesOf
  rw [List.length_take, List.length_drop, ← e]; omega

end Refine.MoulinMajorityFull
