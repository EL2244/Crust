import Refine.MoulinMajorityFull.Proof.PackedSumsCover5
import Refine.MoulinMajorityFull.Proof.PackedSumsPoints
import Refine.MoulinMajorityFull.Proof.PackedSumsPoints3
open MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Finset
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)

theorem sum_range_listZ {K : Type} [AddCommMonoid K] (f : ℕ → K) (n : ℕ) :
    ((List.range n).map f).sum = ∑ g ∈ range n, f g := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem getD_ne_party (dl : List U8) (hnd : dl.Nodup) (seat : U8) {idx k : ℕ} (hidx : idx < dl.length)
    (hs : dl[idx] = seat) (hk : k < dl.length) (hki : k ≠ idx) : dl.getD k 0#u8 ≠ seat := by
  rw [List.getD_eq_getElem _ _ hk, ← hs]
  intro e
  exact hki ((hnd.getElem_inj_iff (i := k) (j := idx) (hi := hk) (hj := hidx)).1 e)

theorem othersBefore_eq (dl : List U8) (hnd : dl.Nodup) (seat : U8) {idx : ℕ} (hidx : idx < dl.length)
    (hs : dl[idx] = seat) : ∀ i ≤ dl.length, othersBefore dl seat i = if i ≤ idx then i else i - 1 := by
  intro i hi
  induction i with
  | zero => simp [othersBefore]
  | succ i ih =>
    rw [othersBefore_succ, ih (by omega)]
    by_cases hk : i = idx
    · subst hk
      have : dl.getD i 0#u8 = seat := by rw [List.getD_eq_getElem _ _ hidx, hs]
      rw [if_neg (not_not.2 this)]
      split_ifs <;> omega
    · rw [if_pos (getD_ne_party dl hnd seat hidx hs (by omega) hk)]
      split_ifs <;> omega

variable [X : MoulinMajority.Rust.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]
variable {lay : packed.sums.Layout} {ds ss : List ℕ} {dg wd ct : ℕ}

theorem layout_points_proof (hw64 : System.Platform.numBits = 64) (L : Laws I m) (h : SumsIs lay ds ss dg wd ct) (hf : Fits ds ss wd ct)
    (hdg : dg ≤ 255) (seat : U8) (own streams sums : Slice F) (ho : ∀ x ∈ own.val, L.good x) (hs : ∀ x ∈ streams.val, L.good x)
    (hu : ∀ x ∈ sums.val, L.good x) (hol : dealingsN wd ct ≤ own.val.length)
    (hsl : dealingsN wd ct * (ds.length - 1) ≤ streams.val.length)
    (hul : ((openD ss dg (dealingsN wd ct) seat.val).map (servedN wd ct)).sum ≤ sums.val.length) (hw : 0 < wd) (hc0 : 0 < ct) :
    lay.points I seat own streams sums ⦃ v =>
      let D := dealingsN wd ct; let j := seat.val
      let held : ℕ → ℕ → ZMod m := fun i g => if ds.getD i 0 = j then (own.val.map L.val).getD g 0 else
        (streams.val.map L.val).getD (D * (if i < ds.idxOf j then i else i - 1) + g) 0
      let before : ℕ → ℕ := fun g => (((openD ss dg D j).filter (· < g)).map (servedN wd ct)).sum
      (∀ x ∈ v.val, L.good x) ∧ v.val.length = ct ∧
      ∀ n < ct, (v.val.map L.val).getD n 0 = if j ∈ ss then
        (∑ i ∈ range ds.length, ((ds.getD i 0 : ZMod m) ^ (n % wd)) * held i (n / wd)) +
          (if n / wd ∈ openD ss dg D j then (sums.val.map L.val).getD (before (n / wd) + n % wd) 0 else 0)
        else 0 ⦄ := by
  have hsm := hf.small
  have hbig := pkUsizeBig
  have hmx := usize64 hw64
  obtain ⟨t, et, ht1, ht2⟩ := spec_imp_exists L.zero
  unfold packed.sums.Layout.points
  simp only [et, bind_tc_ok]
  step with alloc.vec.from_elem_spec _ t lay.count (L.clone t) as ⟨v, hv, hvl⟩
  simp only [secret.Secret.new, bind_tc_ok]
  step with sums_has_spec (alloc.vec.Vec.deref lay.parties) seat as ⟨b, hb⟩
  have hmem : seat ∈ (alloc.vec.Vec.deref lay.parties).val ↔ seat.val ∈ ss := by rw [Check.deref_val, ← h.parties, val_mem]
  subst hb
  by_cases hj : seat.val ∈ ss
  · rw [if_pos (decide_eq_true (hmem.2 hj))]
    have hdl : lay.dealers.val.length = ds.length := by rw [← h.dealers, List.length_map]
    have hnd : lay.dealers.val.Nodup := by have := hf.ds_nodup; rw [← h.dealers] at this; exact this.of_map _
    have hseat : seat ∈ lay.dealers.val := by rw [← val_mem, h.dealers]; exact hf.ss_sub _ hj
    have hDb : dealingsN wd ct ≤ 2 ^ 26 + 128 := by
      unfold dealingsN; simp only [show wd ≠ 0 by omega, if_false, ceilDiv]
      exact (Nat.div_le_self _ _).trans (by omega)
    have hD0 : 0 < dealingsN wd ct := by
      unfold dealingsN; simp only [show wd ≠ 0 by omega, if_false, ceilDiv]
      exact Nat.div_pos (by omega) hw
    have hDd : dealingsN wd ct * ds.length ≤ (2 ^ 26 + 128) * 128 := Nat.mul_le_mul hDb hsm.1
    step with layout_dealings_spec h as ⟨D, hD⟩
    have hDm : D.val * lay.dealers.val.length ≤ Usize.max := by rw [hD, hdl]; omega
    step as ⟨i1, hi1⟩
    step with alloc.vec.from_elem_spec _ t i1 (L.clone t) as ⟨v1, hv1, hv1l⟩
    step with pts_loop0_spec L lay.dealers seat own streams D (by rw [hD]; exact hD0) (by rw [hD]; exact hol) ho hs
      (by rw [hD, hdl]; exact hsl) hseat (by rw [hD, hdl]; omega) v1 (by rw [hv1, hi1, hD]; simp [hdl])
      (fun y hy => by rw [hv1] at hy; rw [List.eq_of_mem_replicate hy]; exact ⟨ht1, ht2⟩) as ⟨held1, HR⟩
    obtain ⟨HR1, HR2, HR3⟩ := HR
    step as ⟨v2, hv2⟩
    subst hv2
    step with layout_output_weights_proof L h as ⟨w3, hw3a, hw3b⟩
    step as ⟨v4, dmb, hv4, hdmb⟩
    subst hv4 hdmb
    simp only [alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
    have hvlen : v4.val.length = ct := by rw [hv]; simp [h.count]
    have hq : v2.val.length / D.val = ds.length := by
      rw [HR1, hD, hdl, Nat.mul_div_cancel_left _ hD0]
    step with points_mix_spec L (alloc.vec.Vec.deref v2) D (alloc.vec.Vec.deref w3) v4.slice
      (Array.make 2#usize [lay.width, 1#usize]) (by rw [Check.deref_val]; exact HR2)
      (by rw [Check.deref_val]; intro x hx; obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx; exact (hw3b r hr).1)
      (fun y hy => by rw [show v4.slice.val = v4.val from rfl, hv] at hy; rw [List.eq_of_mem_replicate hy]; exact ht1)
      (by rw [Check.deref_val, hq]; omega) (by rw [Check.deref_val, hq, hmx]; omega)
      (by
        intro g hg r hr
        rw [Check.deref_val, hw3a] at hr
        have e0 : ((Array.make 2#usize [lay.width, 1#usize] (by simp)).val[0]!).val = lay.width.val := rfl
        have e1 : ((Array.make 2#usize [lay.width, 1#usize] (by simp)).val[1]!).val = 1 := rfl
        rw [e0, e1, hmx, h.width]
        have : wd * g ≤ 128 * (2 ^ 26 + 128) := Nat.mul_le_mul hsm.2.1 (by rw [hD] at hg; omega)
        omega) as ⟨s4, h4l, h4g, h4v⟩
    step with layout_open_dealings_spec h hf hdg seat as ⟨o, hO⟩
    have hs4l : s4.val.length = ct := by rw [h4l]; exact hvlen
    have hOp : (openD ss dg (dealingsN wd ct) seat.val).Pairwise (· < ·) := by
      unfold openD; split_ifs; exact List.pairwise_lt_range.filter _
    step with pts_open_spec L h hw ⟨hsm.2.1, hsm.2.2.1⟩ sums hu o _ hO hOp (fun g hg => openD_lt hg) hul
      (fun n => (s4.val.map L.val).getD n 0) ({ slice := s4 } : alloc.vec.Vec F) h4g
      (by
        apply List.ext_getElem
        · show (s4.val.map L.val).length = _; simp [hs4l]
        · intro n h1 h2
          show (s4.val.map L.val)[n]'(by simp only [List.length_map] at h1 ⊢; exact h1) = _
          simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_getElem (by simpa [hs4l] using h2)]; simp) as ⟨res, hr1, hr2⟩
    have e0 : ∀ hh, ((Array.make 2#usize [lay.width, 1#usize] hh).val[0]!).val = wd := fun _ => h.width
    have e1 : ∀ hh, ((Array.make 2#usize [lay.width, 1#usize] hh).val[1]!).val = 1 := fun _ => rfl
    simp only [e0, e1, Check.deref_val] at h4v
    refine ⟨hr1, by have := congrArg List.length hr2; simpa using this, fun n hn => ?_⟩
    rw [hr2, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn]
    simp only [Option.map_some, Option.getD_some]
    rw [if_pos hj]
    have hDw : ct ≤ dealingsN wd ct * wd := by
      unfold dealingsN; simp only [show wd ≠ 0 by omega, if_false, ceilDiv]
      have := Nat.lt_mul_div_succ (ct + wd - 1) hw
      rw [Nat.mul_succ] at this; rw [Nat.mul_comm]; omega
    have hg : n / wd < D.val := by rw [hD, Nat.div_lt_iff_lt_mul hw]; omega
    have hr : n % wd < wd := Nat.mod_lt _ hw
    have hpos : wd * (n / wd) + 1 * (n % wd) = n := by rw [Nat.one_mul]; exact Nat.div_add_mod n wd
    have hv2l : v2.val.length / D.val = ds.length := hq
    have hwl : (w3.val.map fun w => w.val.map L.val).length = wd := by simp [hw3a]
    have key := mixL_getD_at (v2.val.map L.val) D.val (w3.val.map fun w => w.val.map L.val) (v4.slice.val.map L.val)
      wd 1 (by rw [hwl]; exact mixApart_points D.val wd) hg (by rw [hwl]; exact hr)
      (by rw [List.length_map, hpos]; show n < v4.val.length; omega)
    rw [hpos] at key
    have hbase : (s4.val.map L.val).getD n 0 =
        ∑ i ∈ range ds.length, ((ds.getD i 0 : ZMod m) ^ (n % wd)) *
          heldB L lay.dealers.val seat own.val streams.val D.val i (n / wd) := by
      rw [h4v, key]
      have hws : (w3.val.map fun w => w.val.map L.val).getD (n % wd) [] =
          (List.range ds.length).map (fun i => ((ds.getD i 0 : ℕ) : ZMod m) ^ (n % wd)) := by
        have hr3 : n % wd < w3.val.length := by rw [hw3a]; exact hr
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hr3]
        simp only [Option.map_some, Option.getD_some]
        rw [(hw3b _ hr3).2]
        have hR : (List.range ds.length).map (fun i => ((ds.getD i 0 : ℕ) : ZMod m) ^ (n % wd)) =
            ds.map (fun x => ((x : ℕ) : ZMod m) ^ (n % wd)) := map_range_getD ds (fun x => ((x : ℕ) : ZMod m) ^ (n % wd))
        rw [hR]
        generalize ds = l
        induction l with
        | nil => rfl
        | cons a l ih => simp only [List.map_cons] at ih ⊢; rw [← ih]; rfl
      have hcol : colL (v2.val.map L.val) D.val (n / wd) =
          (List.range ds.length).map (fun i => heldB L lay.dealers.val seat own.val streams.val D.val i (n / wd)) := by
        apply List.ext_getElem
        · rw [colL_length]; simp [hv2l]
        · intro a h1 h2
          have ha : a < ds.length := by simpa using h2
          rw [← List.getD_eq_getElem _ 0, colL_getD _ _ _ _ (by simpa [hv2l] using ha), HR3 a (by rw [hdl]; exact ha) _ hg]
          simp
      rw [hws, hcol, weighL_range, sum_range_listZ]
    rw [hbase]
    set O := openD ss dg (dealingsN wd ct) seat.val with hOdef
    have hidx : lay.dealers.val.idxOf seat < lay.dealers.val.length := List.idxOf_lt_length_iff.2 hseat
    have hidxs : lay.dealers.val[lay.dealers.val.idxOf seat] = seat := List.getElem_idxOf hidx
    have hdsi : ds.idxOf seat.val = lay.dealers.val.idxOf seat := by rw [← h.dealers, idxOf_map_val]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      congr 1
      have hgv : ds.getD i 0 = (lay.dealers.val.getD i 0#u8).val := by rw [← h.dealers, getD_val]
      have hiff : (ds.getD i 0 = seat.val) ↔ (lay.dealers.val.getD i 0#u8 = seat) := by
        rw [hgv]; exact ⟨fun e => map_val_injective e, fun e => by rw [e]⟩
      unfold heldB
      by_cases hc : lay.dealers.val.getD i 0#u8 = seat
      · rw [if_pos hc, if_pos (hiff.2 hc)]
      · rw [if_neg hc, if_neg (fun x => hc (hiff.1 x)), othersBefore_eq _ hnd seat hidx hidxs i (by omega), hdsi, hD]
        have hne : i ≠ lay.dealers.val.idxOf seat := by
          intro e; apply hc; rw [e, List.getD_eq_getElem _ _ hidx, hidxs]
        have : (i ≤ lay.dealers.val.idxOf seat) ↔ (i < lay.dealers.val.idxOf seat) := by omega
        simp only [this]
    · by_cases hin : n / wd ∈ O
      · rw [if_pos hin, if_pos hin]
        congr 2
        obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hin
        have hkidx : O.idxOf (n / wd) = k := by
          rw [← hkv]; have := List.get_idxOf (hOp.imp (fun e => Nat.ne_of_lt e)) ⟨k, hk⟩; simpa [List.get_eq_getElem] using this
        unfold preS
        rw [hkidx]
        conv_rhs => rw [← hkv]
        rw [filter_lt_take O hOp k hk, List.map_take]
      · rw [if_neg hin, if_neg hin]
  · rw [if_neg (by simpa using fun x => hj (hmem.1 x))]
    simp only [spec_ok]
    refine ⟨fun x hx => by rw [hv] at hx; rw [List.eq_of_mem_replicate hx]; exact ht1, by rw [hv]; simp [h.count], fun n hn => ?_⟩
    rw [if_neg hj, hv, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_replicate]
    split_ifs <;> simp [ht2]
end Refine.MoulinMajorityFull.Packed
