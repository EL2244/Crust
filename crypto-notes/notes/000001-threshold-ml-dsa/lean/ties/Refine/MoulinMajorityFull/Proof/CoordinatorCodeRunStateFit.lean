import Refine.MoulinMajorityFull.Proof.CoordinatorOutBase
import Refine.MoulinMajorityFull.Proof.CoordinatorRef
import Refine.MoulinMajorityFull.Proof.LandedMath
import Refine.MoulinMajorityFull.Proof.OpenLand
import Refine.MoulinMajorityFull.Proof.PackedShapeCommit
import Refine.MoulinMajorityFull.Proof.WireRounds
open MoulinMajority
open _root_.Rust MoulinMajority moulin_majority_full moulin_majority_full.coordinator.Relay.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : _root_.MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {F : Type} {m : ℕ} [Fact m.Prime] {d : coordinator.Relay}
open Finset

structure Sided (OpI : open.Opens F) (L : Laws OpI.fieldScalarInst m) (h : Half m) (q' : Bool) : Prop where
  column : ∀ v, Goods L v.val → OpI.column v ⦃ c => columnOf c = (q', v.val.map fun x => (L.val x).val) ⦄
  val : ∀ z, (h.get z).val = if q' then z.2.val else z.1.val
  ext : ∀ z z', h.other z → h.other z' → h.get z = h.get z' → z = z'
  sym : ∀ f (x : Vals) e g, (∀ n, h.other (x n)) → h.other (codeword f x e g) ∧
    h.get (codeword f x e g) = ∑ k ∈ range (f + 1), (e : ZMod m) ^ k * h.get (x ((f + 1) * g + k))
  bits : ∃ b : U32, OpI.fieldScalarInst.BITS = ok b ∧ b.val = width q'
  taken : ∀ n y, y.length = Form.size [(q', n)] → (Bits.taken (width q') n y).map Nat.cast = halfRow h (_root_.MoulinMajority.unpack [(q', n)] y) n
  other : ∀ n y k, h.other (_root_.MoulinMajority.unpack [(q', n)] y k)
  modulus : m = modulus q'
  copy : ∀ x, OpI.fieldScalarInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst.clone x = ok x
  half : ∀ z, h.other z ↔ if q' then z.1 = 0 else z.2 = 0
variable {OpI : open.Opens F} {L : Laws OpI.fieldScalarInst m} {h : Half m} {q' : Bool} {y : Party G → Vals} {count : ℕ}

namespace AtRunState'
omit [Fact m.Prime] in
theorem then_at {α β} {c : Result α} {f : α → Result β} {Q : β → Prop} (P : α → Prop) (h : c ⦃ a => P a ⦄) (u : ∀ a, P a → f a ⦃ b => Q b ⦄) :
    (c >>= f) ⦃ b => Q b ⦄ := spec_bind h u
theorem fit_column (h : Half m) (oth : ∀ j n, h.other (y j n)) {k} (hk : k < count) : fit G.point t.parties t.f (y · k) = none ↔
    ¬ FitsL (numL (t.partyList.map G.point) : List (ZMod m)) (colL (rowsOf h t y count) count k) t.f := by
  have a := h.fits G.point t.parties t.f (fun j _ => y j k) fun j _ => oth j k
  rw [forall_const] at a
  rw [fitsL_col_iff h t y hk, ← a, ← Option.not_isSome_iff_eq_none, fit_isSome, fit_isSome]
  refine not_congr ⟨fun ⟨c, e⟩ => ⟨fun i _ => c i, fun j u => funext fun n => ?_⟩, fun ⟨c, e⟩ => ⟨fun i => c i 0, fun j u => ?_⟩⟩
  · rw [curve_apply, e j u]; rfl
  · have := congrFun (e j u) 0; rw [curve_apply] at this; exact this
variable [X : Rust.Ext]
omit X [Fact m.Prime] in
theorem column_spec (rows : Slice F) (len k : Usize) {n : ℕ} (hr : rows.val.length = len.val * n) (hk : k.val < len.val) (small : rows.val.length < 2 ^ 31)
    (start : alloc.vec.Vec F) (s0 : start.val = []) : Moulin_majority_fullOpenOpener.misfits_loop0_loop0 rows len start k ⦃ c =>
      c.val.map some = (List.range n).map fun i => rows.val[len.val * i + k.val]? ⦄ := by
  have big := usize_32
  unfold Moulin_majority_fullOpenOpener.misfits_loop0_loop0
  refine loop.spec_decr_nat (fun x => rows.val.length + len.val - x.2.val) (fun x => ∃ i ≤ n, x.2.val = len.val * i + k.val ∧
    x.1.val.map some = (List.range i).map fun i => rows.val[len.val * i + k.val]?) _ _ _ ?_ ⟨0, by simp, by simp, by simp [s0]⟩
  rintro ⟨c, a⟩ ⟨i, hi, e1, e2⟩
  dsimp only at e1 e2
  unfold Moulin_majority_fullOpenOpener.misfits_loop0_loop0.body
  have cl : c.val.length = i := by simpa using congrArg List.length e2
  dsimp only
  split
  · rename_i lt
    have lt : a.val < rows.val.length := by scalar_tac
    have il : i < n := by
      by_contra u
      have : len.val * n ≤ len.val * i := Nat.mul_le_mul_left _ (by omega)
      omega
    have : i ≤ len.val * i := Nat.le_mul_of_pos_left _ (by omega)
    have : len.val ≤ len.val * n := Nat.le_mul_of_pos_right _ (by omega)
    step as ⟨x, ex⟩
    step as ⟨c', ec⟩
    step as ⟨a', ea⟩
    refine ⟨⟨i + 1, il, by rw [ea, e1]; ring, ?_⟩, by omega⟩
    rw [ec, List.range_succ, List.map_append, List.map_append, e2, ex]
    simp [← e1, lt]
  · rename_i ge
    have : i = n := by
      by_contra u
      have : len.val * (i + 1) ≤ len.val * n := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at this; scalar_tac
    exact (spec_ok _).2 (this ▸ e2)
theorem quorum_points (hc : QuorumFits c t) : c.points .Old ⦃ v => nats v.val = t.partyList.map G.point ⦄ :=
  spec_mono (quorum_points_spec hc.ok (fun k a => by simp [Out.news hc] at a) hc.is (Out.small hc) .Old) fun _ e => e
theorem zero_fit (L : Laws OpI.fieldScalarInst m) (hc : QuorumFits c t) {v : alloc.vec.Vec U8} (hv : nats v.val = t.partyList.map G.point) :
    shamir.Fit.at_zero OpI.fieldScalarInst v.deref c.f ⦃ f => FitIs L f (FitL.atZero (t.partyList.map G.point) t.f) ∧
      f.parties.val = t.partyList.length ∧ f.weights.val.length ≤ t.partyList.length ∧ f.opens.val = 1 ⦄ := by
  have hf := f_lt_olds hc.batch.1
  have hvl : v.val.length = t.partyList.length := by simpa [nats] using congrArg List.length hv
  refine spec_mono (points_Fit_at_zero_spec L v.deref c.f (by simp [alloc.vec.Vec.deref, hvl, hc.is.f, hf])) fun f e => ?_
  rw [show (v.deref.val.map fun x => x.val) = t.partyList.map G.point by simpa [alloc.vec.Vec.deref, nats] using hv, hc.is.f] at e
  refine ⟨e, by rw [e.1]; simp [FitL.atZero, FitL.new], ?_, by rw [e.2.1]; rfl⟩
  have := congrArg List.length e.2.2.1
  simp only [List.length_map] at this
  rw [this]
  simp only [FitL.atZero, FitL.new, List.length_append, List.length_singleton, List.length_map, List.length_drop, numL]
  omega
end AtRunState'
open Refine.MoulinMajorityFull.Coordinator.AtRunState'
variable [X : Rust.Ext]
theorem misfits_spec (S : Sided OpI L h q') (hc : QuorumFits d.quorum.val t) (rows : Slice F) (hg : Goods L rows.val)
    (er : rows.val.map L.val = rowsOf h t y count) (oth : ∀ j n, h.other (y j n)) (few : count < 2 ^ 22) (first : Usize) (lt : first.val ≤ count)
    (fits : ∀ g < first.val, fit G.point t.parties t.f (y · g) ≠ none) : Moulin_majority_fullOpenOpener.misfits OpI d rows first ⦃ d' =>
      d' = { d with found := d'.found } ∧ toldOf d'.found = { toldOf d.found with misfit := (columns t (q', count) y).misfit } ⦄ := by
  have hf := f_lt_olds hc.batch.1
  have n128 := Out.few hc
  have big := usize_32
  have rl : rows.val.length = count * t.partyList.length := by simpa [rowsOf_length] using congrArg List.length er
  have rs : rows.val.length ≤ 2 ^ 22 * 128 := rl ▸ Nat.mul_le_mul few.le n128
  unfold Moulin_majority_fullOpenOpener.misfits
  simp only [plain, bind_tc_ok]
  refine spec_bind (quorum_points hc) fun v hv => ?_
  have vl : v.val.length = t.partyList.length := by simpa [nats] using congrArg List.length hv
  refine spec_bind (zero_fit L hc hv) fun ft ⟨e, s1, s2, s3⟩ => ?_
  step as ⟨len, el⟩
  have el : len.val = count := by rw [el]; simp [rl, vl, Nat.mul_div_cancel _ (show 0 < t.partyList.length by omega)]
  let P (k : ℕ) : Bool := decide (fit G.point t.parties t.f (y · k) = none)
  let col (k : ℕ) : Bool × List ℕ := (q', t.partyList.map fun j => if q' then (y j k).2.val else (y j k).1.val)
  refine then_at (fun w => w.val.map columnOf = ((List.range count).filter P).map col) ?_ fun w ew => ?_
  · unfold Moulin_majority_fullOpenOpener.misfits_loop0
    refine Plan.span_loop _ (fun k w => w.val.map columnOf = ((List.range k).filter P).map col ∧ w.val.length ≤ k) _ _ _ _ (by omega)
      ⟨by rw [List.filter_eq_nil_iff.2 fun g u => by simpa [P] using fits g (by simpa using u)]; rfl, by simp⟩ ?_ ?_
    · rintro k it it' w _ hk nx ⟨ew, wl⟩
      simp only [Moulin_majority_fullOpenOpener.misfits_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (column_spec rows len k (n := t.partyList.length) (el ▸ rl) hk (by omega) _ rfl) fun cl ec => ?_
      have kc : k.val < count := el ▸ hk
      have cll : cl.val.length = t.partyList.length := by simpa using congrArg List.length ec
      have at' (i) (a : i < cl.val.length) : rows.val[count * i + k.val]? = some cl.val[i] := by
        have := congrArg (·[i]?) ec
        simp only [List.getElem?_map, List.getElem?_eq_getElem a, List.getElem?_range (cll ▸ a), Option.map_some, Option.some.injEq, el] at this
        exact this.symm
      have gc : Goods L cl.val := fun x u => by
        obtain ⟨i, a, rfl⟩ := List.getElem_of_mem u; exact hg _ (List.mem_of_getElem? (at' i a))
      have vc : cl.val.map L.val = colL (rowsOf h t y count) count k.val := by
        rw [← er]
        refine List.ext_getElem (by simp [colL, rl, cll, Nat.mul_div_cancel_left _ (show 0 < count by omega)]) fun i a b => ?_
        simp [colL, List.getD_eq_getElem?_getD, at' i (by simpa using a)]
      refine spec_bind (points_Fit_open_spec L ft _ e cl.deref (by simpa using gc) (by omega) (by omega) (by omega)
        (by simp [cll, s1, Nat.div_self (show 0 < t.partyList.length by omega)]) (by simp; omega)
        (by simp only [Plan.deref_val, cll]; exact (Nat.mul_le_mul n128 (s2.trans n128)).trans (by omega))) fun o ⟨eo, _⟩ => ?_
      have fl : (t.partyList.map G.point).length = t.partyList.length := List.length_map _
      have on : o.isNone = P k.val := by
        have sh := fitShape_new (K := ZMod m) (t.partyList.map G.point) t.f [lagrL (numL ((t.partyList.map G.point).take (t.f + 1))) 0] (by omega)
        have rn := read_none sh (numL_olds_nodup h hc.ok hc.batch.1) (rows := cl.val.map L.val) (length := 1) (by simp [numL, cll])
        have c1 : colL (cl.val.map L.val) 1 0 = cl.val.map L.val := by
          refine List.ext_getElem (by simp [colL]) fun i a b => ?_
          simp [colL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < cl.val.length by simpa using b)]
        rw [Plan.deref_val, open_eq, FitL.atZero] at eo
        simp only [Nat.lt_one_iff, forall_eq, c1] at rn
        rw [vc, ← not_iff_not, ← fit_column h oth kc, ← vc] at rn
        by_cases z : fit G.point t.parties t.f (y · k.val) = none
        · rw [if_neg (rn.2 z)] at eo; rw [Option.map_eq_none_iff.1 eo]; exact (decide_eq_true z).symm
        · rw [if_pos (not_not.1 (mt rn.1 z))] at eo
          obtain ⟨_, rfl, -⟩ := Option.map_eq_some_iff.1 eo; exact (decide_eq_false z).symm
      simp only [core.option.Option.is_none, on]
      cases z : P k.val
      · exact (spec_ok _).2 ⟨rfl, by rw [List.range_succ, List.filter_append, ew]; simp [z], Nat.le_succ_of_le wl⟩
      · simp only [if_true]
        refine spec_bind (S.column cl gc) fun x ex => ?_
        have cv : (cl.val.map fun x => (L.val x).val) = t.partyList.map fun j => if q' then (y j k.val).2.val else (y j k.val).1.val := by
          rw [show (fun x => (L.val x).val) = ZMod.val ∘ L.val from rfl, ← List.map_map, vc, colL_rowsOf h t y kc, List.map_map]
          exact List.map_congr_left fun j _ => S.val _
        step as ⟨w', ew'⟩
        refine ⟨by rw [ew', List.range_succ, List.filter_append, List.map_append, List.map_append, ew]; simp only [List.filter_cons, z, if_true, List.filter_nil, List.map_cons, List.map_nil, ex]; rw [cv], by simp [ew']; omega⟩
    · rintro it w nx ⟨ew, -⟩
      simp only [Moulin_majority_fullOpenOpener.misfits_loop0.body, nx, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact el ▸ ew
  · simp only [coordinator.Relay.misfit, spec_ok]
    refine ⟨trivial, ?_⟩
    simp only [toldOf, Option.map_some, hv, hc.is.f, ew, columns]
    rfl
theorem runState_fitted (S : Sided OpI L h q') (hc : QuorumFits d.quorum.val t) (rows : Slice F) (hg : Goods L rows.val)
    (er : rows.val.map L.val = rowsOf h t y count) (oth : ∀ j n, h.other (y j n)) (zero : ∀ j n, count ≤ n → y j n = 0) (few : count < 2 ^ 22) :
    open.fitted OpI Moulin_majority_fullOpenOpener d rows ⦃ r d' => match fit G.point t.parties t.f y with
      | some f => d' = d ∧ ∃ v, r = .Ok v ∧ Goods L v.val ∧ v.val.map L.val = halfRow h (f 0) count
      | none => r = .Err (.Failed .OpenedDegree) ∧ d' = { d with found := d'.found } ∧
          toldOf d'.found = { toldOf d.found with misfit := (columns t (q', count) y).misfit } ⦄ := by
  have hf := f_lt_olds hc.batch.1
  have n128 := Out.few hc
  have big := Out.wide hc.wide
  have rl : rows.val.length = count * t.partyList.length := by simpa [rowsOf_length] using congrArg List.length er
  have rs : rows.val.length ≤ 2 ^ 22 * 128 := rl ▸ Nat.mul_le_mul few.le n128
  unfold open.fitted
  simp only [Moulin_majority_fullPrepRunning.quorum, plain, bind_tc_ok]
  refine spec_bind (quorum_points hc) fun v hv => ?_
  refine spec_bind (zero_fit L hc hv) fun ft ⟨e, s1, s2, s3⟩ => ?_
  refine spec_bind (points_Fit_read_spec L ft _ e rows hg (by omega) (by omega) (by omega)
    (by rw [s1, rl, Nat.mul_div_cancel _ (show 0 < t.partyList.length by omega)]) (by omega)
    ((Nat.mul_le_mul rs (s2.trans n128)).trans (by omega))) ?_
  rintro ⟨values, misfit⟩ ⟨g1, g2, g3⟩
  rw [er] at g2 g3
  have ln := land_none h hc.ok hc.batch.1 oth zero
  simp only [uncurry_apply_pair, secret.Secret.new, bind_tc_ok] at g1 g2 g3 ⊢
  cases misfit with
  | none =>
    obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 (ln.1 g3.symm)
    simp only [ef, core.option.Option.is_none, Option.isNone_none, moulin_majority_full.check, holds, plain, bind_tc_ok, if_true, prep.Running.link.default,
      core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false, spec_ok, uncurry_apply_pair]
    exact ⟨rfl, _, rfl, g1, g2.trans (land_values h hc.ok hc.batch.1 oth ef)⟩
  | some first =>
    have sh := fitShape_new (K := ZMod m) (t.partyList.map G.point) t.f [lagrL (numL ((t.partyList.map G.point).take (t.f + 1))) 0] (by simpa using hf)
    obtain ⟨a1, -, a3⟩ := (read_some sh (numL_olds_nodup h hc.ok hc.batch.1) (rows := rowsOf h t y count) (length := count)
      (by simp [rowsOf_length, numL]) first.val).1 g3.symm
    have nf : fit G.point t.parties t.f y = none := by
      by_contra u; have := ln.2 (Option.isSome_iff_ne_none.2 u); rw [fittedL, ← g3] at this; cases this
    refine spec_bind (misfits_spec S hc rows hg er oth few first a1.le fun g u => mt (fit_column h oth (u.trans a1)).1 (not_not.2 (a3 g u)))
      fun d' k => ?_
    simp only [nf, core.option.Option.is_none, Option.isNone_some, moulin_majority_full.check, holds, plain, bind_tc_ok, Bool.false_eq_true, if_false, spec_ok,
      uncurry_apply_pair]
    exact ⟨rfl, k⟩
end Refine.MoulinMajorityFull.Coordinator
