import Refine.PingoHelped.Proof.Ahead.Binary
import Refine.PingoHelped.Proof.Ahead.Each
/-! # Helpers ahead: values as bytes, pads and common values -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead ControlFlow
variable {Γ : Family}

theorem getAll_step (b : Bytes) (k : ℕ) : (range (k + 1)).mapM (fun x => getF ((b.drop (32 * x)).take 32)) =
    ((range k).mapM fun x => getF ((b.drop (32 * x)).take 32)).bind fun l => (getF ((b.drop (32 * k)).take 32)).map fun y => l ++ [y] := by
  rw [List.range_succ, List.mapM_append]
  cases (range k).mapM fun x => getF ((b.drop (32 * x)).take 32) <;> simp
  cases getF ((b.drop (32 * k)).take 32) <;> simp
theorem mapM_none {α β : Type} (f : α → Option β) (a b : List α) (h : a.mapM f = none) : (a ++ b).mapM f = none := by
  rw [List.mapM_append, h]; rfl
theorem read_spec (hw : Words64) (b : Slice U8) (n : Usize) (hn : n.val < 2 ^ 40) :
    values.read b n ⦃ r => Res (fun a v => Holds a.val v ∧ v.length = n.val) r (getAll n.val (bytes b.val)) ⦄ := by
  unfold values.read getAll
  have mx := hw.max
  step with reader_new_spec b as ⟨r, _, hr⟩
  step as ⟨i, hi⟩
  show (if (b.len != i) = true then _ else _) ⦃ _ ⦄
  split
  · rename_i c
    have c : b.val.length ≠ 32 * n.val := fun q => by simp [UScalar.eq_of_val_eq (show b.len.val = i.val by simp [q, hi])] at c
    rw [if_neg (by simpa using c)]
    exact (spec_ok _).2 rfl
  · rename_i c
    have c : b.val.length = 32 * n.val := by
      simpa [hi] using c
    rw [if_pos (by simpa using c)]
    unfold values.read_loop
    refine span_loop stepsSize _ (fun k (y : wire.Reader × alloc.vec.Vec field.Fe) => Left y.1 ((bytes b.val).drop (32 * k)) ∧ ∃ v,
      (range k).mapM (fun x => getF (((bytes b.val).drop (32 * x)).take 32)) = some v ∧ Holds y.2.val v ∧ v.length = k) _ _ _ _
      ⟨by simpa using hr, [], rfl, ⟨by simp, rfl⟩, rfl⟩ ?_ ?_
    · rintro k it it' ⟨r, out⟩ _ hk e ⟨h1, v, h2, h3, h4⟩
      dsimp only at h1 h3
      have lo : out.val.length = k.val := h3.length.trans h4
      simp only [values.read_loop.body, e, bind_tc_ok]
      step as ⟨out1, ho⟩
      step with field_spec' h1 as ⟨x, r', hx⟩
      obtain ⟨-, ⟨a, y, -, e1, rfl, h5, l⟩ | ⟨-, e1, rfl, -⟩ | ⟨c', -, -⟩⟩ := hx.cases
      · simp only [branch_ok, bind_tc_ok]
        step as ⟨_, back, _, hb⟩
        refine .inl ⟨_, rfl, by rw [List.drop_drop] at l; exact l, v ++ [y], by rw [getAll_step, h2, e1]; rfl, ?_, by simp [h4]⟩
        dsimp only
        rw [hb, alloc.vec.Vec.set_val_eq, ho, ← lo, List.set_append_right _ _ le_rfl]
        simpa using h3.snoc h5
      · simp only [branch_err, bind_tc_ok, residual_err]
        refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
        obtain ⟨m, hm⟩ : ∃ m, n.val = k.val + 1 + m := ⟨n.val - (k.val + 1), by omega⟩
        rw [hm, List.range_add, mapM_none _ _ _ (by rw [getAll_step, h2, e1]; rfl)]
        rfl
      · simp at c'; omega
    · rintro it it' ⟨r, out⟩ e ⟨-, v, h2, h3, h4⟩
      simp only [values.read_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [show max (0#usize).val n.val = n.val by simp] at h2 h4
      rw [h2]; exact ⟨h3, h4⟩
theorem putF_length (x : F) : (putF x).length = 32 := by simp [putF]
theorem write_spec (hw : Words64) (x : Slice field.Fe) {v} (h : Holds x.val v) (hl : v.length < 2 ^ 40) : values.write x ⦃ r => bytes r.val = v.flatMap putF ⦄ := by
  unfold values.write values.write_loop
  have mx := hw.max
  have lx := h.length
  step as ⟨n, hn⟩
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U8 => bytes r.val = v.flatMap putF) ?_ fun r hr => by step; exact hr
  refine index_loop _ (fun k (y : alloc.vec.Vec U8) => bytes y.val = (v.take k).flatMap putF ∧ y.val.length = 32 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' y hi e ⟨h1, h2⟩
    have hi : i.val < x.val.length := by simpa using hi
    simp only [values.write_loop.body, e, lift, bind_tc_ok]
    step as ⟨a, ha⟩
    step with encode_is (ha ▸ h.get i.val hi) as ⟨w, hw⟩
    step as ⟨y', hy⟩
    refine ⟨_, rfl, ?_, by rw [hy]; simp; omega⟩
    rw [hy, List.take_succ_eq_append_getElem (by omega), List.flatMap_append, bytes_append, h1, to_slice_val, hw, getElem!_pos v _ (by omega)]
    simp
  · intro it it' y e h1
    simp only [values.write_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1.1, List.take_of_length_le (by simp [lx])]⟩
theorem write_big_spec (hw : Words64) (τ : Tower) (x : Slice binary.Big) {v} (h : HoldsL τ x.val v) (out : alloc.vec.Vec U8) (hl : out.length + 32 * v.length < 2 ^ 60) :
    pool.write_big x out ⦃ r => bytes r.val = bytes out.val ++ v.flatMap τ.put ⦄ := by
  unfold pool.write_big pool.write_big_loop
  have mx := hw.max
  have lx := h.length
  have hl : out.val.length + 32 * v.length < 2 ^ 60 := hl
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U8 => bytes r.val = bytes out.val ++ v.flatMap τ.put ∧ out.val.length ≤ r.val.length) ?_ fun r hr => ?_
  · refine index_loop _ (fun k (y : alloc.vec.Vec U8) => bytes y.val = bytes out.val ++ (v.take k).flatMap τ.put ∧ y.val.length = out.val.length + 32 * k)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' y hi e ⟨h1, h2⟩
      have hi : i.val < x.val.length := by simpa using hi
      simp only [pool.write_big_loop.body, e, lift, bind_tc_ok]
      step as ⟨a, ha⟩
      step with encode_spec τ a as ⟨w, hw⟩
      step as ⟨y', hy⟩
      refine ⟨_, rfl, ?_, by rw [hy]; simp; omega⟩
      rw [hy, List.take_succ_eq_append_getElem (by omega), List.flatMap_append, bytes_append, h1, to_slice_val, hw, ha]
      simp [← show x.val.map (bigVal τ) = v from h]
    · intro it it' y e h1
      simp only [pool.write_big_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [h1.1, List.take_of_length_le (by simp [lx])], by omega⟩
  · step as ⟨s, hs⟩
    step
    exact hr.1
theorem big_spec (τ : Tower) {s f i} (h : Gives s f i) : values.big s ⦃ x s' => bigVal τ x = τ.get (read f i 32) ∧ Gives s' f (i + 32) ⦄ := by
  unfold values.big
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok, uncurry_apply_pair]
  step with Mldsa.squeeze_spec s _ h as ⟨s', y, h1, h2, h3⟩
  have l3 : (Array.repeat 32#usize 0#u8).to_slice.val.length = 32 := by simp
  rw [l3] at h1 h2 h3
  step with decode_spec τ as ⟨x, hx⟩
  refine ⟨?_, h3⟩
  rw [hx, Array.val_to_slice, back_val _ _ h1, h2, List.take_of_length_le (by simp [Mldsa.read])]
theorem big_loop (τ : Tower) {n g} (x : Slice binary.Big) (h : Each (IsL τ) x.val n g) {s f} (hs : Gives s f 0) :
    values.pad_big_loop0_loop0 ⟨0#usize, x.len⟩ x s ⦃ r => Each (IsL τ) r.val n fun e => g e + τ.get (read f (32 * e) 32) ⦄ := by
  unfold values.pad_big_loop0_loop0
  refine add_loop _ x h _ hs (fun i it it' y s u hi e h1 h2 => ?_) fun it it' y s e => by simp [values.pad_big_loop0_loop0.body, e]
  simp only [values.pad_big_loop0_loop0.body, e, bind_tc_ok]
  step as ⟨a, ha⟩
  step with big_spec τ h1 as ⟨b, s', hb, h3⟩
  step with plus_spec τ a b as ⟨w, hw⟩
  step as ⟨y', hy⟩
  exact ⟨_, w, _, rfl, by simp [hy], by rw [IsL, hw, hb, ha, h2], h3⟩
theorem signed_step (up : Prop) [Decidable up] (y : Slice field.Fe) (i : Usize) (hi : i.val < y.val.length) {u v w} (h : Is y.val[i.val] u) (hv : Is v w) :
    (if up then (do let a ← Slice.index_usize y i; field.Fe.Insts.CoreOpsArithAddFeFe.add a v)
      else (do let a ← Slice.index_usize y i; field.Fe.Insts.CoreOpsArithSubFeFe.sub a v)) ⦃ r => Is r (u + (if up then 1 else -1) * w) ⦄ := by
  split
  · step as ⟨a, ha⟩
    exact spec_mono (add_is (ha ▸ h) hv) fun w k => k.congr (by ring)
  · step as ⟨a, ha⟩
    exact spec_mono (sub_is (ha ▸ h) hv) fun w k => k.congr (by ring)
theorem pad_loop (i o : Usize) {n g} (x : Slice field.Fe) (h : Each Is x.val n g) {s f} (hs : Gives s f 0) :
    values.pad_loop0_loop0 ⟨0#usize, x.len⟩ i x o s ⦃ r => Each Is r.val n fun e => g e + (if o > i then 1 else -1) * drawF f (32 * e) ⦄ := by
  unfold values.pad_loop0_loop0
  refine add_loop _ x h _ hs (fun k it it' y s u hk e h1 h2 => ?_) fun it it' y s e => by simp [values.pad_loop0_loop0.body, e]
  simp only [values.pad_loop0_loop0.body, e, bind_tc_ok]
  step with field_spec s h1 as ⟨v, s', hv, h3⟩
  step with signed_step (o > i) y k hk h2 hv as ⟨w, hw⟩
  step as ⟨y', hy⟩
  exact ⟨_, w, _, rfl, by simp [hy], hw, h3⟩
theorem hand_loop (i o : Usize) {n g} (x : Slice field.Fe) (h : Each Is x.val n g) {s f} (hs : Gives s f 0) :
    values.handed_loop0_loop0 ⟨0#usize, x.len⟩ i o x s ⦃ r => Each Is r.val n fun e => g e + (if ¬ i < o then 1 else -1) * drawF f (32 * e) ⦄ := by
  unfold values.handed_loop0_loop0
  refine add_loop _ x h _ hs (fun k it it' y s u hk e h1 h2 => ?_) fun it it' y s e => by simp [values.handed_loop0_loop0.body, e]
  simp only [values.handed_loop0_loop0.body, e, bind_tc_ok]
  step with field_spec s h1 as ⟨v, s', hv, h3⟩
  have := signed_step (¬ i < o) y k hk h2 hv
  rw [ite_not] at this
  step with this as ⟨w, hw⟩
  step as ⟨y', hy⟩
  exact ⟨_, w, _, rfl, by simp [hy], hw, h3⟩

variable {R : Rig Γ} {p : engine.Parts} {Z : Form} {z : Sizes} (c : Rigged R p Z z)
include c
theorem with_spec {t l} (h : Named t l) (q : Place Γ) (o : Usize) (ho : o.val = q) (x : Slice U8) :
    values.with p o t x ⦃ s => Gives s (R.K.ofPair l (bytes x.val) q) 0 ⦄ := by
  unfold values.with
  have lt (q : Place Γ) : R.K.party q < 25 := (R.K.S q).2.trans_le c.facts.2.2.2.2
  have := lt R.K.j; have := lt q
  step with c.pairs_spec q o ho as ⟨a, ha⟩
  step with c.set_spec R.K.j _ c.place as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step with c.set_spec q _ ho as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  simp only [lift, bind_tc_ok]
  refine spec_mono (one_spec h a _ x) fun s hs => ?_
  have s (k) (hk : k < 25) : 1 <<< k % U64.size = 2 ^ k := by
    rw [Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt ((Nat.pow_lt_pow_right (by norm_num) (show k < 64 by omega)).trans_eq (by simp [U64.size, U64.numBits]))
  have e : (i1 ||| i3).val = word {R.K.S R.K.j, R.K.S q} := by
    rw [UScalar.val_or, h1, h3, hi, h2, s _ ‹_›, s _ ‹_›, word]
    by_cases e : R.K.S R.K.j = R.K.S q
    · simp [Pingo.Signer.party, e]
    · rw [Finset.sum_pair e]
      have ne : R.K.party R.K.j ≠ R.K.party q := fun h => e (Fin.ext h)
      have o {a b : ℕ} (l : b < a) : 2 ^ a ||| 2 ^ b = 2 ^ a + 2 ^ b := by
        simpa using (Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by norm_num) l) 1).symm
      rcases Nat.lt_or_gt_of_ne ne with l | l
      · rw [Nat.or_comm, Nat.add_comm]; exact o l
      · exact o l
  rwa [ha, e] at hs
theorem pad_spec {t l} (h : Named t l) (n : Usize) (hn : n.val ≤ Γ.row.T) (x : Slice U8) (y : Slice field.Fe) {v} (hv : Holds y.val v) :
    values.pad p n t x y ⦃ r => Holds r.val (padded R n.val l (bytes x.val) v) ⦄ := by
  unfold values.pad values.pad_loop0
  let φ (q : Place Γ) (e : ℕ) : F := (if R.K.j < q then 1 else -1) * drawF (R.K.ofPair l (bytes x.val) q) (32 * e)
  refine spec_mono (sum_loop _ _ _ (by simp) y (each_of hv) (fun q e => if h : q < Γ.row.T then if q ≠ R.K.j then φ ⟨q, h⟩ e else 0 else 0)
    (fun q it it' y u _ hq e hy => ?_) fun it it' y e => by simp [values.pad_loop0.body, e]) fun r hr => ?_
  · have hT : q.val < Γ.row.T := by omega
    simp only [values.pad_loop0.body, e, bind_tc_ok, dif_pos hT]
    show (if (q != p.place) = true then _ else _) ⦃ _ ⦄
    split
    · rename_i d
      have d : q.val ≠ R.K.j := fun k => by simp [UScalar.eq_of_val_eq (k.trans c.place.symm)] at d
      step with with_spec c h ⟨q.val, hT⟩ q rfl x as ⟨s, hs⟩
      step with pad_loop p.place q y hy hs as ⟨y', h1⟩
      refine ⟨_, rfl, h1.congr fun e _ => ?_⟩
      have up : q > p.place ↔ R.K.j < ⟨q.val, hT⟩ := by rw [Fin.lt_def, ← c.place]; rfl
      rw [if_pos d, if_congr up rfl rfl]
    · rename_i d
      have d : q.val = R.K.j := by rw [← c.place]; simpa using d
      exact (spec_ok _).2 ⟨_, rfl, hy.congr fun e _ => by rw [if_neg (by omega), add_zero]⟩
  · rw [padded, mapIdx_bang]
    refine (hr.congr fun e _ => ?_).holds
    rw [sum_places _ _ hn (φ · e) (fun q => q.val < n.val ∧ q ≠ R.K.j) _ (fun q _ k => by simp [k, Fin.ext_iff]) fun q k => ⟨by simp, k.1⟩]
    congr
theorem pad_big_spec {t l} (h : Named t l) (n : Usize) (hn : n.val ≤ Γ.row.T) (x : Slice U8) (y : Slice binary.Big) {v} (hv : HoldsL R.τ y.val v) :
    values.pad_big p n t x y ⦃ r => HoldsL R.τ r.val (paddedL R n.val l (bytes x.val) v) ⦄ := by
  unfold values.pad_big values.pad_big_loop0
  let φ (q : Place Γ) (e : ℕ) := R.τ.get (read (R.K.ofPair l (bytes x.val) q) (32 * e) 32)
  refine spec_mono (sum_loop _ _ _ (by simp) y (eachL_of hv) (fun q e => if h : q < Γ.row.T then if q ≠ R.K.j then φ ⟨q, h⟩ e else 0 else 0)
    (fun q it it' y u _ hq e hy => ?_) fun it it' y e => by simp [values.pad_big_loop0.body, e]) fun r hr => ?_
  · have hT : q.val < Γ.row.T := by omega
    simp only [values.pad_big_loop0.body, e, bind_tc_ok, dif_pos hT]
    show (if (q != p.place) = true then _ else _) ⦃ _ ⦄
    split
    · rename_i d
      have d : q.val ≠ R.K.j := fun k => by simp [UScalar.eq_of_val_eq (k.trans c.place.symm)] at d
      step with with_spec c h ⟨q.val, hT⟩ q rfl x as ⟨s, hs⟩
      step with big_loop R.τ y hy hs as ⟨y', h1⟩
      exact ⟨_, rfl, h1.congr fun e _ => by rw [if_pos d]⟩
    · rename_i d
      have d : q.val = R.K.j := by rw [← c.place]; simpa using d
      exact (spec_ok _).2 ⟨_, rfl, hy.congr fun e _ => by rw [if_neg (by omega), add_zero]⟩
  · rw [paddedL, mapIdx_getD _ 0]
    refine (hr.congr fun e _ => ?_).holdsL
    rw [sum_places _ _ hn (φ · e) (fun q => q.val < n.val ∧ q ≠ R.K.j) _ (fun q _ k => by simp [k, Fin.ext_iff]) fun q k => ⟨by simp, k.1⟩]
    congr
theorem signs_iff : p.place < z.signers ↔ Signs R := by rw [Signs, ← c.place, ← c.signers]; rfl
theorem ends_spec : values.ends p z.signers ⦃ a b => a.val ≤ b.val ∧ b.val ≤ Γ.row.T ∧ ∀ q : Place Γ, Across R q ↔ a.val ≤ q.val ∧ q.val < b.val ⦄ := by
  unfold values.ends
  have := c.facts; have := c.signers; have l : p.set.len.val = Γ.row.T := by simpa using c.set.1
  split
  · rename_i d
    refine (spec_ok _).2 ⟨show z.signers.val ≤ p.set.len.val by omega, l.le, fun q => ?_⟩
    have := q.2
    show _ ↔ z.signers.val ≤ q.val ∧ q.val < p.set.len.val
    simp only [Across, (signs_iff c).1 d, true_iff]; omega
  · rename_i d
    refine (spec_ok _).2 ⟨Nat.zero_le _, show z.signers.val ≤ _ by omega, fun q => ?_⟩
    show _ ↔ 0 ≤ q.val ∧ q.val < z.signers.val
    simp only [Across, mt (signs_iff c).2 d, false_iff]; omega
theorem hand_spec {t l} (h : Named t l) (q : Place Γ) (o : Usize) (ho : o.val = q) (pid : Digest) (k : U8) (n : Usize) :
    values.hand p z.signers o t pid k n ⦃ s => Gives s (hand R l (bytes pid.val) (.ofNat 256 k.val) n.val q) 0 ⦄ := by
  unfold values.hand hand
  have mx := c.words.max
  have tail (a b : Place Γ) (x y : Usize) (hx : x.val = a) (hy : y.val = b) : (do
      let i ← Slice.index_usize p.set x
      let i1 ← Slice.index_usize p.set y
      let s ← lift (Array.to_slice (Array.make 2#usize [i, i1]))
      let v ← names.input pid s
      let v1 ← alloc.vec.Vec.push v k
      let a ← hash.number n
      let s1 ← lift (Array.to_slice a)
      let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s1
      values.with p o t (alloc.vec.Vec.deref v2)) ⦃ s =>
      Gives s (R.K.ofPair l (input (bytes pid.val) [R.K.party a, R.K.party b] ++ [.ofNat 256 k.val] ++ two n.val) q) 0 ⦄ := by
    step with c.set_spec a x hx as ⟨i, hi⟩
    step with c.set_spec b y hy as ⟨i1, hi1⟩
    simp only [lift, bind_tc_ok]
    step with input_spec c.words pid as ⟨v, hv⟩
    have lv : v.val.length = 68 := by rw [← bytes_length, hv]; simp [input, nats, two]
    step as ⟨v1, h1⟩
    step as ⟨w, hw⟩
    step as ⟨v2, h2⟩
    · rw [h1]; simp; omega
    refine spec_mono (with_spec c h q o ho _) fun s hs => ?_
    have e : byte k = Fin.ofNat 256 k.val := Fin.ext (Nat.mod_eq_of_lt (by scalar_tac)).symm
    rw [deref_val, h2, h1, bytes_append, bytes_append, hv, to_slice_val w, hw] at hs
    simpa [nats, hi, hi1, e] using hs
  split
  · rename_i d
    rw [if_pos ((signs_iff c).1 d), bind_tc_ok]
    exact tail q R.K.j o p.place ho c.place
  · rename_i d
    rw [if_neg (mt (signs_iff c).2 d), bind_tc_ok]
    exact tail R.K.j q p.place o c.place ho
theorem handed_spec (pid : Digest) (k : U8) (n : Usize) (y : Slice field.Fe) {v} (hv : Holds y.val v) :
    values.handed p z.signers pid k n y ⦃ r => Holds r.val (handed R (bytes pid.val) (.ofNat 256 k.val) n.val v) ⦄ := by
  unfold values.handed values.handed_loop0
  step with ends_spec c as ⟨a, b, h1, h2, h3⟩
  let φ (q : Place Γ) (e : ℕ) : F := (if Signs R then -1 else 1) * drawF (hand R "pingo/helped-hand-p" (bytes pid.val) (.ofNat 256 k.val) n.val q) (32 * e)
  refine spec_mono (sum_loop _ _ _ h1 y (each_of hv) (fun q e => if h : q < Γ.row.T then φ ⟨q, h⟩ e else 0)
    (fun q it it' y u _ hq e hy => ?_) fun it it' y e => by simp [values.handed_loop0.body, e]) fun r hr => ?_
  · have hT : q.val < Γ.row.T := by omega
    simp only [values.handed_loop0.body, e, bind_tc_ok, dif_pos hT]
    step with hand_spec c (labelled "pingo/helped-hand-p" (by simp)) ⟨q.val, hT⟩ q rfl pid k n as ⟨s, hs⟩
    step with hand_loop p.place z.signers y hy hs as ⟨y', h1⟩
    exact ⟨_, rfl, h1.congr fun e _ => by simp only [φ, ite_not, signs_iff c]⟩
  · rw [handed, mapIdx_bang]
    refine (hr.congr fun e _ => ?_).holds
    rw [sum_places _ _ h2 (φ · e) (Across R) _ (fun q k k' => by simp [(h3 q).2 ⟨k, k'⟩]) fun q k => (h3 q).1 k, Finset.mul_sum]
theorem handed_big_spec (pid : Digest) (k : U8) (n : Usize) (y : Slice binary.Big) {v} (hv : HoldsL R.τ y.val v) :
    values.handed_big p z.signers pid k n y ⦃ r => HoldsL R.τ r.val (handedL R (bytes pid.val) (.ofNat 256 k.val) n.val v) ⦄ := by
  unfold values.handed_big values.handed_big_loop0
  step with ends_spec c as ⟨a, b, h1, h2, h3⟩
  let φ (q : Place Γ) (e : ℕ) := R.τ.get (read (hand R "pingo/helped-hand-l" (bytes pid.val) (.ofNat 256 k.val) n.val q) (32 * e) 32)
  refine spec_mono (sum_loop _ _ _ h1 y (eachL_of hv) (fun q e => if h : q < Γ.row.T then φ ⟨q, h⟩ e else 0)
    (fun q it it' y u _ hq e hy => ?_) fun it it' y e => by simp [values.handed_big_loop0.body, e]) fun r hr => ?_
  · have hT : q.val < Γ.row.T := by omega
    simp only [values.handed_big_loop0.body, e, bind_tc_ok, dif_pos hT]
    step with hand_spec c (labelled "pingo/helped-hand-l" (by simp)) ⟨q.val, hT⟩ q rfl pid k n as ⟨s, hs⟩
    refine spec_bind (big_loop R.τ y hy hs) fun y' h1 => (spec_ok _).2 ⟨_, rfl, h1⟩
  · rw [handedL, mapIdx_getD _ 0]
    refine (hr.congr fun e _ => ?_).holdsL
    rw [sum_places _ _ h2 (φ · e) (Across R) _ (fun q k k' => by simp [(h3 q).2 ⟨k, k'⟩]) fun q k => (h3 q).1 k]
theorem common_spec {t l} (h : Named t l) (x : Slice U8) (hx : x.length ≤ 95) (n : Usize) (hn : n.val < 2 ^ 16) :
    values.common p t x n ⦃ r => Holds r.val.val (common R l (bytes x.val) n.val) ⦄ := by
  unfold values.common
  simp only [lift, bind_tc_ok]
  have e : (Std.Array.empty U8).to_slice.val = [] := List.eq_nil_of_length_eq_zero (by simp)
  step with known_spec c.laws c.words c.seeds h x (Std.Array.empty U8).to_slice n hx (by simp only [e]; simp) (by simp) hn as ⟨k, _, _, hk⟩
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair,
    zeroize.Zeroizing.new, spec_ok]
  simpa [e, nats, element, place, common, Pingo.Signer.ofSet] using hk.2
theorem common_one {t l} (h : Named t l) (x : Slice U8) (hx : x.length ≤ 95) : (do
    let y ← values.common p t x 1#usize
    let v ← zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize) y
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v 0#usize) ⦃ r => Is r (common R l (bytes x.val) 1)[0]! ⦄ := by
  step with common_spec c h x hx 1#usize (by simp) as ⟨y, hy⟩
  have l : y.val.val.length = 1 := by rw [hy.length]; simp [common]
  step as ⟨v, hv⟩
  step as ⟨r, hr⟩
  subst hv
  exact hr ▸ hy.get 0 _
theorem blind_spec (pid : Digest) : values.blind p pid ⦃ r => Is r (blind R (bytes pid.val)) ⦄ := by
  unfold values.blind
  simp only [lift, bind_tc_ok]
  refine spec_mono (common_one c (labelled "pingo/helped-blind-p" (by simp)) pid.to_slice (by simp)) fun r hr => ?_
  rwa [to_slice_val] at hr
omit c in
theorem input_one (hw : Words64) (pid : Digest) (s : Usize) : names.input pid (Array.make 1#usize [s]).to_slice ⦃ v =>
    bytes v.val = input (bytes pid.val) [s.val] ∧ v.val.length = 66 ⦄ :=
  spec_mono (input_spec hw pid _ (by simp)) fun v hv => ⟨by simpa [nats] using hv, by rw [← bytes_length, hv]; simp [input, nats, two]⟩
theorem coin_spec (pid : Digest) (s : Usize) : values.coin p pid s ⦃ r => Is r (firstCoin R (bytes pid.val) s.val) ⦄ := by
  unfold values.coin
  simp only [lift, bind_tc_ok]
  step with input_one c.words pid s as ⟨v, hv, lv⟩
  refine spec_mono (common_one c (labelled "pingo/helped-first-coin" (by simp)) v.deref (by simp [lv])) fun r hr => ?_
  rwa [deref_val, hv] at hr
/-- The weights of the first t places. -/
theorem weights_spec (t : Usize) (ht : t.val ≤ Γ.row.T) (hj : R.K.j.val < t.val) : seeds.lagrange t ⦃ r => r.length = t.val ∧
    Is r.val[R.K.j.val]! (∏ q : Place Γ with q.val < t.val ∧ q ≠ R.K.j, Γ.places.x q / (Γ.places.x q - Γ.places.x R.K.j)) ⦄ := by
  obtain ⟨π, hπ⟩ := exists_places (ht.trans c.facts.2.2.2.1)
  refine spec_mono (Sd.lagrange_spec hπ t rfl (ht.trans c.facts.2.2.2.1)) fun r hr => ?_
  have l : r.val.length = t.val := by simpa using hr.length
  refine ⟨l, ?_⟩
  rw [getElem!_pos _ _ (by omega)]
  refine (hr.get _ (by omega)).congr ?_
  rw [getElem!_pos _ _ (by simpa using hj), List.getElem_ofFn, Places.weight]
  refine Finset.prod_bij' (fun q _ => ⟨q.val, q.2.trans_le ht⟩) (fun q hq => ⟨q.val, (Finset.mem_filter.1 hq).2.1⟩)
    (fun q hq => by simpa [Fin.ext_iff] using hq) (fun q hq => by simpa [Fin.ext_iff] using (Finset.mem_filter.1 hq).2.2)
    (fun _ _ => rfl) (fun _ _ => rfl) fun q _ => by simp only [hπ _, c.counts _]

end Refine.PingoHelped.Ahead
