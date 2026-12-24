import Refine.MoulinMajorityFull.Proof.CodeStd
import Refine.MoulinMajorityFull.Proof.MovedHidden
import Refine.MoulinMajorityFull.Proof.WireBitsValues
open Common Rust Moulin
open moulin_majority_full.field.Fp.Insts moulin_majority_full.field.Fq.Insts
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext]

def PadsBy {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (x : link.Link) (n : ℕ) (pads : ℕ → ZMod m) : Prop :=
  ∀ s : Slice F, s.val.length = n → (∀ v ∈ s.val, L.good v) → x.pad I s ⦃ r => r.val.length = n ∧
    (∀ v ∈ r.val, L.good v) ∧ ∀ k < n, (r.val.map L.val).getD k 0 = (s.val.map L.val).getD k 0 + pads k ⦄

def padVals {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (vals : List F) (pads : ℕ → ZMod m) : List ℕ :=
  (List.range vals.length).map fun k => ((vals.map L.val).getD k 0 + pads k).val

theorem padded_spec {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) {b : U32} (hB : I.BITS = ok b)
    (hb : b.val ≤ 64) (x : link.Link) (values : alloc.vec.Vec F) (pads : ℕ → ZMod m)
    (hp : PadsBy L x values.val.length pads) (hg : ∀ v ∈ values.val, L.good v)
    (fits : values.val.length * b.val ≤ Usize.max) :
    moved.padded I x values ⦃ r => bytes r.val = Bits.wrote b.val (padVals L values.val pads) ⦄ := by
  unfold moved.padded
  simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, secret.Secret.Insts.CoreOpsDerefDeref.deref,
    alloc.vec.Vec.deref_mut, lift, bind_tc_ok, secret.Secret.new]
  step with hp values.slice rfl hg as ⟨s1, h1, h2, h3⟩
  have ed : (alloc.vec.Vec.deref ({ slice := s1 } : alloc.vec.Vec F)).val = s1.val := by
    simp [alloc.vec.Vec.deref]
  have ev : values.slice.val = values.val := rfl
  rw [ev] at h3
  step with Bits.write_values_spec L hB hb _ (by rw [ed]; exact h2) (by rw [ed, h1]; exact fits) as ⟨v3, hv3⟩
  rw [hv3, ed]
  congr 1
  apply List.ext_getElem
  · simp [Bits.residues, padVals, h1]
  · intro k k1 k2
    have hk : k < values.val.length := by simpa [Bits.residues, h1] using k1
    have e := h3 k hk
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (show k < s1.val.length by omega),
      Option.map_some, Option.getD_some] at e
    simp [Bits.residues, padVals, e, List.getD_eq_getElem?_getD]

omit X in
theorem fp_bits : field.Scalar.BITS field.Fp.Insts.Moulin_majority_fullFieldScalar = ok 44#u32 := by
  show ok field.Fp.Insts.Moulin_majority_fullFieldScalar.BITS = ok 44#u32
  unfold field.Fp.Insts.Moulin_majority_fullFieldScalar.BITS; rfl
omit X in
theorem fq_bits' : field.Scalar.BITS field.Fq.Insts.Moulin_majority_fullFieldScalar = ok 23#u32 := by
  show ok field.Fq.Insts.Moulin_majority_fullFieldScalar.BITS = ok 23#u32
  unfold field.Fq.Insts.Moulin_majority_fullFieldScalar.BITS; rfl

theorem entry_spec (x : link.Link) (xs : alloc.vec.Vec field.Fp) (ys : alloc.vec.Vec field.Fq) (pp : ℕ → Fp)
    (pq : ℕ → Fq) (hpp : PadsBy fpLaws x xs.val.length pp) (hpq : PadsBy fqLaws x ys.val.length pq)
    (gx : ∀ v ∈ xs.val, FpOk v) (gy : ∀ v ∈ ys.val, FqOk v) (hn : xs.val.length ≤ 2 ^ 20) (hm : ys.val.length ≤ 2 ^ 20) :
    moved.entry x xs ys ⦃ r => bytes r.val = Bits.wrote 44 (padVals fpLaws xs.val pp) ++ Bits.wrote 23 (padVals fqLaws ys.val pq) ⦄ := by
  unfold moved.entry
  step with padded_spec fpLaws fp_bits (by decide) x xs pp hpp gx (by scalar_tac) as ⟨e1, h1⟩
  step with padded_spec fqLaws fq_bits' (by decide) x ys pq hpq gy (by scalar_tac) as ⟨e2, h2⟩
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have l1 : e1.val.length = (44 * xs.val.length + 7) / 8 := by
    rw [← bytes_length e1.val, h1, Bits.wrote_length, padVals, List.length_map, List.length_range]
  have l2 : e2.val.length = (23 * ys.val.length + 7) / 8 := by
    rw [← bytes_length e2.val, h2, Bits.wrote_length, padVals, List.length_map, List.length_range]
  have ed : (alloc.vec.Vec.deref e2).val = e2.val := by simp [alloc.vec.Vec.deref]
  step with Code.secret_extend_spec e1 (alloc.vec.Vec.deref e2) (by rw [ed, l1, l2]; scalar_tac) as ⟨r, hr⟩
  rw [hr, bytes_append, h1, ed, h2]

omit X in
@[step] theorem moved_wide_spec : moved.WIDE ⦃ r => r.val = 1301 ⦄ := by
  unfold moved.WIDE moved.BASE moved.CHECKS
  step as ⟨r, hr⟩
  simp [hr]

def movedP (wp : Fp) (s1 mb : List field.Fp) (w : List I128) (k : ℕ) : Fp :=
  wp * (if k < s1.length then valAt fpOf s1 k else valAt fpOf mb (k - s1.length)) - (movedWideAt w k : Fp)
def movedQ (wq : Fq) (mq : List field.Fq) (w : List I128) (k : ℕ) : Fq :=
  (movedWideAt w k : Fq) - wq * valAt fqOf mq k

theorem hidden_entry_spec (x : link.Link) (s1 mb : Slice field.Fp) (mq : Slice field.Fq) (wide : Slice I128)
    (wp : Fp) (wq : Fq) (pp : ℕ → Fp) (pq : ℕ → Fq)
    (hwp : quorum.Quorum.weight field.Fp.Insts.Moulin_majority_fullFieldScalar x.quorum.val .Dealers x.place ⦃ r => FpOk r ∧ fpOf r = wp ⦄)
    (hwq : quorum.Quorum.weight field.Fq.Insts.Moulin_majority_fullFieldScalar x.quorum.val .Dealers x.place ⦃ r => FqOk r ∧ fqOf r = wq ⦄)
    (hl : s1.val.length + mb.val.length = 1301) (hq : mq.val.length = 1301) (hwl : wide.val.length = 1301)
    (gs : ∀ a ∈ s1.val, FpOk a) (gm : ∀ a ∈ mb.val, FpOk a) (gq : ∀ a ∈ mq.val, FqOk a) (hw : WideOk wide.val)
    (hpp : PadsBy fpLaws x 1301 pp) (hpq : PadsBy fqLaws x 1301 pq) :
    moved.hidden_entry x s1 mb mq wide ⦃ r => bytes r.val =
      Bits.wrote 44 ((List.range 1301).map fun k => (movedP wp s1.val mb.val wide.val k + pp k).val) ++
      Bits.wrote 23 ((List.range 1301).map fun k => (movedQ wq mq.val wide.val k + pq k).val) ⦄ := by
  unfold moved.hidden_entry
  have ea : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global x.quorum = ok x.quorum.val := rfl
  simp only [ea, bind_tc_ok, secret.Secret.new]
  step with hwp as ⟨p, gp, vp⟩
  step with hwq as ⟨q, gq', vq⟩
  step with moved_wide_spec as ⟨i, hi⟩
  step with moved_wide_spec as ⟨i1, hi1⟩
  step with hidden_loop0_spec s1 wide p (alloc.vec.Vec.with_capacity field.Fp i) gp gs (by omega) hw
    (by simp [alloc.vec.Vec.with_capacity]) as ⟨x1, a1, a2, a3⟩
  step with moved_wide_spec as ⟨i4, hi4⟩
  step with hidden_loop1_spec s1 mb wide p x1 i4 gp gm (by omega) (by omega) (by omega) hw a1 a2 as ⟨x2, b1, b2, b3, b4⟩
  step with moved_wide_spec as ⟨i5, hi5⟩
  step with hidden_loop2_spec mq wide q (alloc.vec.Vec.with_capacity field.Fq i1) i5 gq' gq (by omega) (by omega) hw
    (by simp [alloc.vec.Vec.with_capacity]) as ⟨y1, c1, c2, c3⟩
  step with entry_spec x x2 y1 pp pq (by rw [b1, hi4]; exact hpp) (by rw [c1, hi5]; exact hpq) b2 c2
    (by rw [b1, hi4]; omega) (by rw [c1, hi5]; omega) as ⟨r, hr⟩
  have eP : padVals fpLaws x2.val pp = (List.range 1301).map fun k => (movedP wp s1.val mb.val wide.val k + pp k).val := by
    unfold padVals
    rw [b1, hi4]
    refine List.map_congr_left fun k hk => ?_
    have hk' : k < 1301 := List.mem_range.1 hk
    show (valAt fpOf x2.val k + pp k).val = _
    unfold movedP
    split_ifs with h
    · rw [b3 k h, a3 k h, vp]
    · rw [b4 k (by omega) (by omega), vp]
  have eQ : padVals fqLaws y1.val pq = (List.range 1301).map fun k => (movedQ wq mq.val wide.val k + pq k).val := by
    unfold padVals
    rw [c1, hi5]
    refine List.map_congr_left fun k hk => ?_
    have hk' : k < 1301 := List.mem_range.1 hk
    show (valAt fqOf y1.val k + pq k).val = _
    rw [c3 k (by omega), vq]
    rfl
  rw [hr, eP, eQ]

theorem hidden_spec (x : link.Link) (s1 mb : Slice field.Fp) (mq : Slice field.Fq) (wide : alloc.vec.Vec I128)
    (wp : Fp) (wq : Fq) (pp : ℕ → Fp) (pq : ℕ → Fq)
    (hwp : quorum.Quorum.weight field.Fp.Insts.Moulin_majority_fullFieldScalar x.quorum.val .Dealers x.place ⦃ r => FpOk r ∧ fpOf r = wp ⦄)
    (hwq : quorum.Quorum.weight field.Fq.Insts.Moulin_majority_fullFieldScalar x.quorum.val .Dealers x.place ⦃ r => FqOk r ∧ fqOf r = wq ⦄)
    (hl : s1.val.length + mb.val.length = 1301) (hq : mq.val.length = 1301) (hwl : wide.val.length = 1301)
    (gs : ∀ a ∈ s1.val, FpOk a) (gm : ∀ a ∈ mb.val, FpOk a) (gq : ∀ a ∈ mq.val, FqOk a) (hw : WideOk wide.val)
    (hpp : PadsBy fpLaws x 1301 pp) (hpq : PadsBy fqLaws x 1301 pq) :
    moved.hidden x s1 mb mq wide ⦃ r => bytes r.val =
      Bits.wrote 44 ((List.range 1301).map fun k => (movedP wp s1.val mb.val wide.val k + pp k).val) ++
      Bits.wrote 23 ((List.range 1301).map fun k => (movedQ wq mq.val wide.val k + pq k).val) ⦄ := by
  unfold moved.hidden
  step as ⟨i2, hi2⟩
  step with moved_wide_spec as ⟨i3, hi3⟩
  simp only [massert, show i2 = i3 from UScalar.eq_of_val_eq (by simp at hi2; omega), if_true, bind_tc_ok]
  step with moved_wide_spec as ⟨i5, hi5⟩
  simp only [show Slice.len mq = i5 from UScalar.eq_of_val_eq (by simp; omega), if_true, bind_tc_ok,
    secret.Secret.Insts.CoreOpsDerefDeref.deref]
  step with moved_wide_spec as ⟨i7, hi7⟩
  simp only [show alloc.vec.Vec.len wide = i7 from UScalar.eq_of_val_eq (by simp; omega), if_true, bind_tc_ok]
  have ew : (alloc.vec.Vec.deref wide).val = wide.val := by simp [alloc.vec.Vec.deref]
  step with hidden_entry_spec x s1 mb mq (alloc.vec.Vec.deref wide) wp wq pp pq hwp hwq hl hq (by rw [ew]; exact hwl) gs gm gq
    (by rw [ew]; exact hw) hpp hpq as ⟨f, hf⟩
  simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, core.mem.take, ew] at hf ⊢
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  exact (spec_ok _).2 hf

end Refine.MoulinMajorityFull
