import Refine.Ogive.Abs
import Refine.Ogive.Proof.Bytes.Frame
import Rust.Std.Spec
/-! # Digests, halves and new states of a list -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
open Fips204 (part)
open Refine.Mldsa (Poly SignedPoly AllRed)
open Rime.Tie (vz In)
variable [X : ogive.Ext] {φ : Fns}

theorem name_of_spec (d : Array U8 64#usize) : list.name_of d ⦃ r => bytes r.val = nameOf (bytes d.val) ⦄ := by
  unfold list.name_of
  simp only [lift, Array.to_slice_mut, bind_tc_ok]
  step as ⟨s, hs, hl⟩
  step as ⟨t, ht⟩
  rw [Array.from_slice_val _ _ (by rw [ht]; simpa using hl), ht, hs, nameOf, ← bytes_take]
  simp
theorem half_spec (hX : Computes φ) {x G} (h : IsLink x G) (d1 : Array U8 64#usize) (l : U16) :
    list.half x d1 l ⦃ r => bytes r.val = half φ G (bytes d1.val) l.val ⦄ := by
  unfold list.half
  simp only [lift, bind_tc_ok]
  refine spec_bind (stream_lit hX h "half") fun f hf => spec_bind (part_spec hX hf _) fun f1 h1 =>
    spec_bind (word_spec hX h1 l) fun f2 h2 => spec_mono (secret_spec hX h2 _) fun r hr => ?_
  rw [hr, half, link_H_eq, Array.val_to_slice]; rfl
theorem across_spec (hX : Computes φ) (f : params.Form) (k : Array U8 32#usize) (d1 : Array U8 64#usize) :
    chain.across f k d1 ⦃ r => bytes r.val = across φ (form f) (bytes k.val) (bytes d1.val) ⦄ := by
  unfold chain.across switch.kept
  simp only [lift, bind_tc_ok, if_true]
  refine spec_bind (h_lit hX f "across") fun f0 hf => spec_bind (part_spec hX hf _) fun f1 h1 =>
    spec_bind (part_spec hX h1 _) fun f2 h2 => spec_mono (secret_spec hX h2 _) fun r hr => ?_
  rw [hr, across, H_eq, Array.val_to_slice, Array.val_to_slice]; rfl
theorem opened_spec (hX : Computes φ) {x g} (h : IsGroup x g) (d1 : Array U8 64#usize) (coin : Slice U8) :
    list.opened x d1 coin ⦃ r => bytes r.val = withCoin φ g (bytes d1.val) (bytes coin.val) ⦄ := by
  unfold list.opened
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_lit hX _ "opened") fun f0 hf => spec_bind (part_spec hX hf _) fun f1 h1 =>
    spec_bind (part_spec hX h1 _) fun f2 h2 => spec_mono (public_spec hX h2 _) fun r hr => ?_
  rw [hr, withCoin, H_eq, Array.val_to_slice, h.terms.form]; rfl
theorem Lists.digest_loop_spec (hX : Computes φ) (v : alloc.vec.Vec (Array U8 16#usize × U16)) (cts : Slice (Array U8 64#usize))
    (hl : cts.val.length ≤ v.val.length) {f head parts} (hf : IsFrame f head parts) :
    list.digest_loop ⟨0#usize, cts.len⟩ v cts f ⦃ r => IsFrame r head (parts ++
      ((v.val.map fun y => (bytes y.1.val, y.2.val)).zip (cts.val.map (bytes ·.val))).flatMap fun y => [le 2 y.1.2, y.2]) ⦄ := by
  unfold list.digest_loop
  generalize hz : (v.val.map fun y => (bytes y.1.val, y.2.val)).zip (cts.val.map (bytes ·.val)) = z
  have lz : z.length = cts.val.length := by rw [← hz]; simp; omega
  refine index_loop _ (fun k r => IsFrame r head (parts ++ (z.take k).flatMap fun y => [le 2 y.1.2, y.2])) _ _ _ _ (by simp)
    (by simpa using hf) ?_ ?_
  · intro k it it' r hk e hr
    have hk : k.val < cts.val.length := by simpa using hk
    unfold list.digest_loop.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨a, j, hy⟩
    refine spec_bind (word_spec hX hr j) fun f1 h1 => ?_
    step as ⟨c, hc⟩
    refine spec_bind (part_spec hX h1 _) fun f2 h2 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have ez : z[k.val]'(by omega) = ((bytes a.val, j.val), bytes c.val) := by
      subst hz
      simp only [List.getElem_zip, List.getElem_map, ← hy, ← hc]
    rw [List.take_succ_eq_append_getElem (by omega), List.flatMap_append, ez]
    simpa using h2
  · intro it it' r e hr
    unfold list.digest_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lz])] at hr⟩
theorem digest_spec (hX : Computes φ) {x g y a} (h : IsGroup x g) (pid : Array U8 64#usize) (hy : IsAsked y a) (hs : a.slots < 2 ^ 16)
    (mu : Array U8 64#usize) (cts : Slice (Array U8 64#usize)) (hl : cts.val.length ≤ a.attempts.length) :
    list.digest x pid y mu cts ⦃ r => bytes r.val = listDigest φ g (bytes pid.val) a (bytes mu.val) (cts.val.map (bytes ·.val)) ⦄ := by
  obtain ⟨y1, y2, -, -, -, y6, y7⟩ := hy
  unfold list.digest switch.kept
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_lit hX _ "list") fun f0 hf => spec_bind (part_spec hX hf _) fun f1 h1 =>
    spec_bind (part_spec hX h1 _) fun f2 h2 => spec_bind (word_spec hX h2 _) fun f3 h3 => spec_bind (word_spec hX h3 _) fun f4 h4 => ?_
  have c : (UScalar.cast .U16 y.slots).val = a.slots := by
    rw [UScalar.cast_val_eq, y6]; exact Nat.mod_eq_of_lt hs
  have one : (core.convert.num.FromU16Bool.from true).val = 1 := by decide
  step as ⟨i, hi⟩
  rw [c, one, mul_one] at hi
  refine spec_bind (word_spec hX h4 _) fun f5 h5 => spec_bind (part_spec hX h5 _) fun f6 h6 =>
    spec_bind (Lists.digest_loop_spec hX _ cts (by rw [← y7] at hl; simpa using hl) h6) fun f7 h7 => spec_mono (public_spec hX h7 _) fun r hr => ?_
  rw [hr, listDigest, H_eq, y7, h.terms.form, ← h.names.2.1, y1, y2, hi]
  simp only [Array.val_to_slice]; rfl
theorem stage_new_spec (τ : Terms) (d1 : Array U8 64#usize) : stage.Stage.new d1 ⦃ r => IsStage τ r (.new (bytes d1.val)) ⦄ := by
  unfold stage.Stage.new
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine (spec_ok _).2 ⟨⟨rfl, rfl, by simp [Stage.new, zeros, bytes, byte], rfl⟩, ⟨rfl, by simp [Stage.new]⟩, ⟨.nil, rfl⟩, ⟨.nil, rfl⟩,
    rfl, rfl, by simp [Stage.new]⟩
theorem chain_new_spec (τ : Terms) : chain.Chain.new ⦃ r => IsChain τ r .new ⦄ := by
  unfold chain.Chain.new
  simp only [wipe.Wiped.new, bind_tc_ok]
  exact (spec_ok _).2 ⟨by simp [Chain.new, zeros, bytes, byte], rfl, .nil⟩
end Refine.Ogive
