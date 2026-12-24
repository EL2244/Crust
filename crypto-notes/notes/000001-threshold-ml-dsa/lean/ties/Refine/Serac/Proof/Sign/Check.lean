import Refine.Serac.Proof.Sign.Base
import Refine.NunatakCores.Proof.Keys.Write
/-! # Check -/
noncomputable section
namespace Refine.Serac.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine serac Refine.SeedEngine Refine.SeedEngine.Proof Fips204
open Refine.SeedEngine.Batch (listed)
open Refine.NunatakCores (Pads keyBytes shifted IsPair block deg slotE slotOf slotF byPlace)
open Refine.NunatakCores.Proof.Sign hiding pads Ready others_lt others_spec pads_spec padQ shift_spec terms_spec opened_spec add_planes_spec plane_spec digits_spec wbit zero_loop packed_spec core_val element_spec
open Common (Bytes)
open Refine.Mldsa (read rq Gives AllRed vq)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]

theorem element_spec (words : Slice U64) (i : Usize) (h : 4 * i.val + 4 ≤ words.val.length) :
    sign.element words i ⦃ r => elK r = digits gen (wide words.val / 2 ^ (256 * i.val) % 2 ^ 256) ⦄ := by
  unfold sign.element
  have := words.property
  step as ⟨i1, e1⟩
  step with Residue.slice_at_spec words i1 (by omega) as ⟨x0, h0⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step with Residue.slice_at_spec words i4 (by omega) as ⟨x1, h1⟩
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  step with Residue.slice_at_spec words i7 (by omega) as ⟨x2, h2⟩
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  step with Residue.slice_at_spec words i10 (by omega) as ⟨x3, h3⟩
  refine congrArg (digits gen) (Nat.eq_of_testBit_eq fun a => ?_)
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  show bit [x0, x1, x2, x3] a = (_ && bit words.val _)
  by_cases ha : a < 256
  · rw [bit_eq, bit_eq, show (a + 256 * i.val) % 64 = a % 64 by omega, show (a + 256 * i.val) / 64 = 4 * i.val + a / 64 by omega,
      h0, h1, h2, h3, e1, e4, e3, e7, e6, e10, e9, decide_eq_true ha, Bool.true_and]
    have : a / 64 = 0 ∨ a / 64 = 1 ∨ a / 64 = 2 ∨ a / 64 = 3 := by omega
    rcases this with c | c | c | c <;> rw [c] <;> rfl
  · rw [decide_eq_false ha, Bool.false_and]
    exact Nat.testBit_lt_two_pow ((wide_lt [x0, x1, x2, x3]).trans_le (Nat.pow_le_pow_right (by norm_num) (by simp; omega)))

theorem packed_spec (v : view.View) (h : v.top.val.length = 96) : sign.packed v ⦃ r => r.val.length = 24 ∧
    elsK r.val = (List.range 24).map fun i => digits gen (wide v.top.val / 2 ^ (256 * i) % 2 ^ 256) ⦄ := by
  have big := @usize_big
  unfold sign.packed sign.packed_loop
  refine index_loop _ (fun i r => r.val.length = i ∧
    elsK r.val = (List.range i).map fun i => digits gen (wide v.top.val / 2 ^ (256 * i) % 2 ^ 256)) _ _ _ _ (by simp) ⟨rfl, by simp [elsK]⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < 24 := hi
    simp only [sign.packed_loop.body, e, bind_tc_ok]
    refine spec_bind (element_spec _ i (by rw [deref_val]; omega)) fun x hx => ?_
    clear e
    refine spec_bind (alloc.vec.Vec.push_spec r x (by omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, by rw [hw, List.length_append, h1]; rfl, ?_⟩
    rw [hw, List.range_succ, List.map_append, ← h2, List.map_singleton, ← deref_val v.top, ← hx]; simp [elsK]
  · intro it it' r e h
    simp only [sign.packed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, h⟩

theorem opened_spec (v : view.View) (h : v.low.val.length = 1536 ∧ Red v.low.val) : sign.opened v ⦃ r => r.val.length = 256 ∧ RedF r.val ∧
    elsF r.val = (List.range 256).map (slotF (byPlace 5 0) ((byPlace 6 fun l => (((nats v.low.val)[l]! : ℕ) : Fips204.Fq)).map ntt)) ⦄ := by
  unfold sign.opened core.slice.SliceArray.as_flattened_mut
  have big := @usize_big
  simp only [Array.to_slice_mut, lift, bind_tc_ok, bind_assoc, uncurry_apply_pair]
  refine spec_bind (Pₘ := fun flat : Slice U32 => flat.val.length = 1536) ?_ fun flat lf => ?_
  · have l : ((Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).to_slice.val.flatMap (·.val)).length = 1536 := by
      rw [List.length_flatMap, List.map_congr_left (g := fun _ => 256) fun x _ => x.property]; rfl
    unfold core.slice.SliceArray.as_flattened
    rw [dif_pos (by omega), spec_ok, Slice.from_val, l]
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp [lf, h.1])) fun y hy => ?_
  generalize hA : Array.from_slice (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)) _ = A
  have cell : ∀ i < 6, ∀ j < 256, (A.val[i]!).val[j]! = v.low.val[256 * i + j]! := fun i hi j hj => by
    rw [← hA, Array.from_slice_val _ _ (by simp), Slice.from_val, getElem!_pos _ i (by simpa using hi), List.getElem_mapIdx,
      dif_pos (by simp [hy, h.1]; omega)]
    simp [hy, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hj]
  refine spec_bind (Mldsa.vector_ntt_spec A.to_slice 6#usize ⟨by simp, fun i hi j hj => ?_⟩) ?_
  · rw [to_slice_val, cell i hi j hj]; exact Residue.red_get h.2 _
  rintro b ⟨b1, b2, b3, -⟩
  have eb : (A.from_slice b).to_slice.val = b.val := by rw [to_slice_val, Array.from_slice_val _ _ (by simpa using b3)]
  have b2 : vq b.val 6 = (byPlace 6 fun l => (((nats v.low.val)[l]! : ℕ) : Fips204.Fq)).map ntt := by
    rw [to_slice_val] at b2
    have b2 : vq b.val 6 = (vq A.val 6).map ntt := b2
    refine b2.trans (congrArg _ (Vector.ext fun i hi => Vector.ext fun j hj => ?_))
    simp only [vq, rq, byPlace, Vector.getElem_ofFn, cell i hi j hj, Residue.nats_get]
  have zc : ∀ i < 5, ∀ j : ℕ, (((Array.repeat 5#usize (Array.repeat 256#usize 0#u32)).to_slice.val[i]!).val[j]!).val = 0 := fun i hi j => by
    rw [to_slice_val, Array.repeat_val, getElem!_pos _ i (by simpa using hi), List.getElem_replicate, Array.repeat_val]
    exact Residue.replicate_zero rfl _ j
  have z : vq (Array.repeat 5#usize (Array.repeat 256#usize 0#u32)).to_slice.val 5 = byPlace 5 0 := Vector.ext fun i hi => Vector.ext fun j hj => by
    simp only [vq, rq, byPlace, Vector.getElem_ofFn, zc i hi j]; rfl
  unfold sign.opened_loop
  refine index_loop _ (fun i r => r.val.length = i ∧ RedF r.val ∧ elsF r.val = (List.range i).map (slotF (byPlace 5 0) (vq b.val 6)))
    _ _ _ _ (by simp) ⟨rfl, by simp [RedF], by simp [elsF]⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2, h3⟩
    rw [slots_val] at hi
    simp only [sign.opened_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (NunatakCores.Proof.slot_spec _ _ i ⟨by simp, fun i hi j _ => by rw [zc i hi j]; decide⟩ (eb ▸ b1) hi) fun f hf => ?_
    rw [eb, z] at hf
    refine spec_bind (alloc.vec.Vec.push_spec r f (by omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, by rw [hw, List.length_append, h1]; rfl, ?_, ?_⟩
    · rw [hw]; intro x hx
      rcases List.mem_append.1 hx with c | c
      · exact h2 x c
      · rw [List.mem_singleton.1 c]; exact hf.1
    · rw [hw, List.range_succ, List.map_append, ← h3]; simp [elsF, hf.2]
  · intro it it' r e h
    simp only [sign.opened_loop.body, e, bind_tc_ok]
    rw [slots_val, b2] at h
    exact (spec_ok _).2 ⟨r, rfl, h⟩

theorem zero_loop (x : fq.F) (d : U64) : sign.check_loop ⟨0#usize, fq.DEGREE⟩ x d
    ⦃ y r => y = x ∧ (r.val = 0 ↔ d.val = 0 ∧ ∀ j < 11, (x.val[j]!).val = 0) ⦄ := NunatakCores.Proof.Sign.zero_loop x d

theorem check_spec (sh : key.Share) (v : view.View) (own sums : fq.F × k.K) {x y} (hlow : v.low.val.length = 1536 ∧ Red v.low.val)
    (htop : v.top.val.length = 96) (htag : sh.tag.1.val.length = 256 ∧ RedF sh.tag.1.val ∧ sh.tag.2.val.length = 24)
    (hx : IsPair own x) (hy : IsPair sums y) : sign.check sh v own sums ⦃ r => (r = true ↔ Check sh (shown v) x y) ⦄ := by
  unfold sign.check Check
  refine spec_bind (opened_spec v hlow) ?_
  rintro sent ⟨s1, s2, s3⟩
  refine spec_bind (packed_spec v htop) ?_
  rintro bits ⟨b1, b2⟩
  rw [← hx.1.2, ← hx.2, ← hy.1.2, ← hy.2]
  simp only [shown]
  rw [← s3, ← b2]
  obtain ⟨f, a⟩ := own
  obtain ⟨f1, a1⟩ := sums
  generalize sh.tag = tag at htag
  obtain ⟨t1, t2⟩ := tag
  refine spec_bind (plusF_spec f f1 hx.1.1 hy.1.1) fun f2 e2 => ?_
  refine spec_bind (dotF_spec _ _ (by rw [deref_val]; exact htag.2.1) (by rw [deref_val]; exact s2)
    (by rw [deref_val, deref_val, s1, htag.1])) fun f3 e3 => ?_
  refine spec_bind (minusF_spec f2 f3 e2.1 e3.1) fun x ex => ?_
  refine spec_bind (plusK_spec a a1) fun k2 ek2 => ?_
  refine spec_bind (dotK_spec _ _ (by rw [deref_val, deref_val, b1, htag.2.2])) fun k3 ek3 => ?_
  refine spec_bind (plusK_spec k2 k3) fun y ey => ?_
  rw [deref_val, deref_val] at e3 ek3
  refine spec_bind (Residue.at_spec y 0#usize (by decide)) fun y0 h0 => ?_
  refine spec_bind (Residue.at_spec y 1#usize (by decide)) fun y1 h1' => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (Residue.at_spec y 2#usize (by decide)) fun y2 h2' => ?_
  refine spec_bind (Residue.at_spec y 3#usize (by decide)) fun y3 h3' => ?_
  refine spec_bind (zero_loop x _) ?_
  rintro ⟨x1, d⟩ ⟨rfl, hd⟩
  refine spec_bind (wipeF x1) fun _ _ => spec_bind (wipeK y) fun _ _ => spec_mono (ct.open_spec _ _) fun r hr => ?_
  have hd : d.val = 0 ↔ _ := hd
  rw [hr, decide_eq_true_iff, UScalar.eq_equiv, show (0#u64 : U64).val = 0 from rfl, hd, UScalar.val_or, UScalar.val_or, UScalar.val_or,
    Nat.or_eq_zero_iff, Nat.or_eq_zero_iff, Nat.or_eq_zero_iff, h0, h1', h2', h3', zeroF_iff ex.1, ex.2, e2.2, e3.2, sub_eq_zero, and_comm]
  refine and_congr_right fun _ => (zeroK_iff y).trans ?_
  rw [ey, ek2, ek3, CharTwo.add_eq_zero]

end Refine.Serac.Proof.Sign
