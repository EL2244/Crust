import Refine.Serac.Statement.Sign
import Refine.Serac.Proof.Profile
import Refine.NunatakCores.Proof.Sign.Nonce
import Refine.NunatakCores.Proof.Sign.TopPlanes
/-! # The streams of pads, pads modulo q and the response -/
noncomputable section
namespace Refine.Serac.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine serac Refine.SeedEngine Refine.SeedEngine.Proof Fips204
open Refine.SeedEngine.Batch (listed)
open Refine.NunatakCores (Pads keyBytes shifted IsPair block deg slotE slotOf slotF byPlace)
open Refine.NunatakCores.Proof.Sign hiding pads Ready others_lt others_spec pads_spec padQ shift_spec terms_spec opened_spec add_planes_spec plane_spec digits_spec wbit zero_loop packed_spec core_val
open Common (Bytes)
open Refine.Mldsa (read rq Gives AllRed vq)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]

/-- The pads of a step of the code. -/
abbrev pads (st : sign.Step) (sh : key.Share) (layer : Slice (Array U8 32#usize)) : Pads :=
  padsOf sh (keyBytes layer.val) st.signers.val (bytes st.d.val)
/-- What the streams of a step need: n holders, with one layer key each. -/
structure Ready (st : sign.Step) (sh : key.Share) (layer : Slice (Array U8 32#usize)) (n : ℕ) : Prop where
  small : n ≤ 31
  me : sh.me.val < n
  keys : layer.val.length = n
  signers : st.signers.val < 2 ^ n
theorem _root_.Refine.Serac.Signer.ready {st : sign.Step} {sh layer L} (h : Signer sh layer L st.signers.val) :
    Ready st sh layer (N sh.group.profile) := ⟨by have := h.share.group.row.sizes; omega, h.share.me, h.layer, h.signs.1.2⟩

theorem others_lt {st sh layer n} (h : Ready st sh layer n) : ∀ l ∈ (pads st sh layer).others, l < n :=
  fun l hl => listed_lt h.signers l (List.mem_of_mem_filter hl)
theorem holds_eq (L : view.Limits) (r : U64) : view.Limits.holds L r = ok true := by simp [view.Limits.holds]
theorem others_spec {st sh layer n} (h : Ready st sh layer n) (L : view.Limits) :
    sign.Step.others st sh.me L ⦃ r => nats r.val = (pads st sh layer).others ⦄ := by
  have := h.small; have := h.me
  unfold sign.Step.others rule.PADS
  refine spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => ?_
  simp only [holds_eq, bind_tc_ok, if_true, lift]
  refine spec_bind (Deal.one_shl sh.me (by omega)) fun i hi => spec_mono (Batch.Proof.members_spec _) fun r hr => ?_
  have e := Residue.members_without st.signers (j := sh.me.val) (by omega) hi
  rw [hr, pads, padsOf, Pads.others, listed, listed, List.filter_filter]
  refine List.filter_congr fun l hl => ?_
  have hl := List.mem_range.1 hl
  have := Finset.ext_iff.1 e l
  simp only [mem_members, Finset.mem_erase, hl, true_and] at this
  rw [Bool.eq_iff_iff, this]; simp
theorem pads_spec {st sh layer n} (h : Ready st sh layer n) (l i : Usize) (s : String) (hs : Label s) (hl : l.val < n) (hi : i.val < 256) :
    sign.Step.pads st sh layer l (toStr s) i ⦃ r => Gives r ((pads st sh layer).tape s i.val l.val) 0 ⦄ := by
  have := h.small; have := h.me; have hk := h.keys
  unfold sign.Step.pads
  refine spec_bind (Pₘ := fun t : Std.Array U8 3#usize => bytes t.val = le 1 i.val ++ le 1 (min sh.me.val l.val) ++ le 1 (max sh.me.val l.val)) ?_ fun t ht => ?_
  · split
    · have c : sh.me.val < l.val := by scalar_tac
      rw [min_eq_left c.le, max_eq_right c.le, ← Deal.low_byte i hi, ← Deal.low_byte l (by omega), ← Deal.low_byte sh.me (by omega)]
      simp [lift]
    · have c : l.val ≤ sh.me.val := by scalar_tac
      rw [min_eq_right c, max_eq_left c, ← Deal.low_byte i hi, ← Deal.low_byte l (by omega), ← Deal.low_byte sh.me (by omega)]
      simp [lift]
  step as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  refine spec_mono (prf_spec a s _ hs) fun r hr => ?_
  rw [joined_three, to_slice_val, to_slice_val, to_slice_val, ht] at hr
  have e : (keyBytes layer.val)[l.val]! = bytes a.val := by simp [keyBytes, ha, show l.val < layer.val.length by omega]
  simpa only [pads, padsOf, Pads.tape, e, List.append_assoc] using hr
/-- The sign of a pad, as the code reads it. -/
theorem sign_eq (st : sign.Step) (sh : key.Share) layer (l : Usize) :
    (if decide (sh.me < l) = true then (1 : ℤ) else -1) = (pads st sh layer).sign l.val := if_congr (by simp [padsOf]) rfl rfl
/-- Member number j of a list of holders. -/
theorem at_list {o : alloc.vec.Vec Usize} {all : List ℕ} (ho : nats o.val = all) (j : Usize) (hj : j.val < all.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) o j ⦃ l => l.val = all[j.val] ⦄ := by
  subst ho
  exact spec_mono (vec_at o j (by simpa using hj)) fun l el => by simp only [nats, List.getElem_map, el]

theorem resQ_iff {v : List U32} {x : List SeedEngine.Fq} : Red v ∧ resQ v = x ↔ nats v = x.map ZMod.val := by
  refine ⟨fun ⟨h, e⟩ => ?_, fun h => ⟨hold_red h, ?_⟩⟩
  · rw [← e, resQ, List.map_map, nats]
    exact List.map_congr_left fun a ha => (ZMod.val_cast_of_lt (h a ha)).symm
  · have := congrArg (List.map fun n : ℕ => (n : SeedEngine.Fq)) h
    simp only [nats, List.map_map, Function.comp_def, ZMod.natCast_zmod_val, List.map_id'] at this
    exact this
omit X in
theorem padQ_length {t σ x i y j} (e : padQ t σ x i = some (y, j)) : y.length = x.length := by
  obtain ⟨⟨π, j'⟩, eπ, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  rw [List.length_zipWith, (manyBelowQ_facts eπ).1, min_self]

theorem pad_spec (values : Slice U32) (s : mldsa.keccak.Stream) (add : Bool) {t i j} {x y : List SeedEngine.Fq} (hs : Gives s t i)
    (hv : nats values.val = x.map ZMod.val) (e : padQ t (if add then 1 else -1) x i = some (y, j)) :
    sign.pad values s add ⦃ r s' => nats r.val = y.map ZMod.val ∧ Gives s' t j ⦄ := by
  obtain ⟨⟨π, j'⟩, eπ, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  obtain ⟨hl, hq, -⟩ := manyBelowQ_facts eπ
  have l1 := hold_length hv
  unfold sign.pad
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 values.len rfl as ⟨p0, _, lp⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (residues_spec s _ hs (show manyBelowQ _ p0.val.length i = some (π, j') by rw [show p0.val.length = x.length by simpa [l1] using lp]; exact eπ)) ?_
  rintro ⟨s', pad⟩ ⟨hp, hs'⟩
  try dsimp only at hp hs' ⊢
  have l2 : pad.val.length = x.length := by rw [← hl, ← hp, nats_length]
  have pq : ∀ i < x.length, IsQ pad.val[i]! (π[i]! : ℕ) := fun i hi =>
    Residue.isQ_of_val (by rw [← hp, Residue.nats_get]) (by rw [getElem!_pos π i (by omega)]; exact hq _ (List.getElem_mem _))
  have fin : ∀ (r : Slice U32) (s : ℤ), (r.val.length = values.val.length ∧ ∀ j < values.val.length, IsQ r.val[j]! (x[j]! + s * (π[j]! : ℕ))) →
      nats r.val = (List.zipWith (fun (v : SeedEngine.Fq) (p : ℕ) => v + (s : SeedEngine.Fq) * p) x π).map ZMod.val := fun r s ⟨h1, h2⟩ =>
    hold_of (by simp; omega) fun i hi => by
      have hi' : i < x.length := by simp at hi; omega
      have := h2 i (by omega)
      rwa [getElem!_pos (List.zipWith _ x π) i hi, List.getElem_zipWith, ← getElem!_pos x i hi', ← getElem!_pos π i (by omega)]
  have el : alloc.vec.Vec.len (⟨pad⟩ : alloc.vec.Vec U32) = values.len := UScalar.eq_of_val_eq (by simpa [l1] using l2)
  have at' : ∀ i : Usize, i.val < x.length → alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) (⟨pad⟩ : alloc.vec.Vec U32) i
      ⦃ b => IsQ b (π[i.val]! : ℕ) ⦄ := fun i hi => spec_mono (vec_at _ i (by simpa [l2] using hi)) fun b eb => by
    have := pq _ hi
    rwa [getElem!_pos pad.val _ (by omega), show pad.val[i.val] = b from eb.symm] at this
  simp only [uncurry_apply_pair, el]
  split
  · unfold sign.pad_loop0
    refine spec_bind (Gaps.slice_loop _ (fun j v => IsQ v (x[j]! + (1 : ℤ) * (π[j]! : ℕ))) values ?_ ?_) fun r h =>
      spec_bind (wipe_vec _ (fun _ => ⟨_, rfl⟩) _) fun _ _ => (spec_ok _).2 ⟨fin r 1 h, hs'⟩
    · intro i it it' y hi e hy hs
      simp only [sign.pad_loop0.body, e, bind_tc_ok]
      refine spec_bind (Residue.slice_at_spec y i (by omega)) fun a ea => spec_bind (at' i (by omega)) fun b eb => ?_
      refine spec_bind (addQ_spec a b (ea ▸ hs ▸ hold_get hv (by omega)) eb) fun c hc => ?_
      step as ⟨z, hz⟩
      exact ⟨c, by simpa using hc, by rw [hz]⟩
    · intro it it' y e
      simp [sign.pad_loop0.body, e]
  · unfold sign.pad_loop1
    refine spec_bind (Gaps.slice_loop _ (fun j v => IsQ v (x[j]! + (-1 : ℤ) * (π[j]! : ℕ))) values ?_ ?_) fun r h =>
      spec_bind (wipe_vec _ (fun _ => ⟨_, rfl⟩) _) fun _ _ => (spec_ok _).2 ⟨fin r (-1) h, hs'⟩
    · intro i it it' y hi e hy hs
      simp only [sign.pad_loop1.body, e, bind_tc_ok]
      refine spec_bind (Residue.slice_at_spec y i (by omega)) fun a ea => spec_bind (at' i (by omega)) fun b eb => ?_
      refine spec_bind (subQ_spec a b (ea ▸ hs ▸ hold_get hv (by omega)) eb) fun c hc => ?_
      step as ⟨z, hz⟩
      exact ⟨c, by simpa [sub_eq_add_neg] using hc, by rw [hz]⟩
    · intro it it' y e
      simp [sign.pad_loop1.body, e]

theorem response_spec (st : sign.Step) {sh : key.Share} (v : view.View) (a : attempts.Attempt) (hme : sh.me.val < 32)
    (hs : sh.s1.val.length = 5 ∧ AllRed sh.s1.val 5) (hc : Mldsa.Red v.c) (hy : a.y.val.length = 1280 ∧ Red a.y.val) :
    sign.Step.response st sh v a ⦃ r => nats r.val = (response sh st.signers.val (rq v.c) a).map ZMod.val ⦄ := by
  have big := @usize_big
  unfold sign.Step.response sign.transform response
  refine spec_bind (lagrangeQ_spec _ _ hme) fun w hw => spec_bind (Mldsa.ntt_spec v.c hc) fun ch ⟨rc, ec⟩ => ?_
  generalize weight pointQ 0 st.signers.val sh.me.val = x at hw
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 profile.NONCE rfl as ⟨out, _, lo⟩
  rw [nonce_val] at lo
  unfold sign.Step.response_loop0
  refine index_loop _ (fun k (o : attempts.Attempt × alloc.vec.Vec U32) => o.1 = a ∧ o.2.val.length = 1280 ∧
    ∀ j < 256 * k, IsQ o.2.val[j]! (shifted a.y.val (rq v.c) sh.s1.val x 1)[j]!) _ _ _ _ (by simp) ⟨rfl, lo, by simp⟩ ?_ ?_
  · rintro i it it' ⟨a', o⟩ hi e ⟨ea, h1, h2⟩
    obtain rfl : a = a' := ea.symm
    have hi : i.val < 5 := hi
    simp only [sign.Step.response_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_at sh.s1 i (by omega)) fun u eu => ?_
    rw [← getElem!_pos sh.s1.val i.val (by omega)] at eu
    refine spec_bind (Mldsa.multiply_out_spec ch u rc (eu ▸ hs.2.2 _ hi)) fun pr ⟨rp, ep⟩ => ?_
    unfold sign.Step.response_loop0_loop0
    refine spec_bind (index_loop _ (fun k (o : alloc.vec.Vec U32) => o.val.length = 1280 ∧
      ∀ j < 256 * i.val + k, IsQ o.val[j]! (shifted a.y.val (rq v.c) sh.s1.val x 1)[j]!) (fun o : attempts.Attempt × alloc.vec.Vec U32 =>
      o.1 = a ∧ o.2.val.length = 1280 ∧ ∀ j < 256 * (i.val + 1), IsQ o.2.val[j]! (shifted a.y.val (rq v.c) sh.s1.val x 1)[j]!)
      _ _ _ (by simp) ⟨h1, h2⟩ ?_ ?_) ?_
    · rintro j it it' o hj e ⟨h1, h2⟩
      have hj : j.val < 256 := hj
      simp only [sign.Step.response_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      refine spec_bind (vec_at a.y i2 (by omega)) fun y0 ex => spec_bind (Residue.at_spec pr j hj) fun y ey => ?_
      rw [← getElem!_pos a.y.val i2.val (by omega)] at ex
      refine spec_bind (mulQ_spec w y hw (Residue.isQ_self (ey ▸ rp _ hj))) fun z hz => ?_
      refine spec_bind (addQ_spec y0 z (Residue.isQ_self (ex ▸ Residue.red_get hy.2 _)) hz) fun t ht => ?_
      step as ⟨i7, e7⟩
      step as ⟨i8, e8⟩
      step as ⟨old, back, _, hb⟩
      refine ⟨_, rfl, by simp [hb, h1], fun m hm => ?_⟩
      by_cases c' : m = i8.val
      · have e : (shifted a.y.val (rq v.c) sh.s1.val x 1)[m]! = res y0 + x * res y := by
          have e1 : (rq pr)[j.val]! = res y := ey ▸ rq_at pr hj
          have e2 : a.y.val[m]! = y0 := by rw [ex, show i2.val = m by omega]
          rw [shifted_get (by omega), e2, show m / 256 = i.val by omega, show m % 256 = j.val by omega, ← eu, ← ec, ← ep, e1, one_mul]
        rw [e, hb, c']
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (show i8.val < o.val.length by omega)] using ht
      · have := h2 m (by omega)
        rw [hb]
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c')] using this
    · rintro it it' o e h
      simp only [sign.Step.response_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩
    rintro ⟨a', o'⟩ ho'
    exact spec_bind (wipe_array _ (fun _ => ⟨_, rfl⟩) _) fun _ _ => (spec_ok _).2 ⟨_, rfl, ho'⟩
  · rintro it it' ⟨_, o⟩ e ⟨-, h1, h2⟩
    simp only [sign.Step.response_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hold_of (by rw [shifted_length, h1, hy.1]) fun j hj => h2 j (by rw [shifted_length, hy.1] at hj; simpa using hj)⟩

end Refine.Serac.Proof.Sign
