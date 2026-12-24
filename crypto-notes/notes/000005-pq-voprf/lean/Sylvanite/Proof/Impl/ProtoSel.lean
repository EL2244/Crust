import Meta.Num
import Sylvanite.Proof.Impl.ProtoHash
import Sylvanite.Proof.Impl.ProtoLoop
import Sylvanite.Proof.Impl.SampleSmall
import Sylvanite.Proof.Math.Sample.Shuffle
/-! client.rs: slot sources and multipliers. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Spec.Sample Hash
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

theorem csame_spec (a b : U32) : client.same a b ⦃ r => r.val = if a.val = b.val then 1 else 0 ⦄ := by
  unfold client.same
  step*
  have hx : i.val < 2 ^ 32 := by scalar_tac
  have h0 : i.val = 0 ↔ a.val = b.val := by
    rw [i_post, UScalar.val_xor]; exact Nat.xor_eq_zero_iff
  have h1 : i1.val = i.val := by rw [i1_post]; simp
  have h2 : i2.val = (i1.val + (2 ^ 64 - 1)) % 2 ^ 64 := by
    rw [i2_post]; simp [core.num.U64.wrapping_sub, U64.size, U64.numBits]
  subst r_post
  rw [i3_post, h2, h1, Nat.shiftRight_eq_div_pow]
  split_ifs with c
  · rw [h0.2 c]; norm_num
  · have := mt h0.1 c; omega

theorem cpick_spec (cx : params_ctx.Ctx) {p n : ℕ} (x : Slice (fp.Fp num(limbs)#usize)) (i : U32) (other)
    {f : Fin n → ZMod p} {y : ZMod p} (hx : Fps p x.val f) (hn : n ≤ 2 ^ 31) (ho : Fp.Rep p other y) :
    client.pick cx x i other ⦃ r => Fp.Rep p r (if h : i.val < n then f ⟨i.val, h⟩ else y) ⦄ := by
  unfold client.pick client.pick_loop
  have hl := hx.len
  apply loop.spec_decr_nat (fun z : fp.Fp num(limbs)#usize × Usize => n - z.2.val)
    (fun z => z.2.val ≤ n ∧
      Fp.Rep p z.1 (if h : i.val < n ∧ i.val < z.2.val then f ⟨i.val, h.1⟩ else y))
  · rintro ⟨r, j⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold client.pick_loop.body
    dsimp only
    split
    · have hj : j.val < n := by scalar_tac
      simp only [lift, bind_tc_ok]
      step with csame_spec as ⟨e, he⟩
      have hc : (UScalar.cast .U32 j).val = j.val := by
        simp [UScalar.cast_val_eq]; omega
      rw [hc] at he
      step as ⟨a, ha⟩
      step with fp_select_spec as ⟨r1, hr1⟩
      · rw [he]; split_ifs <;> omega
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hr1, he]
      by_cases c : i.val = j.val
      · rw [if_pos c, if_pos rfl, dif_pos ⟨by omega, by omega⟩, ha]
        simpa only [c] using hx.getAt (i := j.val) (by omega)
      · rw [if_neg c, if_neg (by omega)]
        convert h2 using 2; simp; omega
    · have hj : j.val = n := by scalar_tac
      simp only [WP.spec_ok]
      convert h2 using 2; simp [hj]
  · exact ⟨by simp, by simpa using ho⟩

theorem main_sources_spec (n : Usize) (hn : n.val ≤ 2 ^ 31) :
    client.main_sources n ⦃ r => r.val.map (·.val) = List.range n.val ⦄ := by
  unfold client.main_sources client.main_sources_loop
  apply WP.spec_mono (ppush_loop _ n.val (fun j e => e.val = j) _ ?_ ?_)
  · rintro r ⟨l, h1, h2⟩
    rw [h1]; apply List.ext_getElem <;> simp [h2]
  · intro out j h1 h2
    unfold client.main_sources_loop.body
    have : Usize.max ≥ 2 ^ 32 - 1 := by scalar_tac
    simp at h2
    dsimp only
    rw [if_pos (by scalar_tac)]
    simp only [lift, bind_tc_ok]
    step as ⟨o, ho⟩
    step as ⟨j1, hj1⟩
    exact ⟨_, _, _, rfl, hj1, ho, by simp [UScalar.cast_val_eq]; omega⟩
  · intro out j h
    unfold client.main_sources_loop.body
    dsimp only
    rw [if_neg (by scalar_tac)]

theorem copies_spec (n reps len : Usize) (hn : n.val ≤ 2 ^ 31) (hl : len.val ≤ 2 ^ 31)
    (hr : reps.val ≠ 0) :
    client.copies n reps len ⦃ r => ∃ l : Fin len.val → U32, r.val = List.ofFn l ∧
      ∀ j, (l j).val = ((batchList n.val reps.val len.val j).map Fin.val).getD n.val ⦄ := by
  unfold client.copies client.copies_loop
  apply WP.spec_mono (ppush_loop _ len.val
    (fun j e => e.val = if j / reps.val < n.val then j / reps.val else n.val) _ ?_ ?_)
  · rintro r ⟨l, h1, h2⟩
    refine ⟨l, by simpa using h1, fun j => ?_⟩
    rw [h2, batchList]
    simp only [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hr)]
    split_ifs <;> simp
  · intro out j h1 h2
    unfold client.copies_loop.body
    have : Usize.max ≥ 2 ^ 32 - 1 := by scalar_tac
    simp at h2
    dsimp only
    rw [if_pos (by scalar_tac)]
    step as ⟨c, hc⟩
    split
    · have : c.val < n.val := by scalar_tac
      simp only [lift, bind_tc_ok]
      step as ⟨o, ho⟩
      step as ⟨j1, hj1⟩
      exact ⟨_, _, _, rfl, hj1, ho, by rw [← hc, if_pos this]; simp [UScalar.cast_val_eq]; omega⟩
    · have : ¬ c.val < n.val := by scalar_tac
      simp only [lift, bind_tc_ok]
      step as ⟨o, ho⟩
      step as ⟨j1, hj1⟩
      exact ⟨_, _, _, rfl, hj1, ho, by rw [← hc, if_neg this]; simp [UScalar.cast_val_eq]; omega⟩
  · intro out j h
    unfold client.copies_loop.body
    dsimp only
    rw [if_neg (by scalar_tac)]

theorem push_flipped_spec (b : Slice U64) (out : alloc.vec.Vec U32)
    (hb : ∀ i (h : i < b.val.length), b.val[i].val ≤ 1)
    (hl : out.val.length + b.val.length ≤ 2 ^ 31) :
    client.push_flipped b out ⦃ r =>
      r.val.map (·.val) = out.val.map (·.val) ++ b.val.map fun x => 1 - x.val ⦄ := by
  unfold client.push_flipped client.push_flipped_loop
  apply WP.spec_mono (ppush_loop _ b.val.length (fun j e => e.val = 1 - b.val[j]!.val) _ ?_ ?_)
  · rintro r ⟨l, h1, h2⟩
    rw [h1, List.map_append]; congr 1
    apply List.ext_getElem <;> simp [h2]
    intro i h; simp [h]
  · intro o j h1 h2
    unfold client.push_flipped_loop.body
    have : Usize.max ≥ 2 ^ 32 - 1 := by scalar_tac
    dsimp only
    rw [if_pos (by scalar_tac)]
    step as ⟨x, hx⟩
    have := hb j.val h1
    rw [← hx] at this
    step as ⟨y, hy⟩
    simp only [lift, bind_tc_ok]
    step as ⟨o, ho⟩
    step as ⟨j1, hj1⟩
    exact ⟨_, _, _, rfl, hj1, ho, by
      rw [getElem!_pos b.val _ h1, ← hx]; simp [UScalar.cast_val_eq]; scalar_tac⟩
  · intro out j h
    unfold client.push_flipped_loop.body
    dsimp only
    rw [if_neg (by scalar_tac)]

open Classical in
theorem any_zero_spec (h : Ctx.WF cx C) (x : Slice _) {n : ℕ} {f : Fin n → P.F}
    (hx : Fps P.p x.val f) :
    client.any_zero cx x ⦃ r => r.val = if ∃ j, f j = 0 then 1 else 0 ⦄ := by
  unfold client.any_zero client.any_zero_loop
  have hl := hx.len
  apply loop.spec_decr_nat (fun z : U64 × Usize => n - z.2.val)
    (fun z => z.2.val ≤ n ∧ z.1.val = if ∃ j : Fin n, j.val < z.2.val ∧ f j = 0 then 1 else 0)
  · rintro ⟨r, j⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold client.any_zero_loop.body
    dsimp only
    split
    · have hj : j.val < n := by scalar_tac
      step as ⟨a, ha⟩
      have hr := hx.getAt (i := j.val) (by omega)
      rw [← ha] at hr
      step with fp_is_zero_spec h.fc hr as ⟨e, he⟩
      simp only [lift, bind_tc_ok]
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [UScalar.val_or, h2, he]
      have : (∃ i : Fin n, i.val < j1.val ∧ f i = 0) ↔
          (∃ i : Fin n, i.val < j.val ∧ f i = 0) ∨ f ⟨j.val, hj⟩ = 0 := by
        constructor
        · rintro ⟨i, a1, a2⟩
          by_cases c : i.val = j.val
          · right; rwa [← show i = ⟨j.val, hj⟩ from Fin.ext c]
          · left; exact ⟨i, by omega, a2⟩
        · rintro (⟨i, a1, a2⟩ | a)
          exacts [⟨i, by omega, a2⟩, ⟨_, by simp; omega, a⟩]
      simp only [this]
      by_cases c1 : ∃ i : Fin n, i.val < j.val ∧ f i = 0 <;> by_cases c2 : f ⟨j.val, hj⟩ = 0 <;>
        simp [c1, c2]
    · have hj : j.val = n := by scalar_tac
      simp only [WP.spec_ok]
      simpa [hj] using h2
  · exact ⟨by simp, by simp⟩

theorem vec_slice_val {α} (v : alloc.vec.Vec α) : v.slice.val = v.val := rfl
theorem vec_mk_val {α} (s : Slice α) : (⟨s⟩ : alloc.vec.Vec α).val = s.val := rfl

theorem wordsV_length (l : List U64) : (wordsV l).length = l.length := List.length_map _

theorem take_length {B : ℕ} (s : Strm B) (n : ℕ) : (s.take n).length = n := List.length_ofFn

theorem sources_spec (E : Env) (σ) :
    client.sources E.cx σ ⦃ r =>
      E.SrcRep r.val (E.C.sel (E.C.strm hashFn 0x18 (digestV σ) 0)) ⦄ := by
  have A := E.wf.num
  have hs := A.slots; have hm := A.nMain; have hr := A.reps
  obtain ⟨-, -, -, -, -, -, -, b1, b2⟩ := A.small
  have : Usize.max ≥ 2 ^ 32 - 1 := by scalar_tac
  have hk : tags.X_SLOTS.val = 0x18 := by unfold tags.X_SLOTS; rfl
  unfold client.sources
  step as ⟨n, hn⟩
  have hn : n.val = E.P.nChk := by omega
  step with main_sources_spec as ⟨src, hsrc⟩
  have lsrc : src.val.length = E.P.nMain := by simpa [hm] using congrArg List.length hsrc
  split
  · rename_i c
    have c := A.batch.1 c
    step with copies_spec as ⟨l, v, hv, hl⟩
    step with coins_spec E.wf as ⟨w, hw⟩
    have lw : w.val.length = n.val := by rw [← wordsV_length, hw, take_length]
    have lv : v.val.length = n.val := by simp [hv]
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step with Sample.shuffle_spec as ⟨s2, h1, h2⟩
    · simp [deref_val, vec_slice_val, lw, lv]
    · simp [vec_slice_val, lv]; omega
    apply WP.spec_mono (extend_any_spec _ (fun _ => rfl) _ _ ?_)
    · intro r e
      unfold Env.SrcRep
      rw [e, List.map_append, hsrc, hm]
      congr 1
      simp only [deref_val, vec_mk_val, vec_slice_val] at h2 ⊢
      rw [h2, show (w.val.map (·.bv)) = _ from hw, hv, Sample.shuffle_ofFn, List.map_ofFn, hk]
      simp only [Consts.sel, if_neg c, Sample.shuffle_ofFn]
      generalize n.val = k at hn l hl ⊢
      subst hn
      congr 1; funext j
      simp only [Function.comp, hl]
      rw [hm, hr]
      simp
    · simp only [deref_val, vec_mk_val]; simp [vec_slice_val] at h1; simp [h1, lv, lsrc]; omega
  · rename_i c
    have c : E.C.reps = 0 := by by_contra h; exact c (A.batch.2 h)
    have h1m := A.single c
    step with zeros_spec as ⟨b, lb, hb0⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with coins_spec E.wf as ⟨w, hw⟩
    have lw : w.val.length = i1.val := by rw [← wordsV_length, hw, take_length]
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step with Sample.bits_spec as ⟨s2, h1, h2⟩
    · simp [deref_val, vec_slice_val, lw]; simp at lb; omega
    have h1 : s2.val.length = E.P.nChk := by simp [vec_slice_val] at h1 lb; omega
    have h3 : ∀ i (h : i < s2.val.length), s2.val[i].val =
        bit (E.C.strm hashFn 0x18 (digestV σ) 0 |>.take ((E.P.nChk + 63) / 64)) i := by
      intro j hj
      have := congrArg (·[j]?) h2
      simp only [deref_val] at this
      rw [show (w.val.map (·.bv)) = _ from hw, hk, hi1, hi, hn] at this
      simp at lb
      simpa [bits, hj, vec_slice_val, lb, hn, h1 ▸ hj] using this
    have hb : ∀ c i, bit c i ≤ 1 := fun c i => Bool.toNat_le _
    apply WP.spec_mono (push_flipped_spec _ _ ?_ ?_)
    · intro r e
      unfold Env.SrcRep
      rw [e, hsrc, hm]
      congr 1
      simp only [deref_val, vec_mk_val]
      apply List.ext_getElem (by simp [h1])
      intro j a1 a2
      have hj : j < E.P.nChk := by simpa using a2
      simp only [List.getElem_map, List.getElem_ofFn, Consts.sel, if_pos c]
      rw [h3]
      have := hb (E.C.strm hashFn 0x18 (digestV σ) 0 |>.take ((E.P.nChk + 63) / 64)) j
      simp only [bits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
        Option.map_some, Option.getD_some]
      split_ifs with d
      · simp [d]
      · simp; omega
    · simp only [deref_val, vec_mk_val]; intro j hj; rw [h3]; exact hb _ _
    · simp only [deref_val, vec_mk_val]; simp [h1, lsrc]; omega

/-- A source list that represents a selection has one entry per slot, `nMain + nChk` in all. -/
theorem Env.SrcRep.length {E : Env} {src : List U32} {sel} (h : E.SrcRep src sel) :
    src.length = E.P.nMain + E.P.nChk := by
  simpa using congrArg List.length h

theorem Env.SrcRep.main {E : Env} {src : List U32} {sel} (h : E.SrcRep src sel) (i : Fin E.P.nMain) :
    src[(E.P.main i).val]!.val = i.val := by
  have hl := h.length
  have := congrArg (·[i.val]?) h
  have hi : i.val < src.length := by omega
  simpa [List.getElem?_append_left, hi] using this

theorem Env.SrcRep.chk {E : Env} {src : List U32} {sel} (h : E.SrcRep src sel) (j : Fin E.P.nChk) :
    src[(E.P.chk j).val]!.val = ((sel j).map Fin.val).getD E.P.nMain := by
  have hl := h.length
  have := congrArg (·[E.P.nMain + j.val]?) h
  have hi : E.P.nMain + j.val < src.length := by omega
  simpa [List.getElem?_append_right, hi] using this

/-- The point of slot `j` is the one that `src[j]` names. -/
theorem Env.SrcRep.slotX {E : Env} {src : List U32} {sel} (h : E.SrcRep src sel)
    (x : Fin E.P.nMain → E.P.F) (j : E.P.Slot) : src[j.val]!.val ≤ E.P.nMain ∧ E.S.slotX x sel j =
      if c : src[j.val]!.val < E.P.nMain then some (x ⟨_, c⟩) else none := by
  induction j using Fin.addCases with
  | left i =>
    have := h.main i
    simp only [this, i.2, dif_pos, i.2.le, true_and]
    exact Fin.addCases_left _
  | right j =>
    have := h.chk j
    have e : E.S.slotX x sel (Fin.natAdd E.P.nMain j) = (sel j).map x := Fin.addCases_right _
    erw [e]
    cases hs : sel j with
    | none => simp only [hs] at this; simp only [this]; simp; rfl
    | some i => simp only [hs] at this; simp only [this]; simp; rfl

theorem multipliers_spec (E : Env) (xinv : Slice _) (src : Slice U32) (gamma : Slice _)
    {x : Fin E.P.nMain → E.P.F} {sel} {γ : E.P.Slot → E.P.F}
    (hx : Fps E.P.p xinv.val fun i => (x i)⁻¹) (hs : E.SrcRep src.val sel)
    (hg : Fps E.P.p gamma.val γ) :
    client.multipliers E.cx xinv src gamma ⦃ mu bl =>
      Fps E.P.p mu.val (E.S.muOf (E.S.slotX x sel) γ) ∧
      Fps E.P.p bl.val (E.S.blindOf (E.S.slotX x sel) γ) ⦄ := by
  unfold client.multipliers client.multipliers_loop
  obtain ⟨-, -, -, -, -, -, -, b1, -⟩ := E.wf.num.small
  have : Usize.max ≥ 2 ^ 32 - 1 := by scalar_tac
  have ls := hs.length; have lg := hg.len; have lx := hx.len
  apply loop.spec_decr_nat
    (fun z : alloc.vec.Vec _ × alloc.vec.Vec _ × Usize => src.val.length - z.2.2.val)
    (fun z => z.2.2.val ≤ src.val.length ∧ z.1.val.length = z.2.2.val ∧
      z.2.1.val.length = z.2.2.val ∧
      (∀ (i : E.P.Slot) (h : i.val < z.1.val.length),
        Fp.Rep E.P.p z.1.val[i.val] (E.S.muOf (E.S.slotX x sel) γ i)) ∧
      ∀ (i : E.P.Slot) (h : i.val < z.2.1.val.length),
        Fp.Rep E.P.p z.2.1.val[i.val] (E.S.blindOf (E.S.slotX x sel) γ i))
  · rintro ⟨mu, bl, j⟩ ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    unfold client.multipliers_loop.body
    dsimp only
    split
    · have hj : j.val < E.P.nMain + E.P.nChk := by scalar_tac
      step as ⟨f, hf⟩
      step as ⟨i1, hi1⟩
      step with fp_zero_spec E.wf.fc as ⟨z, hz⟩
      step with cpick_spec E.cx xinv i1 z hx (by omega) hz as ⟨f2, hf2⟩
      have rf := hg.getAt (i := j.val) (by omega)
      rw [← hf] at rf
      step with fp_mul_spec E.wf.fc rf hf2 as ⟨m, hm⟩
      step as ⟨mu1, hmu⟩
      simp only [lift, bind_tc_ok]
      step with csame_spec as ⟨e, he⟩
      have hc : (UScalar.cast .U32 xinv.len).val = E.P.nMain := by
        simp [UScalar.cast_val_eq, lx]; omega
      rw [hc] at he
      step with fp_select_spec as ⟨f3, hf3⟩
      · rw [he]; split_ifs <;> omega
      step as ⟨bl1, hbl⟩
      step as ⟨j1, hj1⟩
      obtain ⟨s1, s2⟩ := hs.slotX x ⟨j.val, hj⟩
      simp only [getElem!_pos src.val j.val (by omega), ← hi1] at s1 s2
      refine ⟨by omega, by simp [hmu]; omega, by simp [hbl]; omega, ?_, ?_, by omega⟩
      · intro i hi
        simp only [hmu] at hi ⊢
        by_cases c : i.val < mu.val.length
        · rw [List.getElem_append_left c]; exact h4 i c
        · obtain rfl : i = ⟨j.val, hj⟩ := Fin.ext (by simp at hi; simp; omega)
          rw [List.getElem_append_right (by omega)]
          simp only [List.getElem_singleton, Suite.muOf, s2]
          by_cases d : i1.val < E.P.nMain
          · simp only [dif_pos d, ← div_eq_mul_inv] at hm ⊢; exact hm
          · simp only [dif_neg d, mul_zero] at hm ⊢; exact hm
      · intro i hi
        simp only [hbl] at hi ⊢
        by_cases c : i.val < bl.val.length
        · rw [List.getElem_append_left c]; exact h5 i c
        · obtain rfl : i = ⟨j.val, hj⟩ := Fin.ext (by simp at hi; simp; omega)
          rw [List.getElem_append_right (by omega)]
          simp only [List.getElem_singleton, Suite.blindOf, s2, hf3, he]
          by_cases d : i1.val < E.P.nMain
          · rw [if_neg (show ¬ i1.val = _ by omega), if_neg (by omega)]
            simp only [dif_pos d, ← div_eq_mul_inv] at hm ⊢; exact hm
          · rw [if_pos (show i1.val = _ by omega), if_pos rfl]
            simp only [dif_neg d]; exact rf
    · have hj : j.val = E.P.nMain + E.P.nChk := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨⟨h2.trans hj, h4⟩, ⟨h3.trans hj, h5⟩⟩
  · exact ⟨by simp, by simp, by simp, by simp, by simp⟩

end Sylvanite.Impl
