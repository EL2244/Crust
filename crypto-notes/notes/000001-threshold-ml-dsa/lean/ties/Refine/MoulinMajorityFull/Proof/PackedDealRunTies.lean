import Refine.MoulinMajorityFull.Proof.PackedDeal
import Refine.MoulinMajorityFull.Proof.PackedShapeUnits
open MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {t : MoulinMajority.Task G}

omit X in
theorem fpAt_setSlice (l s : List field.Fp) (a y : ℕ) (hy : y < l.length) :
    fpAt (l.setSlice! a s) y = if a ≤ y ∧ y - a < s.length then fpAt s (y - a) else fpAt l y := by
  unfold fpAt
  have hl : y < (l.setSlice! a s).length := by rw [List.length_setSlice!]; exact hy
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl]
  split
  · rename_i h
    rw [List.getElem_setSlice!_middle l s a y ⟨h.1, h.2, hy⟩, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem h.2]
  · rename_i h
    rw [List.getElem_setSlice!_same l s a y ⟨by omega, hy⟩, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hy]

omit X in
theorem fpAt_slice (l : List field.Fp) (a e y : ℕ) (_he : e ≤ l.length) (hy : y < e - a) :
    fpAt (l.slice a e) y = fpAt l (a + y) := by
  unfold fpAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map]
  congr 2
  simp only [List.slice, List.getElem?_take, List.getElem?_drop]
  rw [if_pos (by omega)]

omit X in
theorem mem_setSlice {α : Type} {l s : List α} {a : ℕ} {y : α} (h : y ∈ l.setSlice! a s) : y ∈ l ∨ y ∈ s := by
  simp only [List.setSlice!, List.mem_append] at h
  rcases h with (h | h) | h
  · exact .inl (List.mem_of_mem_take h)
  · exact .inr (List.mem_of_mem_take h)
  · exact .inl (List.mem_of_mem_drop h)

omit X in
theorem mem_slice {α : Type} {l : List α} {a e : ℕ} {y : α} (h : y ∈ l.slice a e) : y ∈ l := by
  simp only [List.slice] at h; exact List.mem_of_mem_drop (List.mem_of_mem_take h)

omit X in
theorem mix_congr {f f' : ℕ → Moulin.Fp} (h : ∀ v < 256, f v = f' v) {p : ℕ} (hp : p < 256) : mix f p = mix f' p := by
  unfold mix; rw [if_pos hp, if_pos hp]
  exact Finset.sum_congr rfl fun v hv => by rw [h v (Finset.mem_range.1 hv)]

theorem ties_spec (ht : Ok t) {x : packed.deal.PackedDeals} (hx : DealsIs x t) (i : Party G) (o : PartyState G)
    (ps kz : Slice field.Fp) (hpsl : t.slots * mixing t ≤ ps.val.length) (hkzl : t.slots * tied t ≤ kz.val.length)
    (hpok : ∀ y ∈ ps.val, FpOk y) (hkok : ∀ y ∈ kz.val, FpOk y)
    (hP : ∀ g < mixing t, ∀ s < t.slots, fpAt ps.val (t.slots * g + s) = (Packed.poly t i o false (slotAt s) g).1)
    (hK : ∀ n < t.slots * tied t, fpAt kz.val n = (Packed.poly t i o true 0 n).1) :
    x.ties ps kz ⦃ r => r.val.length = t.slots * coverDealings t ∧ (∀ y ∈ r.val, FpOk y) ∧
      ∀ g < coverDealings t, ∀ s < t.slots, fpAt r.val (t.slots * g + s) = tie t i o g s ⦄ := by
  have hb := bounds ht
  have hcv := coverings_le ht
  have hmx := mixing_le ht
  have htd := tied_le ht
  have hcov : dealingsN (Packed.width t) (coverCount t) = coverDealings t := by
    rw [dealingsN, if_neg (by omega), coverings_eq t hb.1]; rfl
  have hmc : mixing t + tied t ≤ coverDealings t := by unfold coverDealings; omega
  have hz : FpOk field.Fp.ZERO ∧ fpOf field.Fp.ZERO = 0 := by
    constructor <;> simp [FpOk, fpOf, field.Fp.ZERO]
  have hkk : x.k.val = t.slots := hx.k
  have hkm : x.mixing.val = mixing t := hx.mixing
  have hkt : x.tied.val = tied t := hx.tied
  have bkc : t.slots * coverDealings t ≤ 63 * 2 ^ 21 := Nat.mul_le_mul hb.2.2.2.2.2.1 hcv
  unfold packed.deal.PackedDeals.ties
  step with layout_dealings_spec hx.covers as ⟨i0, hi0⟩
  rw [hcov] at hi0
  step as ⟨i1, hi1⟩
  step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO i1 rfl as ⟨v, ev, hvl⟩
  simp only [secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
  have bkm : t.slots * mixing t ≤ t.slots * coverDealings t := Nat.mul_le_mul_left _ (by omega)
  have bkmt : t.slots * (mixing t + tied t) ≤ t.slots * coverDealings t := Nat.mul_le_mul_left _ hmc
  have hvlen : v.val.length = t.slots * coverDealings t := by rw [ev, List.length_replicate, hi1, hkk, hi0]
  step as ⟨i2, hi2⟩
  step with alloc.vec.Vec.index_mut_RangeTo_spec v ⟨i2⟩ (by simp; rw [hvlen, hi2, hkk, hkm]; exact bkm) as ⟨s, imb, hs1, hs2, hs3⟩
  step as ⟨i3, hi3⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨i3⟩ ps (by simp; rw [hi3, hkk, hkm]; exact hpsl) as ⟨s1, hs11, hs12⟩
  step with core.slice.Slice.copy_from_slice.step_spec field.Fp.Insts.CoreMarkerCopy s s1 (by rw [hs2, hs12, hi2, hi3]) as ⟨s2, hs2e⟩
  subst hs2e
  have hv2 : (imb s2).val = v.val.setSlice! 0 s2.val := hs3 s2
  step as ⟨i4, hi4⟩
  have hkm' : x.k.val * x.mixing.val = t.slots * mixing t := by rw [hkk, hkm]
  have hv2len : (imb s2).val.length = t.slots * coverDealings t := by rw [hv2, List.length_setSlice!, hvlen]
  step with alloc.vec.Vec.index_mut_RangeTo_spec (imb s2) ⟨i4⟩ (by simp; rw [hv2len, hi4, hkm']; exact bkm)
    as ⟨s3, imb1, hs31, hs32, hs33⟩
  have hs2l : s2.val.length = t.slots * mixing t := by
    rw [hs11, List.slice, List.length_take, List.length_drop, hi3, hkm']; omega
  have hs3at : ∀ y < t.slots * mixing t, fpAt s3.val y = fpAt ps.val y := by
    intro y hy
    rw [hs31, fpAt_slice _ 0 _ y (by rw [hv2len, hi4, hkm']; exact bkm) (by rw [hi4, hkm']; omega), Nat.zero_add, hv2,
      fpAt_setSlice _ _ 0 y (by rw [hvlen]; omega), if_pos ⟨Nat.zero_le _, by rw [hs2l]; omega⟩, Nat.sub_zero, hs11,
      fpAt_slice _ 0 _ y (by rw [hi3, hkm']; exact hpsl) (by rw [hi3, hkm']; omega), Nat.zero_add]
  have hvok : ∀ y ∈ v.val, FpOk y := by intro y hy; rw [ev] at hy; rw [List.eq_of_mem_replicate hy]; exact hz.1
  have hs2ok : ∀ y ∈ s2.val, FpOk y := by intro y hy; rw [hs11] at hy; exact hpok y (mem_slice hy)
  have hs3ok : ∀ y ∈ s3.val, FpOk y := by
    intro y hy; rw [hs31, hv2] at hy
    rcases mem_setSlice (mem_slice hy) with h | h
    · exact hvok y h
    · exact hs2ok y h
  have hs3l : s3.val.length = t.slots * mixing t := by
    have := hs32; simp only [Slice.length] at this; rw [this, hi4, hkm']
  have hcdiv : s3.val.length % (ceilDiv 256 x.k.val * x.k.val) = 0 := by
    rw [hs3l, hkk]
    show t.slots * (polysPerUnit t * ceilDiv (11 * t.attempts) (Packed.width t)) % (polysPerUnit t * t.slots) = 0
    rw [show t.slots * (polysPerUnit t * ceilDiv (11 * t.attempts) (Packed.width t)) = polysPerUnit t * t.slots * ceilDiv (11 * t.attempts) (Packed.width t) by ring]
    exact Nat.mul_mod_right _ _
  step with over_256_spec as ⟨f, hf1, hf2⟩
  step with mix_units_spec x.k s3 f (by rw [hkk]; exact hb.2.2.2.2.1) (by rw [hkk]; omega) hcdiv
    (by rw [hs3l]; have := Nat.mul_le_mul hb.2.2.2.2.2.1 hmx; scalar_tac) hs3ok hf1 as ⟨s4, h41, h42, h43⟩
  have hv4 : (imb1 s4).val = (imb s2).val.setSlice! 0 s4.val := hs33 s4
  have hv4len : (imb1 s4).val.length = t.slots * coverDealings t := by rw [hv4, List.length_setSlice!, hv2len]
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  have hi7' : i7.val = t.slots * (mixing t + tied t) := by rw [hi7, hi6, hkk, hkm, hkt]
  have hi5' : i5.val = t.slots * mixing t := by rw [hi5, hkm']
  have h57 : t.slots * mixing t ≤ t.slots * (mixing t + tied t) := Nat.mul_le_mul_left _ (by omega)
  step with alloc.vec.Vec.index_mut_Range_spec (imb1 s4) ⟨i5, i7⟩ (by simp only []; scalar_tac)
    (by simp; rw [hv4len, hi7']; exact bkmt) as ⟨s5, imb2, h51, h52, h53⟩
  step as ⟨i8, hi8⟩
  have hi8' : i8.val = t.slots * tied t := by rw [hi8, hkk, hkt]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨i8⟩ kz (by simp; rw [hi8']; exact hkzl)
    as ⟨s6, h61, h62⟩
  have hs56 : s5.length = s6.length := by
    rw [h52, h62, hi7', hi5', hi8', Nat.mul_add]; omega
  step with core.slice.Slice.copy_from_slice.step_spec field.Fp.Insts.CoreMarkerCopy s5 s6 hs56 as ⟨s7, e7⟩
  subst e7
  have hv6 : (imb2 s7).val = (imb1 s4).val.setSlice! i5.val s7.val := by
    rw [h53]; simp only [alloc.vec.Vec.setSlice!, Slice.setSlice!, alloc.vec.Vec.val, Slice.from_val]
  have hs7l : s7.val.length = t.slots * tied t := by have := h62; simp only [Slice.length] at this; rw [this, hi8']
  have hs4l : s4.val.length = t.slots * mixing t := by rw [h41, hs3l]
  have hs7ok : ∀ y ∈ s7.val, FpOk y := by intro y hy; rw [h61] at hy; exact hkok y (mem_slice hy)
  refine ⟨by rw [hv6, List.length_setSlice!, hv4len], ?_, ?_⟩
  · intro y hy
    rw [hv6] at hy
    rcases mem_setSlice hy with h | h
    · rw [hv4] at h
      rcases mem_setSlice h with h' | h'
      · rw [hv2] at h'
        rcases mem_setSlice h' with h'' | h''
        · exact hvok y h''
        · exact hs2ok y h''
      · exact h42 y h'
    · exact hs7ok y h
  · intro g hg s hs
    have hk0 : 0 < t.slots := by omega
    have hy : t.slots * g + s < t.slots * coverDealings t := by
      have := Nat.mul_le_mul_left t.slots (show g + 1 ≤ coverDealings t by omega); rw [Nat.mul_add, Nat.mul_one] at this; omega
    have hyl : t.slots * g + s < (imb1 s4).val.length := by rw [hv4len]; exact hy
    rw [hv6, fpAt_setSlice _ _ _ _ hyl, hi5', hs7l]
    unfold tie
    by_cases g1 : g < mixing t
    · have hym : t.slots * g + s < t.slots * mixing t := by
        have := Nat.mul_le_mul_left t.slots (show g + 1 ≤ mixing t by omega); rw [Nat.mul_add, Nat.mul_one] at this; omega
      rw [if_neg (by omega), if_pos g1, hv4, fpAt_setSlice _ _ _ _ (by rw [hv2len]; exact hy),
        if_pos ⟨Nat.zero_le _, by rw [hs4l]; omega⟩, Nat.sub_zero]
      have hc0 : 0 < polysPerUnit t := hb.2.2.2.2.2.2.1
      have hcdef : ceilDiv 256 t.slots = polysPerUnit t := rfl
      have hPm : mixing t = polysPerUnit t * ceilDiv (11 * t.attempts) (Packed.width t) := rfl
      have hck : 256 ≤ polysPerUnit t * t.slots := by
        have := Nat.lt_div_mul_add (a := 256 + t.slots - 1) hk0
        show 256 ≤ (256 + t.slots - 1) / t.slots * t.slots
        omega
      obtain ⟨U, hUd⟩ : ∃ U, U = g / polysPerUnit t := ⟨_, rfl⟩
      obtain ⟨r, hrd⟩ : ∃ r, r = g % polysPerUnit t := ⟨_, rfl⟩
      have hg_eq : polysPerUnit t * U + r = g := by rw [hUd, hrd]; exact Nat.div_add_mod g (polysPerUnit t)
      have hr : r < polysPerUnit t := by rw [hrd]; exact Nat.mod_lt _ hc0
      have hU : U < ceilDiv (11 * t.attempts) (Packed.width t) := by
        rw [hUd]; exact Nat.div_lt_of_lt_mul (by rw [← hPm]; exact g1)
      have hup : unitPlace t.slots (polysPerUnit t * t.slots * U + (polysPerUnit t * s + r)) = t.slots * g + s := by
        have := unitPlace_eq (k := t.slots) (u := U) hk0 hs hr; rw [hcdef] at this; rw [this, hg_eq]
      rw [hkk] at h43
      have hUl : U < s3.val.length / (ceilDiv 256 t.slots * t.slots) := by
        rw [hs3l, hcdef, hPm, show t.slots * (polysPerUnit t * ceilDiv (11 * t.attempts) (Packed.width t)) =
          polysPerUnit t * t.slots * ceilDiv (11 * t.attempts) (Packed.width t) by ring, Nat.mul_div_cancel_left _ (by positivity)]
        exact hU
      have hpl : polysPerUnit t * s + r < ceilDiv 256 t.slots * t.slots := by
        rw [hcdef]; have := Nat.mul_le_mul_left (polysPerUnit t) (show s + 1 ≤ t.slots by omega); rw [Nat.mul_add, Nat.mul_one] at this
        omega
      have key := h43 U (polysPerUnit t * s + r) hUl hpl
      rw [hcdef, hup] at key
      rw [key, ← hrd]
      unfold unmix
      by_cases hp : polysPerUnit t * s + r < 256
      · rw [if_pos hp, if_pos hp, hf2, smul_eq_mul]
        refine congrArg _ (mix_congr (fun v hv => ?_) hp)
        have hvc : v / polysPerUnit t < t.slots := Nat.div_lt_of_lt_mul (by omega)
        have hvr : v % polysPerUnit t < polysPerUnit t := Nat.mod_lt _ hc0
        have hu2 := unitPlace_eq (k := t.slots) (u := U) hk0 hvc hvr
        rw [hcdef, Nat.div_add_mod] at hu2
        have hlt : polysPerUnit t * U + v % polysPerUnit t < mixing t := by
          rw [hPm]; have := Nat.mul_le_mul_left (polysPerUnit t) (show U + 1 ≤ ceilDiv (11 * t.attempts) (Packed.width t) by omega)
          rw [Nat.mul_add, Nat.mul_one] at this; omega
        have hyb : t.slots * (polysPerUnit t * U + v % polysPerUnit t) + v / polysPerUnit t < t.slots * mixing t := by
          have := Nat.mul_le_mul_left t.slots (show polysPerUnit t * U + v % polysPerUnit t + 1 ≤ mixing t by omega)
          rw [Nat.mul_add, Nat.mul_one] at this; omega
        rw [hu2, hs3at _ hyb, hP _ hlt _ hvc, show g - r = polysPerUnit t * U by omega]
      · rw [if_neg hp, if_neg hp, hs3at _ hym, hP _ g1 _ hs]
        have e1 : (polysPerUnit t * s + r) / polysPerUnit t = s := by
          rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hc0, Nat.div_eq_of_lt hr, Nat.zero_add]
        have e2 : (polysPerUnit t * s + r) % polysPerUnit t = r := by
          rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
        show _ = (Packed.poly t i o false (slotAt ((polysPerUnit t * s + r) / polysPerUnit t)) (g - r + (polysPerUnit t * s + r) % polysPerUnit t)).1
        rw [e1, e2, show g - r + r = g by omega]
    · by_cases g2 : g < mixing t + tied t
      · have hlo : t.slots * mixing t ≤ t.slots * g := Nat.mul_le_mul_left _ (by omega)
        have hhi : t.slots * g + s < t.slots * (mixing t + tied t) := by
          have := Nat.mul_le_mul_left t.slots (show g + 1 ≤ mixing t + tied t by omega)
          rw [Nat.mul_add, Nat.mul_one] at this; omega
        have he : t.slots * g + s - t.slots * mixing t = t.slots * (g - mixing t) + s := by rw [Nat.mul_sub]; omega
        rw [if_pos ⟨hlo.trans (Nat.le_add_right _ _), by rw [Nat.mul_add] at hhi; omega⟩, if_neg g1, if_pos g2, he, h61,
          fpAt_slice _ 0 _ _ (by rw [hi8']; exact hkzl) (by rw [hi8']; rw [Nat.mul_add] at hhi; rw [← he]; omega), Nat.zero_add,
          hK _ (by rw [← he]; rw [Nat.mul_add] at hhi; omega)]
      · have hge : t.slots * (mixing t + tied t) ≤ t.slots * g := Nat.mul_le_mul_left _ (by omega)
        rw [if_neg (by rw [Nat.mul_add] at hge; omega), if_neg g1, if_neg g2, hv4, fpAt_setSlice _ _ _ _ (by rw [hv2len]; exact hy),
          if_neg (by rw [hs4l]; omega), hv2, fpAt_setSlice _ _ _ _ (by rw [hvlen]; exact hy), if_neg (by rw [hs2l]; omega)]
        have hyi : t.slots * g + s < i1.val := by rw [hi1, hkk, hi0]; exact hy
        unfold fpAt
        rw [ev, List.map_replicate, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hyi]
        exact hz.2
end Refine.MoulinMajorityFull.Packed
