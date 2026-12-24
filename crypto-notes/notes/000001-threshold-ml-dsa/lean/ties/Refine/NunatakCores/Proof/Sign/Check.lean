import Refine.NunatakCores.Proof.Sign.CheckPack
import Refine.NunatakCores.Proof.Sign.CheckParts
/-! # Check -/
noncomputable section
namespace Refine.NunatakCores.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Fips204
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Refine.Mldsa (read rq Gives AllRed vq)
variable [X : nunatak_cores.Ext]

omit X in
theorem packed_spec (sh : key.Share) (L : view.Limits) (v : view.View) {block : ℕ} {places : ℕ → List ℕ}
    (hblock : profile.Profile.block sh.group.profile ⦃ r => r.val = block ⦄) (hst : sh.group.profile.stages.val * block = 1536)
    (hk : sh.group.profile.slots.val ≤ 32) (hL : L.slots.val.length = sh.group.profile.slots.val)
    (hruns : ∀ s < sh.group.profile.slots.val, Gathers (L.slots.val[s]!).1 (places s) block) (htop : v.top.val.length ≤ 768) :
    sign.packed sh L v ⦃ r => r.val.length = ∑ s ∈ Finset.range sh.group.profile.slots.val,
        (4 * (sh.group.profile.stages.val * (places s).length) + 255) / 256 ∧
      elsK r.val = (List.range sh.group.profile.slots.val).flatMap fun s =>
        bar ((List.range (4 * sh.group.profile.stages.val)).flatMap fun b => (places s).map (b * block + ·))
          fun i => (((number (bytes v.top.val)).testBit i).toNat : K) ⦄ := by
  unfold sign.packed
  have big := @usize_big
  have core := core_val
  have hs : sh.group.profile.stages.val ≤ 1536 := by
    rcases Nat.eq_zero_or_pos block with c | c
    · rw [c] at hst; omega
    · exact (Nat.le_mul_of_pos_right _ c).trans hst.le
  step as ⟨i, ei⟩
  step as ⟨n, en⟩
  step as ⟨top, ht⟩
  refine spec_bind (top_words v.top top htop (by rw [ht, show n.val = 96 by omega])) ?_
  rintro top1 ⟨t1, t2⟩
  have t2 : (fun i => ((bit top1.val i).toNat : K)) = fun i => (((number (bytes v.top.val)).testBit i).toNat : K) :=
    funext fun i => by rw [t2]
  unfold sign.packed_loop1
  refine index_loop _ (fun s r => r.val.length ≤ 24 * s ∧ r.val.length = ∑ s ∈ Finset.range s,
        (4 * (sh.group.profile.stages.val * (places s).length) + 255) / 256 ∧
      elsK r.val = (List.range s).flatMap fun s =>
        bar ((List.range (4 * sh.group.profile.stages.val)).flatMap fun b => (places s).map (b * block + ·))
          fun i => (((number (bytes v.top.val)).testBit i).toNat : K)) _ _ _ _ (by simp) ⟨by simp, by simp, by simp [elsK]⟩ ?_ ?_
  · rintro s it it' r hi e ⟨h1, h2, h3⟩
    simp only [sign.packed_loop1.body, e, bind_tc_ok]
    step as ⟨runs, mask, hp⟩
    have hr := hruns s.val hi
    rw [getElem!_pos _ _ (by omega), ← hp] at hr
    dsimp only at hr ⊢
    step as ⟨blocks, eb⟩
    refine spec_bind hblock fun bl ebl => ?_
    subst ebl
    refine spec_bind (pack_slot_spec _ runs blocks bl r (by simpa using t1) (by rw [eb, mul_assoc, hst]; rfl) hr (by omega)) fun w hw => ?_
    rw [deref_val, t2, eb] at hw
    have len := congrArg List.length hw
    rw [List.length_append, Gaps.elsK_length, Gaps.elsK_length, bar, List.length_map, List.length_range] at len
    have up := upTo_length (places s.val) bl.val (4 * sh.group.profile.stages.val)
    rw [upTo, mul_assoc] at up
    rw [up] at len
    have m : sh.group.profile.stages.val * (places s.val).length ≤ sh.group.profile.stages.val * bl.val := Nat.mul_le_mul_left _ hr.short
    refine (spec_ok _).2 ⟨_, rfl, by omega, by rw [Finset.sum_range_succ, ← h2, len], ?_⟩
    rw [hw, h3, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  · rintro it it' r e ⟨-, h⟩
    simp only [sign.packed_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, h⟩

omit X in
theorem wipeF (x : fq.F) : zeroize.Zeroize.Blanket.zeroize fq.F.Insts.ZeroizeDefaultIsZeroes x ⦃ _ => True ⦄ := by
  show fq.F.Insts.CoreDefaultDefault.default ⦃ _ => True ⦄
  simp [fq.F.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default, core.default.DefaultU32.default]
omit X in
theorem wipeK (x : k.K) : zeroize.Zeroize.Blanket.zeroize k.K.Insts.ZeroizeDefaultIsZeroes x ⦃ _ => True ⦄ :=
  spec_mono defaultK_spec fun _ _ => trivial

theorem check_raw (_W : Words64) (sh : key.Share) (L : view.Limits) (v : view.View) (own sums : fq.F × k.K) {block : ℕ}
    {places : ℕ → List ℕ} {slotF : Vector Rq 5 → Vector Rq 6 → ℕ → F}
    (hslot : ∀ (a b : Slice Mldsa.Poly) (s : Usize), AllRed a.val 5 → AllRed b.val 6 → s.val < 256 →
      key.slot a b s ⦃ r => IsF r (slotF (vq a.val 5) (vq b.val 6) s.val) ⦄)
    (hblock : profile.Profile.block sh.group.profile ⦃ r => r.val = block ⦄) (hst : sh.group.profile.stages.val * block = 1536)
    (hk : sh.group.profile.slots.val ≤ 32) (hL : L.slots.val.length = sh.group.profile.slots.val)
    (hruns : ∀ s < sh.group.profile.slots.val, Gathers (L.slots.val[s]!).1 (places s) block)
    (hpsi : AllRed v.psi.val 5) (hlow : AllRed v.low.val 6) (htop : v.top.val.length ≤ 768)
    (htag : sh.tag.val.length = 256 ∧ RedF sh.tag.val)
    (hbit : sh.bit_tag.val.length = ∑ s ∈ Finset.range sh.group.profile.slots.val,
      (4 * (sh.group.profile.stages.val * (places s).length) + 255) / 256)
    (h1 : Red own.1.val) (h2 : Red sums.1.val) :
    sign.check sh L v own sums ⦃ r => r = true ↔
      elF own.1 + elF sums.1 = dot (elsF sh.tag.val) ((List.range 256).map (slotF ((vq v.psi.val 5).map ntt) ((vq v.low.val 6).map ntt))) ∧
      elK own.2 + elK sums.2 = dot (elsK sh.bit_tag.val) ((List.range sh.group.profile.slots.val).flatMap fun s =>
        bar ((List.range (4 * sh.group.profile.stages.val)).flatMap fun b => (places s).map (b * block + ·))
          fun i => (((number (bytes v.top.val)).testBit i).toNat : K)) ⦄ := by
  unfold sign.check
  refine spec_bind (opened_spec v hslot hpsi hlow) ?_
  rintro sent ⟨s1, s2, s3⟩
  refine spec_bind (packed_spec sh L v hblock hst hk hL hruns htop) ?_
  rintro bits ⟨b1, b2⟩
  rw [← s3, ← b2]
  obtain ⟨f, a⟩ := own
  obtain ⟨f1, a1⟩ := sums
  dsimp only at h1 h2 ⊢
  refine spec_bind (plusF_spec f f1 h1 h2) fun f2 e2 => ?_
  refine spec_bind (dotF_spec _ _ (by rw [deref_val]; exact htag.2) (by rw [deref_val]; exact s2)
    (by rw [deref_val, deref_val, s1, htag.1])) fun f3 e3 => ?_
  refine spec_bind (minusF_spec f2 f3 e2.1 e3.1) fun x ex => ?_
  refine spec_bind (plusK_spec a a1) fun k2 ek2 => ?_
  refine spec_bind (dotK_spec _ _ (by rw [deref_val, deref_val, b1, hbit])) fun k3 ek3 => ?_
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

end Refine.NunatakCores.Proof.Sign
