import Refine.RangeKeys.Proof.SignerBase
import Refine.Nilas.Proof.Ring
import Refine.Mldsa.Proof.Ntt
import Fips204.Proof.Transform
/-! # The share of the key in its transform, and the share of a response -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open Refine.Nilas (Within Words)
open Refine.Mldsa (rq)
variable {O : Oracles}

/-- The vector whose transform is s. -/
def shareOf (s : List Words) : Vec 5 Fq := fun i => (Fips204.intt (rq s[i.divNat.val]!))[i.modNat]
theorem ofFn_value {n : ℕ} (f : Fin n → Fq) {k : ℕ} (h : k < n) : (List.ofFn f)[k]! = f ⟨k, h⟩ := by simp [h]
theorem product_at (c : Words) (c' : Fin 256 → ℤ) (he : ∀ k : Fin 256, ((c.val[k.val]!).val : Fq) = c' k) (s : List Words)
    {i j : ℕ} (hi : i < 5) (hj : j < 256) : (List.ofFn (scale c' (shareOf s)))[256 * i + j]! =
      (Fips204.intt (Fips204.multiplyNTT (Fips204.ntt (rq c)) (rq s[i]!)))[j] := by
  have e : (⟨256 * i + j, by omega⟩ : Fin (5 * 256)) = finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩) := 
    Fin.ext (by rw [finProdFinEquiv_apply_val]; show 256 * i + j = j + 256 * i; omega)
  rw [ofFn_value _ (by omega), e, ← Fips204.ntt_intt (rq s[i]!), Fips204.intt_multiply]
  simp only [scale, ringMul, shareOf, Refine.Flurry.div_pair, Refine.Flurry.mod_pair, Fips204.ringProduct, Vector.getElem_ofFn, ← he]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [rq]

theorem respond_inner (y : Slice U32) (i : Usize) (p : Words) (hi : i.val < 5) (hy : Red y.val) (hl : y.val.length = 1280)
    (hp : Refine.Mldsa.Red p) : signer.respond_loop0_loop0 ⟨0#usize, 256#usize⟩ y i p ⦃ r => Red r.val ∧ r.val.length = 1280 ∧
      ∀ k, ((r.val[k]!).val : Fq) = (y.val[k]!).val +
        if 256 * i.val ≤ k ∧ k < 256 * i.val + 256 then ((p.val[k - 256 * i.val]!).val : Fq) else 0 ⦄ := by
  have big := usize_big
  unfold signer.respond_loop0_loop0
  refine index_loop _ (fun j (r : Slice U32) => Red r.val ∧ r.val.length = 1280 ∧ ∀ k, ((r.val[k]!).val : Fq) = (y.val[k]!).val +
    if 256 * i.val ≤ k ∧ k < 256 * i.val + j then ((p.val[k - 256 * i.val]!).val : Fq) else 0) _ _ _ _ (by simp)
    ⟨hy, hl, fun k => by rw [if_neg (by simp), add_zero]⟩ ?_ ?_
  · rintro j it it' r hj e ⟨r1, r2, r3⟩
    have hj' : j.val < 256 := hj
    unfold signer.respond_loop0_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ha' : a = r.val[i2.val]! := by rw [ha, getElem!_pos r.val i2.val (by omega)]
    have hb' : b = p.val[j.val]! := by rw [hb, getElem!_pos p.val j.val (by simpa using hj')]
    step with add_q a b (ha' ▸ r1.get _) (hb' ▸ hp _ hj') as ⟨c, c1, c2⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    step as ⟨s, hs⟩
    have hs' : s.val = r.val.set i7.val c := by simp [hs]
    refine ⟨_, rfl, hs' ▸ r1.set _ c1, by simp [hs', r2], fun k => ?_⟩
    rw [hs']
    by_cases ck : k = i7.val
    · rw [ck, getElem!_pos _ _ (by simp; omega), List.getElem_set_self, c2, ha', hb', r3, if_neg (by omega), if_pos (by omega),
        show i7.val = i2.val by omega, show i2.val - 256 * i.val = j.val by omega, add_zero]
    · have : (r.val.set i7.val c)[k]! = r.val[k]! := by
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ck)]
      rw [this, r3]
      exact congrArg _ (if_congr (by omega) rfl rfl)
  · rintro it it' r e h
    unfold signer.respond_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem respond_spec (y : Slice U32) (c : Words) (s : Slice Words) (c' : Fin 256 → ℤ) (hy : Red y.val)
    (hl : y.val.length = 1280) (hc : Within q 1 [c]) (he : ∀ k : Fin 256, ((c.val[k.val]!).val : Fq) = c' k)
    (hs : s.val.length = 5) (hw : Within q 5 s.val) : signer.respond y c s ⦃ r => Red r.val ∧ r.val.length = 1280 ∧
      fq r.val = List.ofFn (vec5 (fq y.val) + scale c' (shareOf s.val)) ⦄ := by
  have hL : nilas.suite.L = 5#usize := by unfold nilas.suite.L; rfl
  unfold signer.respond signer.respond_loop0
  step with Refine.Mldsa.ntt_spec c (Refine.Flurry.within_one.1 hc) as ⟨h, h1, h2⟩
  rw [hL]
  refine index_loop _ (fun i (r : Slice U32) => Red r.val ∧ r.val.length = 1280 ∧ ∀ k, ((r.val[k]!).val : Fq) = (y.val[k]!).val +
    if k < 256 * i then (List.ofFn (scale c' (shareOf s.val)))[k]! else 0) _ _ _ _ (by simp)
    ⟨hy, hl, fun k => by rw [if_neg (by simp), add_zero]⟩ ?_ ?_
  · rintro i it it' r hi e ⟨r1, r2, r3⟩
    have hi' : i.val < 5 := hi
    unfold signer.respond_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    have ha' : a = s.val[i.val]! := by rw [ha, getElem!_pos s.val i.val (by omega)]
    step with Refine.Mldsa.multiply_out_spec h a h1
      (Refine.Flurry.within_one.1 (ha' ▸ Refine.Flurry.within_iff.1 hw _ hi')) as ⟨p, p1, p2⟩
    step with respond_inner r i p hi' r1 r2 p1 as ⟨z, z1, z2, z3⟩
    step
    refine ⟨_, rfl, z1, z2, fun k => ?_⟩
    rw [z3, r3]
    by_cases c1 : k < 256 * i.val
    · rw [if_pos c1, if_neg (by omega), if_pos (by omega), add_zero]
    by_cases c2 : k < 256 * i.val + 256
    · obtain ⟨j, rfl⟩ : ∃ j, k = 256 * i.val + j := ⟨k - 256 * i.val, by omega⟩
      rw [if_neg c1, if_pos (by omega), if_pos (by omega), add_zero, product_at c c' he _ hi' (by omega), ← h2, ← ha', ← p2,
        Nat.add_sub_cancel_left]
      simp only [rq, Vector.getElem_ofFn]
    · rw [if_neg c1, if_neg (by omega), if_neg (by omega), add_zero]
  · rintro it it' r e ⟨r1, r2, r3⟩
    unfold signer.respond_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, r1, r2, list_ext! (by rw [fq_length, r2, List.length_ofFn]) fun k hk => ?_⟩
    have hk' : k < 5 * 256 := by rwa [fq_length, r2] at hk
    rw [fq_get, r3, if_pos (by show k < 256 * 5; omega), ofFn_value _ hk', ofFn_value _ hk', Pi.add_apply, vec5, fq_get]

theorem deref_mut_spec {T : Type} (v : alloc.vec.Vec T) :
    lift v.deref_mut ⦃ s back => s.val = v.val ∧ ∀ t, (back t).val = t.val ⦄ := (spec_ok _).2 ⟨rfl, fun _ => rfl⟩
theorem new_spec [X : Ext] (hX : Runs X O) (s : echo.Session) (plan : A64) (pk : alloc.vec.Vec U8)
    (v : Slice U32) (y : lot.Layout) (ns : alloc.vec.Vec signer.Nonce) (hv : Red v.val) (hl : v.val.length = 1280) :
    signer.Signer.new s plan pk v y ns ⦃ r => r.session = s ∧ r.layout = y ∧ r.nonces = ns ∧ r.share.val.length = 5 ∧
      Within q 5 r.share.val ∧ signerOf r = ⟨sessionOf s, bytes plan.val, bytes pk.val, take 64 (O.h (bytes pk.val)),
        vec5 (fq v.val), layoutOf y, ns.val.map nonceOf, 0⟩ ⦄ := by
  have big := usize_big
  have hL : nilas.suite.L = 5#usize := by unfold nilas.suite.L; rfl
  unfold signer.Signer.new signer.Signer.new_loop
  rw [hL]
  dsimp only
  step as ⟨z, hz⟩
  · obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32
      (Array.repeat 256#usize 0#u32) fun _ _ => rfl)
    exact e
  apply spec_bind (index_loop _ (fun i (r : alloc.vec.Vec Words) => r.val.length = 5 ∧
    ∀ j < i, (r.val[j]!).val = cut v.val (256 * j) 256) (fun r => r.val.length = 5 ∧ ∀ j < 5, (r.val[j]!).val = cut v.val (256 * j) 256)
    _ _ _ (by simp) ⟨by simp [hz], by simp⟩ ?_ ?_)
  · rintro r ⟨r1, r2⟩
    have at' : ∀ j < 5, ∀ k < 256, (r.val[j]!).val[k]! = v.val[256 * j + k]! := fun j hj k hk => by rw [r2 j hj, cut_get _ _ _ _ hk]
    step with deref_mut_spec as ⟨t, back, ht, hb⟩
    step with Refine.Mldsa.vector_ntt_spec t 5#usize ⟨by simp [ht, r1], fun j hj k hk => by
      rw [ht, at' j hj k hk]; exact hv.get _⟩ as ⟨u, u1, u2, u3⟩
    step as ⟨tr, htr⟩
    step as ⟨l, hl'⟩
    refine ⟨by rw [hb, u3.1, ht, r1], by
      rw [hb]; exact Refine.Flurry.within_iff.2 fun j hj => Refine.Flurry.within_one.2 (u1.2 j hj), ?_⟩
    simp only [signerOf, htr, hl', deref_val, hb, Spec.Signer.mk.injEq, true_and, and_true]
    have key (a : Fin 5) (k : Fin 256) : (Fips204.intt (rq u.val[a.val]!))[k] = ((v.val[256 * a.val + k.val]!).val : Fq) := by
      have e : rq u.val[a.val]! = Fips204.ntt (rq t.val[a.val]!) := by
        simpa only [Refine.Mldsa.vq, Vector.getElem_map, Vector.getElem_ofFn] using congrArg (·[a.val]'a.isLt) u2
      simp only [e, Fips204.intt_ntt]
      simp only [rq, Fin.getElem_fin, Vector.getElem_ofFn, ht, at' _ a.isLt _ k.isLt]
    funext i
    exact (key i.divNat i.modNat).trans (by rw [vec5, fq_get, Fin.coe_divNat, Fin.coe_modNat, Nat.div_add_mod])
  · rintro i it it' r hi e ⟨r1, r2⟩
    have hi' : i.val < 5 := hi
    unfold signer.Signer.new_loop.body
    simp only [e, bind_tc_ok]
    step*
    have e3 : (to_slice_mut_back s3).val = cut v.val (256 * i.val) 256 := by
      rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by rw [s3_post]; scalar_tac), s3_post, s2_post, slice_eq_cut,
        i1_post, i3_post, i2_post, Nat.add_sub_cancel_left]
    have e4 : (index_mut_back (to_slice_mut_back s3)).val = r.val.set i.val (to_slice_mut_back s3) := by
      simp [index_mut_back_post]
    refine ⟨_, rfl, by simp [e4, r1], fun j hj => ?_⟩
    rw [e4]
    by_cases c : j = i.val
    · rw [c, getElem!_pos _ _ (by simp; omega), List.getElem_set_self, e3]
    · rw [← r2 j (by omega)]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
  · rintro it it' r e h
    unfold signer.Signer.new_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.RangeKeys
