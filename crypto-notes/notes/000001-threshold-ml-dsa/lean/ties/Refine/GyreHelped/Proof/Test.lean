import Refine.GyreHelped.Proof.Assemble
/-! # The coordinator's signature -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open Refine.Mldsa (Poly SignedPoly Red AllRed AllUnder Under rq ri si r2 vq vi v2 centre1 norm1 IsMatrix)
open Fips204.Ntt (ntt intt elt)

variable {P : Setting} {p : key.Public}

/-- The response as integers. -/
def response (psi : Vec 5 Fq) (m : Vec 5 Fq) : Vec 5 ℤ := fun i => (((psi i).val / 8 : ℕ) : ℤ) - 523776 - centred m i
theorem response_spec {x m : Vec 5 Fq} (psi mv : Slice U32) (hpsi : Holds psi.val (ofFn x)) (hm : Holds mv.val (ofFn m)) :
    public_test.response psi mv ⦃ z => IntsAre z.val (response x m) ⦄ := by
  have := usize_big
  have l1 := hpsi.len
  have l2 := hm.len
  have c : ¬ psi.len < mv.len := by scalar_tac
  have y0 : public_test.Y0.val = 523776 := by simp [public_test.Y0]
  have hq := Mldsa.Q_val
  unfold public_test.response public_test.response_loop
  simp only [c, if_false, bind_tc_ok]
  refine spec_mono (push_loop _ (fun k a => ∀ hk, a.val = response x m ⟨k, hk⟩) _ _ rfl ?_ ?_) ?_
  · intro j it it' z hj en hz
    have hj : j.val < 5 * 256 := by rw [← l2]; simpa using hj
    have a1 := hpsi.ofFn_get ⟨j.val, hj⟩
    have a2 := hm.ofFn_get ⟨j.val, hj⟩
    simp only [public_test.response_loop.body, en, bind_tc_ok]
    step with read_slice mv j (by omega) as ⟨u1, h1⟩
    rw [← h1] at a2
    have b2 := a2.lt
    step as ⟨u2, h2⟩
    have e2 : u2.val = u1.val := by rw [h2, hq]; exact Nat.mod_eq_of_lt b2
    step with Mldsa.centre_spec u2 (e2 ▸ b2) as ⟨u3, h3⟩
    have e3 : u3.val = centred m ⟨j.val, hj⟩ := by
      have := (m ⟨j.val, hj⟩).val_lt
      rw [h3, e2, a2, centred, ZMod.valMinAbs_def_pos, modpm]
      simp only [q, Nat.cast_ofNat] at this ⊢
      split_ifs <;> omega
    have b3 := Mldsa.modpm_small _ (e2 ▸ b2 : u2.val < q)
    rw [← h3, q] at b3
    step with wide_i as ⟨u4, h4⟩
    step with read_slice psi j (by omega) as ⟨u5, h5⟩
    rw [← h5] at a1
    have b5 := a1.lt
    rw [q] at b5
    step with wide_u as ⟨u6, h6⟩
    step as ⟨u7, h7⟩
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at h7
    step as ⟨u8, h8⟩
    step as ⟨u9, h9⟩
    step with narrow u9 (by omega) as ⟨u10, h10⟩
    step as ⟨y, hy⟩
    refine ⟨u10, y, fun _ => ?_, hy, rfl⟩
    rw [response, ← e3, ← a1]
    omega
  · intro it it' x e
    simp [public_test.response_loop.body, e]
  · rintro r ⟨h1, h2⟩
    have h0 : mv.len.val = 5 * 256 := by simpa using l2
    exact ints_ofFn (h1.trans h0) fun k => h2 k (by rw [h0]; exact k.isLt) _
theorem response_small (x m : Vec 5 Fq) (i) : (response x m i).natAbs ≤ 4713984 := by
  have := (x i).val_lt
  have := ZMod.natAbs_valMinAbs_le (m i)
  simp only [response, centred, q] at *
  omega
/-- The integer `z` is in range exactly if its residue is. -/
theorem range_iff {z : Vec 5 ℤ} (h : ∀ i, (z i).natAbs ≤ 4713984) : size z < 524288 - 196 ↔ size (centred (modq z)) < 524288 - 196 := by
  refine ⟨fun c => by rwa [centred_modq _ (c.le.trans (by decide))], fun c => ?_⟩
  rw [Nat.lt_iff_le_pred (by decide), size_le_iff] at c ⊢
  refine fun i => ?_
  have a := c i
  have b := h i
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (ZMod.coe_valMinAbs (modq z i))
  simp only [centred, modq, q, Nat.cast_ofNat] at a this
  omega

/-- The last steps of the coordinator: `z`, the challenge, and the signature. -/
theorem signature_spec [Wide] {ct : Bytes} {v : Gyre.Online.View} {m : Vec 5 Fq} (hp : IsPublic p P) (psi mv w1 : Slice U32)
    (c : Array U8 64#usize) (hc : bytes c.val = ct ++ List.replicate 16 0) (hl : ct.length = 48)
    (hw : nats w1.val = ofFn fun k => (v.1 k).val) (hpsi : Holds psi.val (ofFn v.2.1)) (hm : Holds mv.val (ofFn m)) :
    public_test.response psi mv ⦃ z => mldsa.sample.challenge .MlDsa65 c.to_slice ⦃ x =>
      public_test.signature p.stock.a p.t1.to_slice c.to_slice x z.deref w1 ⦃ r =>
        r.map (fun b => bytes b.val) = (P.signature ct v m).toOption ⦄ ⦄ ⦄ := by
  refine spec_mono (response_spec psi mv hpsi hm) fun z hz => ?_
  obtain ⟨lz, gz⟩ := ints_get hz
  obtain ⟨lw, gw⟩ := nats_get hw
  have ec : (bytes c.to_slice.val).take 48 = ct := by rw [to_slice_val, hc, List.take_left' hl]
  refine spec_mono (challenge_row c.to_slice (by simp)) fun x hx => ?_
  rw [ec] at hx
  refine spec_mono (assembles P p p.t1.to_slice c.to_slice x z.deref w1 _ hp hx) fun r hr => hr.trans ?_
  have ez : (fun i : Fin (5 * 256) => z.deref.val[i.val]!.val) = response v.2.1 m := funext fun i => by rw [deref_val, gz]
  have et : (fun i : Fin (6 * 256) => Fin.ofNat 1024 (p.t1.to_slice.val[i.val / 256]!).val[i.val % 256]!.val) = high P.t := by
    have := nats_rows (l := p.t1.val) (v := fun i : Fin (6 * 256) => (p.t1.val[i.val / 256]!).val[i.val % 256]!.val) (by simp)
      fun i j => by
        have := j.isLt
        rw [elt, pair_val, show (256 * i.val + j.val) / 256 = i.val by omega, show (256 * i.val + j.val) % 256 = j.val by omega]
    rw [hp.t1] at this
    funext i
    rw [to_slice_val, ← congrFun (List.ofFn_injective this) i]
    exact Fin.ext (Nat.mod_eq_of_lt (high _ i).isLt)
  have em : modq (response v.2.1 m) = (Gyre.Online.signature P.a.2 P.t ct (sampleInBall (H ct)) v (centred m)).z := funext fun i => by
    simp only [modq, response, Gyre.Online.signature, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
  rw [ez, et, ec]
  simp only [gw, em, Setting.signature, deref_val, lz, lw, to_slice_val]
  have eh : (fun k => decide ((highBits (P.a.2.app (Gyre.Online.signature P.a.2 P.t ct (sampleInBall (H ct)) v (centred m)).z -
      scale (sampleInBall (H ct)) (scaleUp (high P.t))) k).val ≠ (v.1 k).val)) =
      (Gyre.Online.signature P.a.2 P.t ct (sampleInBall (H ct)) v (centred m)).h :=
    funext fun k => by simp only [Gyre.Online.signature, ne_eq, (ZMod.val_injective 16).eq_iff]
  simp only [eh, (ZMod.val_injective 16).eq_iff, range_iff (response_small _ _), em]
  have l1 : 6 ≤ p.t1.val.length := by simp
  have l2 : 48 ≤ c.val.length := by simp
  simp only [l1, l2, true_and]
  rw [apply_ite Except.toOption]
  refine if_ctx_congr (and_congr_right' (and_congr_left' (forall_congr' fun k => by rw [congrFun eh k]))) (fun g => ?_) fun _ => rfl
  rw [← em, centred_modq _ (((range_iff (response_small _ _)).2 (em ▸ g.1)).le.trans (by decide))]
  rfl
end Refine.GyreHelped
