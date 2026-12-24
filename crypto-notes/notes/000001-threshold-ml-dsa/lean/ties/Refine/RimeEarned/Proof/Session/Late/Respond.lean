import Refine.RimeEarned.Proof.Session.Seated
import Refine.RimeEarned.Proof.Session.Late.Asked
import Refine.RimeEarned.Proof.Respond
import Refine.RimeEarned.Proof.Process
/-! # Respond -/
noncomputable section
namespace Refine.RimeEarned.Late
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {sx : signer.Signer} {a : Signer} {y : process.Process} {p : Process}

theorem responses_spec (C : Laws φ) (hy : IsProcess y p) {u d} (b : Slice U8) (hu : IsFlagged u d) (hf : Fit p d.owner) :
    session.responses u y b ⦃ (Gives (fun v z => nats v.1.val = z.1 ∧ Same v.2 z.2.1) · (replies φ p d (bytes b.val))) ⦄ := by
  have big := usize_big
  obtain ⟨hn, ⟨q1, q2⟩, hset, hmir, hvw, hZ, e0, g4⟩ := hu
  unfold session.responses replies
  refine spec_bind (name_fits_spec hy hn step_vals.2.2.2.2.2 b) fun r hr => ?_
  rcases gives_cases hr with ⟨e, rfl, h1⟩ | ⟨sx, a, rfl, h1, hs⟩
  · simp only [late_try_err, bind_tc_ok, late_residual, spec_ok, h1]; rfl
  obtain ⟨eρ, -, ei, -, -, s3, -⟩ := of_fits hy hf h1
  have hρ := hs.group.row
  have Z := hρ.sizes
  have hS := quorum_of hset eρ ei
  have ⟨k1, k2⟩ := Z.K
  have eK := hρ.k
  have hseat := seated_ok hs hset hmir eρ ei
  rw [← eρ] at q1 q2 hZ
  have q1 : u.ready.val.length = a.g.ρ.K := q1
  have q3 (j : ℕ) (h : j < u.ready.val.length) : Option.Rel (IsReady a.g.ρ) u.ready.val[j]! (d.ready j) := by
    rw [getElem!_pos u.ready.val j h]; exact q2 j h
  simp only [late_try_ok, bind_tc_ok, h1, head_val, Resp.still_ok hs, hseat]
  refine spec_bind (late_from b _ (by simpa using s3)) fun s4 e4 => ?_
  refine spec_bind (take_list_spec s4 _ (by omega)) fun r hr => ?_
  rw [e4, bytes_drop, eK] at hr
  show _ ⦃ r => Gives _ r (must .malformed (decode (Rising a.g.ρ.K) (·.flatMap (le 2)) ((bytes b.val).drop 73)) >>= _) ⦄
  rcases gives_cases hr with ⟨e, rfl, h2⟩ | ⟨list, L, rfl, h2, rfl⟩
  · simp only [late_try_err, bind_tc_ok, late_residual, spec_ok]; erw [h2]; rfl
  erw [h2]
  have hL := (of_decode (late_of_must h2)).1
  have ll : list.val.length ≤ 129 := by have := hL.length; rw [nats_length] at this; omega
  simp only [late_try_ok, bind_tc_ok]
  refine spec_bind (flagged_spec (ρ := a.g.ρ) (f := d.ready) _ _ (by rw [deref_val, deref_val, q1]; exact hL.2.2)
    (by rw [deref_val]; exact q3)) fun n hn' => ?_
  rw [deref_val] at hn'
  show _ ⦃ r => Gives _ r (need ((∀ j ∈ nats list.val, (d.ready j).isSome) ∧ d.given + (nats list.val).length ≤ 4) .refused >>= _) ⦄
  split
  · next h =>
    rw [need_neg fun e => by
      rw [List.countP_eq_length.2 e.1, nats_length] at hn'
      simp only [bne_iff_ne] at h; exact h (UScalar.eq_of_val_eq (by simpa using hn'))]
    exact (spec_ok _).2 rfl
  next h =>
  have all : ∀ j ∈ nats list.val, (d.ready j).isSome := by
    simp only [bne_iff_ne, not_not] at h
    refine List.countP_eq_length.1 ?_
    rw [← hn', nats_length, h, vec_len_val]
  have four : params.RESPONSES.val = 4 := by unfold params.RESPONSES; rfl
  step as ⟨i4, h4⟩
  have h4 : i4.val = d.given + list.val.length := by rw [h4, e0, vec_len_val]
  split
  · next h => rw [need_neg fun e => by have := e.2; rw [nats_length] at this; scalar_tac]; exact (spec_ok _).2 rfl
  next h =>
  have l4 : d.given + list.val.length ≤ 4 := by scalar_tac
  rw [need_pos ⟨all, by rwa [nats_length]⟩]
  have hl (j : ℕ) (hj : j ∈ nats list.val) : j < u.ready.val.length ∧ (d.ready j).isSome := ⟨q1 ▸ hL.2.2 j hj, all j hj⟩
  refine spec_bind (picks_spec (ρ := a.g.ρ) (f := d.ready) _ _ (by rw [deref_val]; omega) (by rw [deref_val, deref_val]; exact hl)
    (by rw [deref_val]; exact q3)) fun pk ⟨k3, k4⟩ => ?_
  refine spec_bind (respond_room_spec hρ _ (by rw [vec_len_val]; omega)) fun rm hrm => ?_
  have lb : b.val.length ≤ 73 + 8 := by
    have := (rising_of (by omega) hL (of_decode (late_of_must h2)).2).1
    simp only [List.length_drop, bytes_length, nats_length, show (73#usize).val = 73 from rfl] at this; omega
  refine spec_bind (reply_spec C b _ rm (by simp only [Slice.length, deref_val]; omega) (by omega)) fun o0 ⟨o1, o2⟩ => ?_
  refine spec_bind (put_responses_spec (f := d.ready) (Z := d.Z) C hs _ _ hS hmir u.vw _ (by rw [deref_val]; exact hZ) _
    (by rw [Slice.length, deref_val]; exact ⟨by omega, q2⟩) _
    (by rw [Slice.length, Slice.length, deref_val, deref_val]; exact ⟨by omega, hl⟩) o0 (by omega)) fun ⟨r2, out2⟩ p3 => ?_
  simp only [uncurry_apply_pair] at p3 ⊢
  rw [o1, deref_val, deref_val, k4, deref_val, hset.1, hvw] at p3
  show _ ⦃ r => Gives _ r (must .nobody (a.responses φ d.set d.vw d.Z ((nats list.val).map fun j => (j, (d.ready j).getD default))) >>= _) ⦄
  rcases gives_cases p3 with ⟨e, rfl, h3⟩ | ⟨⟨⟩, z, rfl, h3, hz⟩
  · simp only [late_try_err, bind_tc_ok, late_residual, spec_ok]; rw [h3]; rfl
  rw [h3]
  simp only [late_try_ok, bind_tc_ok]
  exact (spec_ok _).2 ⟨rfl, hz⟩
theorem respond_step_spec (C : Laws φ) (hy : IsProcess y p) {u d} (b : Slice U8) (hu : IsFlagged u d) (hf : Fit p d.owner)
    (hc : p.Covers d.owner.gid d.owner.account (((bytes b.val).length - 73) / 2)) : session.respond_step u y b ⦃ r y' =>
      Gives (Leaves IsFlagged) r (charged p d.owner.account d <$> replies φ p d (bytes b.val)) ∧
        IsProcess y' (d.owner.runs p d.owner.account (charged p d.owner.account d <$> replies φ p d (bytes b.val))).2 ⦄ := by
  have big := usize_big
  unfold session.respond_step Name.runs
  refine spec_bind (responses_spec C hy b hu hf) fun r hr => ?_
  simp only [ne_eq, not_true_eq_false, if_false]
  rcases gives_cases hr with ⟨e, rfl, h1⟩ | ⟨⟨list, out⟩, z, rfl, h1, h2, h3⟩
  · simp only [late_try_err, bind_tc_ok, late_residual, spec_ok, h1]; exact ⟨rfl, hy⟩
  obtain ⟨a, f1, f2, f3, f4, -, f6⟩ := of_replies h1
  obtain ⟨eρ, -, -, ha, ⟨date, hk⟩, -⟩ := of_fits hy hf f1
  obtain ⟨hn, ⟨q1, q2⟩, hset, hmir, hvw, hZ, e0, -⟩ := hu
  have q1 : u.ready.val.length = d.owner.ρ.K := q1
  obtain ⟨-, -, n1, n2, -⟩ := id hn
  dsimp only at h2 h3
  have ll : (alloc.vec.Vec.len list).val = z.1.length := by rw [vec_len_val, ← h2, nats_length]
  simp only [late_try_ok, bind_tc_ok, h1]
  refine spec_bind (charge_spec hy u.name.gid u.name.account (n1 ▸ hk) (n2 ▸ ha) _ (by rwa [n1, n2, ll, f4])) fun y' hy' => ?_
  rw [n1, n2, ll] at hy'
  step as ⟨i2, h4⟩
  refine spec_bind (erase_all u.ready list (by rw [h2, q1, ← eρ]; exact f3.2.2)) fun v ⟨p1, p2⟩ => ?_
  refine (spec_ok _).2 ⟨⟨⟨hn, ⟨p1.trans q1, fun j hj => ?_⟩, hset, hmir, hvw, hZ, by rw [h4, e0, ll]; rfl, f6⟩, h3⟩, ?_⟩
  · show Option.Rel _ v.val[j] (if j ∈ z.1 then none else d.ready j)
    rw [← getElem!_pos v.val j hj, p2, h2]
    split_ifs
    · exact .none
    · rw [getElem!_pos _ j (p1 ▸ hj)]; exact q2 j _
  · show IsProcess y' (p.set _ _ (_ - z.1.length * z.2.2))
    rw [f2]; exact hy'
end Refine.RimeEarned.Late
