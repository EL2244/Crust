import Refine.Nilas.Proof.Combine
import Refine.Nilas.Proof.Coordinator.Finishes
import Refine.Nilas.Statement.Signs
/-! # Finish where ExpandA does not end, and combine where the challenge is not filled -/
noncomputable section
namespace Refine.Nilas.Signs
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar nilas Refine.Flurry Finset Classical

theorem ball_of_assemble {pk ct σ : Bytes} {Z W}
    (h : Fips204.assemble Fips204.ml65 Fips204.real Refine.Mldsa.used pk ct Z W = some σ) : FullBall ct := by
  unfold Fips204.assemble at h
  rw [FullBall, ← ball_congr _ _ (b := Refine.Mldsa.used) (b' := ⟨256, 0, 0, 0⟩) rfl]
  rcases e : Fips204.sampleInBall Fips204.ml65 Fips204.real Refine.Mldsa.used ct with _ | c
  · simp [e] at h
  · rfl

theorem unended : Unended := by
  intro O set P L grp hG
  refine ⟨fun X x o ops hX hA ho => ?_, fun x k y a zs hb hK hA hkid => ?_⟩
  · have big := usize_big
    have hsmall := hG.small
    have same := ho.same hG
    obtain ⟨-, -, -, -, -, -, -, -, hh, -, -, -, -, -, -, hrho, -⟩ := hG
    obtain ⟨oT, oR, od, ob, oS, oτ, on, kid, ods, lb, hbod, -⟩ := ho
    have hS : x.signers.val.length = P.T := by rw [← nats_length, oS, oT]
    have hP : suite.PK_LEN.val = 1952 := by simp [suite.PK_LEN]
    have hset : suite.SET = .MlDsa65 := by simp [suite.SET]
    unfold coordinator.Opening.finish
    rw [same, bind_tc_ok, if_neg Bool.false_ne_true]
    dsimp only
    rw [← oS]
    apply after_lengths
    · intro e g he hg
      rw [deref_val] at he
      replace he : lengthsOf (nats x.signers.val) (replies ops) 48 = .error g := he
      simp only [residual_eq, spec_ok, he]
      exact ⟨_, rfl, hg⟩
    intro he hl hlen
    rw [deref_val] at he hl
    replace he : lengthsOf (nats x.signers.val) (replies ops) 48 = .ok () := he
    replace hlen : ∀ z ∈ ops.val, z.val.length = 48 := hlen
    simp only [he, lift, bind_tc_ok]
    have ln : x.signers.deref.len.val = P.T := by simp [hS]
    apply spec_bind (turns_spec hX _ x.kid _ (by omega))
    rintro r ⟨lr, hr⟩
    rw [to_slice_val, turn_label, bytes64 x.kid, kid, ans_turn O set P.b, ln] at hr
    apply spec_bind (finish_loop_spec hX set P.b x.signers x.digests x.bodies grp ops r _ _ (by omega)
      (by rw [ods.1, od, oT, ln]) lr (by omega) (by omega) hlen (fun j hj => (hr j (by omega)).1)
      (fun j hj => (hbod j (by omega)).1) (zero_within q (by decide)) _ fun _ => rfl)
    rintro ⟨grp', shares, key, bad⟩ ⟨rfl, l1, h1, w2, h2, h3⟩
    rw [ln, hh, oS] at h1 h2 h3
    rw [ln] at l1
    dsimp only at l1 h1 w2 h2 h3 ⊢
    apply spec_bind (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 suite.PK_LEN rfl)
    rintro v ⟨-, lv⟩
    have lx : (replies ops).length = o.S.length := by simp [hl, hS, oT]
    have got (j : ℕ) (hj : j < P.T) := zip_at o.S (replies ops) (fix 48)
      (fun z => (ans O set P.b (.share (ans O set P.b (.list L)) z.1 z.2) : Dig × Vec 6 Fq)) lx (oT ▸ hj)
    rw [Nilas.Opening.finish, if_neg (by simp [lx])]
    dsimp only
    rw [firstBad_eq _ _ _ (by simp [lx]), oT, firstAt_congr o.S (k := P.T) fun j hj => by
      rw [got j hj, ← ods.at (by omega)], ← h3]
    rcases bad with _ | p
    swap
    · simp only [unless_some, branch_err, bind_tc_ok, residual_eq, spec_ok, Option.map_some]
      exact refuses_blame rfl rfl
    simp only [unless_none, branch_ok, bind_tc_ok, Option.map_none, Array.to_slice_mut, alloc.vec.Vec.deref_mut]
    apply spec_bind (split_key_spec grp'.basis.rho (aOf O).2 key.to_slice v.slice (by simp) (by simpa using w2)
      (by rw [← hP]; exact lv))
    rintro ⟨t0, pk⟩ ⟨hpk, lpk⟩
    rw [hrho] at hpk
    dsimp only at hpk lpk ⊢
    apply spec_bind (Refine.Mldsa.public_expand_spec suite.SET _)
    rintro ex ⟨hex, hex'⟩
    simp only [deref_val, vec_mk_val] at hex hex'
    rcases ex with _ | ex
    · simp only [own_eq, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, rfl, rfl⟩
    refine absurd ?_ hA
    have := (hex.1 rfl).2
    rw [hpk, Fips204.pkDecode, Fips204.part, PK.encode_form, List.drop_zero, List.take_left' (by simp), hset] at this
    exact this
  · have hG' := hG; have hK' := hK; have hA' := hA; have same := hK.same hG
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, gB, -, -, ⟨-, -, z1, z2, bB, -⟩, -⟩ := hG'
    obtain ⟨k1, k2, k3, kS, k5, k6, k7, k8, k9, k10, kp, kx, kl, kb, home⟩ := hK'
    obtain ⟨-, -, ac, -, -, -, aκ, w16, aw, act, -, cv⟩ := hA'
    have sg : signs y.challenge.c = a.c := by rw [ac] at cv ⊢; exact signs_ball cv
    have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    unfold coordinator.Key.combine
    rw [same, bind_tc_ok, if_neg Bool.false_ne_true, array_ne, hkid]
    simp only [ne_eq, not_true_eq_false, decide_false, bind_tc_ok, Bool.false_eq_true, if_false]
    refine after_charge zs hG hK hA _ _ _ (fun he held => ?_) (fun b1 l e g he hf held => ?_) fun b1 l n he hn hl fit' hK2 => ?_
    · simp only [own_eq, bind_tc_ok, spec_ok, he]
      exact ⟨⟨_, rfl, rfl, rfl⟩, held⟩
    · simp only [residual_eq, bind_tc_ok, spec_ok, he]
      exact ⟨⟨_, rfl, hf⟩, held⟩
    rw [he]
    have hm : ((replies zs).map (responseOf grp.row.z_bits.val)).length = k.S.length := by simp [hn]
    dsimp only
    split
    case isFalse c =>
      simp only [if_pos fun h => c (fit'.2 h), own_eq, bind_tc_ok, spec_ok]
      exact ⟨hK2, _, rfl, rfl, rfl⟩
    case isTrue c =>
    simp only [combine_on (aOf O) (boundsOf grp.row) k a _ hm (fit'.1 c) rfl rfl rfl, if_neg (not_not.2 (fit'.1 c))] at hK2 ⊢
    step with combine_loop_spec _ zs z1 z2 hl as ⟨z, zw, zv⟩
    step as ⟨κ, eκ⟩
    have vκ : κ.val = a.kappa.val := by rw [eκ, ← aκ]; simp
    have lκ := a.kappa.isLt
    step with read_spec as ⟨p, ep⟩
    step with read_spec p κ (by simp; omega) as ⟨u, eu⟩
    have pw := within_one.1 (within_iff.1 zw 0 (by decide))
    step with Refine.Mldsa.add_spec u 1#u32 (by rw [eu, ep]; exact pw _ (by omega)) (by decide) as ⟨v, v1, v2⟩
    step as ⟨p2, back, ep2, eb⟩
    have ep2' : p2 = z.val[0]! := by rw [ep2, getElem!_pos]
    step as ⟨p3, ep3⟩
    apply spec_bind (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 suite.SIG_LEN rfl)
    rintro sig ⟨-, hsig⟩
    have hS : suite.SIG_LEN.val = 3309 := by simp [suite.SIG_LEN]
    have ls : sig.slice.val.length = 3309 := by rw [← hS, ← hsig]; rfl
    obtain ⟨uw, uv⟩ := add_unit z a.kappa κ vκ v zw v1 (by rw [v2, eu, ep]; simp)
    have ez : back p3 = z.set 0#usize ((z.val[0]!).set κ v) := by rw [eb, ep3, ep2']
    rw [← ez] at uw uv
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    have s65 := set_65 kx (by rw [kp, encode_length])
    have spec := Refine.Mldsa.assemble_spec x.expanded y.challenge.c_tilde.to_slice (back p3).to_slice y.challenge.w1.to_slice
      sig.slice kx (by rw [s65]; exact allRed_of_within (n := 5) (by simp) (by simpa using uw))
      (by rw [s65]; simp [Refine.Mldsa.par])
    rw [s65] at spec
    have lct : y.challenge.c_tilde.val.length = 48 := y.challenge.c_tilde.property
    have tk : (bytes y.challenge.c_tilde.to_slice.val).take ((Refine.Mldsa.par .MlDsa65).lambda / 4) = a.ct := by
      rw [← act, List.take_of_length_le (by simp [Refine.Mldsa.par, lct])]; simp
    refine spec_bind spec ?_
    rintro ⟨b2, s5⟩ ⟨-, -, h3⟩
    rw [tk] at h3
    show (if b2 = true then _ else _) ⦃ _ ⦄
    split
    · next t => exact absurd (ball_of_assemble (h3 t)) hb
    refine spec_bind (culprit_spec grp _ _ y a zs hG hK2 hA hn hl) fun o ho => ?_
    dsimp only at ho
    rw [← ho]
    rcases o with _ | party
    · exact (spec_ok _).2 ⟨hK2, rfl⟩
    · simp only [blame_eq, bind_tc_ok, spec_ok]
      exact ⟨hK2, _, rfl, rfl, rfl⟩
end Refine.Nilas.Signs
