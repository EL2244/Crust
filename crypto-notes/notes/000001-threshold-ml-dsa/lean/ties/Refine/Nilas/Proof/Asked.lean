import Refine.Nilas.Statement.Party
import Refine.Nilas.Proof.Strings

/-! # What a request asks the application to approve -/

namespace Refine.Nilas
open Aeneas Aeneas.Std Result Common Rust nilas

theorem getD_bytes (x : List U8) (i : ℕ) (h : i < x.length) : ((bytes x).getD i 0).val = x[i].val := bytes_getD h

/-- Six polynomials at b bits take 192 b bytes. -/
theorem packed_six (b : U32) (hb : b.val ≤ 23) : vector.packed_len suite.K b ⦃ r => r.val = 192 * b.val ⦄ := by
  have hK : suite.K.val = 6 := by simp [suite.K]
  have big := usize_big
  unfold vector.packed_len
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have e : j.val = b.val := by rw [hj]; simp
  step as ⟨k, hk⟩
  all_goals (simp only [hi, hK, e] at *; omega)

@[step] theorem message_of_spec (grp : list.Group) (request : Slice U8) (hT : grp.list.t.val ≤ 128)
    (hb : grp.row.w_bits.val ≤ 23) : party.message_of grp request ⦃ res =>
      match revealOf grp.list.t.val grp.row.w_bits.val (bytes request.val), res with
      | some (_, _, _, ctx, M), .Ok (c, m) => bytes c.val = ctx ∧ bytes m.val = M
      | none, .Err k => k = .Malformed
      | _, _ => False ⦄ := by
  have big := usize_big
  unfold party.message_of
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  apply WP.spec_bind (packed_six _ hb)
  intro i2 h2
  step as ⟨a, ha⟩
  have ea : a.val = 32 + 64 * grp.list.t.val + 192 * grp.row.w_bits.val := by omega
  unfold revealOf
  simp only [bytes_length, ← ea]
  split
  · rw [if_neg (by scalar_tac)]; simp
  have hl : a.val < request.val.length := by scalar_tac
  rw [getD_bytes _ _ hl]
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  have e8 : i8.val = request.val[a.val].val := by rw [h8, ← h7]; simp
  have b7 : request.val[a.val].val < 2 ^ 8 := request.val[a.val].hBounds
  split
  · rw [if_neg (by scalar_tac)]; simp
  have hc : request.val[a.val].val ≤ request.val.length - a.val - 1 := by scalar_tac
  rw [if_pos ⟨hl, hc⟩]
  have hm : request.val.length ≤ Usize.max := request.property
  step as ⟨i9, h9⟩
  step as ⟨i10, h10⟩
  step as ⟨i11, h11⟩
  have e11 : i11.val = request.val[a.val].val := by rw [h11, ← h10]; simp
  step as ⟨e, he⟩
  step as ⟨i12, h12⟩
  step as ⟨s, hs, ls⟩
  step as ⟨v, hv⟩
  step as ⟨s1, hs1, ls1⟩
  step as ⟨v1, hv1⟩
  refine ⟨?_, ?_⟩
  · rw [hv, hs, bytes_slice, h12, show e.val - (a.val + 1) = request.val[a.val].val by omega]
  · rw [hv1, hs1, bytes_drop]; congr 1; omega

/-- The terms at the head of a request. -/
theorem decode_head (x : Slice U8) (h : x.val.length + 256 ≤ Usize.max) :
    certificate.Terms.decode x 0#usize ⦃ r => match termsOf (bytes x.val), r with
      | some (τ, e), .Ok (t, e') => terms t = τ ∧ e'.val = e ∧ e ≤ x.val.length
      | none, .Err k => k = .Malformed
      | _, _ => False ⦄ := by
  unfold certificate.Terms.decode termsOf
  simp only [bytes_length]
  split
  · rw [if_neg (by scalar_tac)]; simp
  step as ⟨i2, h2⟩
  split
  · rw [if_neg (by scalar_tac)]; simp
  have ha : 17 ≤ x.val.length := by scalar_tac
  rw [getD_bytes _ _ (show 16 < x.val.length by omega)]
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  have e5 : x.val[16] = i5 := by rw [h5]; simp [h4]
  have e6 : i6.val = i5.val := by rw [h6]; simp
  have b5 : i5.val < 2 ^ 8 := i5.hBounds
  rw [e5]
  clear e5 h5 h6
  step as ⟨e, he⟩
  split
  · rw [if_neg (by scalar_tac)]; simp
  have hx : e.val ≤ x.val.length := by scalar_tac
  have ee : e.val = 17 + i5.val := by scalar_tac
  rw [if_pos ⟨ha, by omega⟩]
  step as ⟨i8, h8⟩
  step as ⟨s, hs, ls⟩
  step as ⟨note, hn⟩
  step as ⟨i9, h9⟩
  step as ⟨i10, h10⟩
  step as ⟨i11, h11⟩
  refine ⟨?_, ee, by omega⟩
  have e8 : i8.val = 17 := by scalar_tac
  have e10 : i10.val = 8 := by scalar_tac
  simp only [terms, h9, h11, hn, hs, bytes_slice, e8, e10, ee]
  simp

@[step] theorem terms_of_spec (request : Slice U8) (h : request.val.length + 256 ≤ Usize.max) :
    party.terms_of request ⦃ res => match termsOf (bytes request.val), res with
      | some (τ, _), .Ok t => terms t = τ
      | none, .Err k => k = .Malformed
      | _, _ => False ⦄ := by
  unfold party.terms_of
  apply WP.spec_bind (decode_head request h)
  intro r hr
  rcases hd : termsOf (bytes request.val) with _ | ⟨τ, e⟩ <;> rcases r with ⟨t, e'⟩ | k <;> simp only [hd] at hr ⊢
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · simp [core.result.Result.Insts.CoreOpsTry.branch, hr.1]

end Refine.Nilas
