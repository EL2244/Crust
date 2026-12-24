import Refine.AllLive.Proof.Group
import Refine.AllLive.Proof.Params
import Refine.AllLive.Proof.Party.Keys
/-! # Signer::reveal, and the refusal of a state of another signer -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open AllLive (Row Record Parcel Share Use Point Signer Committed Session Flagged load commit reveal flag respond
  deal encapsulate H rows)
open Rime (B Key)
open Refine.Mldsa (Poly SignedPoly Red AllUnder AllRed IsMatrix IsPublicOn)
theorem try_ok {T : Type} (v : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : Res T) = ok (.Continue v) := rfl
theorem try_err {T : Type} (e : all_live.Abort) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : Res T) = ok (.Break (.Err e)) := rfl
theorem passed_on {T : Type} (e : all_live.Abort) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame all_live.Abort)
      (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
variable [X : all_live.Ext] {φ : Fns} {O : Oracles}

theorem foreign_claim : ∀ r ∈ rows, ∀ r' ∈ rows, ∀ x a, (links φ O r).signer x a →
    (∀ c a' m, (links φ O r').committed c a' m → ForeignTo a' a → ∀ req ctx msg : Slice U8,
      party.Signer.reveal x c req ctx msg ⦃ res => Refuses res .refused ⦄) ∧
    (∀ v a' m e, (links φ O r').revealed v a' (m, e) → ForeignTo a' a → ∀ sds : Slice U8,
      party.Signer.flag x v sds ⦃ res => Refuses res .refused ⦄) ∧
    (∀ v a' f, (links φ O r').flagged v a' f → ForeignTo a' a → ∀ req : Slice U8,
      party.Signer.respond x v req ⦃ res => Refuses res .refused ⦄) := by
  intro r _ r' _ x a hx
  refine ⟨fun c a' m hc f req ctx msg => ?_, fun v a' m e hv f sds => ?_, fun v a' z hv f req => ?_⟩
  · unfold party.Signer.reveal
    refine spec_bind (owns_spec hx hc.owner) fun y hy => ?_
    rw [hy, if_pos f]; simp only [try_err, passed_on, bind_tc_ok, spec_ok]; exact ⟨_, rfl, rfl⟩
  · unfold party.Signer.flag party.Signer.flag_body
    refine spec_bind (owns_spec hx hv.c.owner) fun y hy => ?_
    rw [hy, if_pos f]; simp only [try_err, passed_on, bind_tc_ok, spec_ok]; exact ⟨_, rfl, rfl⟩
  · unfold party.Signer.respond party.Signer.respond_body
    refine spec_bind (owns_spec hx hv.owner) fun y hy => ?_
    rw [hy, if_pos f]; simp only [try_err, passed_on, bind_tc_ok, spec_ok]; exact ⟨_, rfl, rfl⟩

variable (hX : Computes φ O)
include hX
theorem reveal_claim : ∀ r ∈ rows, ∀ x a c a' m, (links φ O r).signer x a → (links φ O r).committed c a' m →
    ∀ req ctx msg : Slice U8, party.Signer.reveal x c req ctx msg ⦃ res =>
    if Foreign a' a then Refuses res .refused else
    if req.length ≠ revealLen r then Refuses res .malformed else
    let q := revealOf r (bytes req.val)
    if q.1 a.i ≠ m.cm then Refuses res .coordinator else
    if 256 ≤ ctx.length then Refuses res .refused else
    ∃ e, run (κ := φ) O (reveal a m (bytes ctx.val) (bytes msg.val) q.1 q.2) = some e ∧
      Gives res fun y => (links φ O r).revealed y.1 a (m, e) ∧ dig y.1.session = e.ssid ∧ bytes y.2.val = bs m.sd ⦄ := by
  intro r hr x a c a' m hx hc req ctx msg
  have hx : IsSigner φ O x a := hx
  have hc : IsCommitted c a' m := hc
  by_cases f : Foreign a' a
  · simp only [if_pos f]
    exact ((foreign_claim (φ := φ) (O := O) r hr r hr x a hx).1 c a' m hc (foreign_iff.2 f) req ctx msg)
  simp only [if_neg f]
  obtain ⟨rec, hg, ea⟩ := hx.group
  have ⟨_, _, n25⟩ := (tame hr).sizes
  have ⟨_, b11⟩ := (tame hr).bits
  have ⟨_, k805⟩ := (tame hr).K
  have big := usize_big
  have wr : 192 * r.bits * r.K ≤ 192 * 11 * 805 := Nat.mul_le_mul (by omega) k805
  have hi := hx.i
  have := a.i.isLt
  unfold party.Signer.reveal
  refine spec_bind (owns_spec hx hc.owner) fun y hy => ?_
  rw [hy, if_neg (foreign_iff.not.2 f)]
  simp only [try_ok, bind_tc_ok, Std.lift, to_vec_eq, array_full, slice_ne]
  step as ⟨r0, h0⟩
  refine spec_bind (parties_row hg.row) fun n hn => spec_bind (Usize.mul_spec (by rw [hn]; show 64 * _ ≤ _; omega)) fun l1 e1 => ?_
  have e1 : l1.val = 64 * r.N := by rw [e1, hn]; rfl
  step as ⟨y1, r1, t1⟩
  rw [h0, e1, Nat.zero_add, List.drop_zero] at t1
  have len : req.length = req.val.length := rfl
  split_ifs at t1 with c1
  swap
  · have k : req.length ≠ revealLen r := by unfold revealLen; omega
    simp only [if_pos k, t1.1, try_err, passed_on, bind_tc_ok, spec_ok]; exact ⟨_, rfl, rfl⟩
  obtain ⟨⟨ds, rfl, hds⟩, a1⟩ := t1
  simp only [try_ok, bind_tc_ok]
  refine spec_bind (padded_len_spec hg.row hr) fun pl hpl =>
    spec_bind (Usize.mul_spec (by rw [hpl, hg.row.attempts, mul_comm]; omega)) fun l2 e2 => ?_
  have e2 : l2.val = 192 * r.bits * r.K := by rw [e2, hpl, hg.row.attempts, mul_comm]
  step as ⟨y2, r2, t2⟩
  rw [a1, e2] at t2
  split_ifs at t2 with c2
  swap
  · have k : req.length ≠ revealLen r := by unfold revealLen; omega
    simp only [if_pos k, t2.1, try_err, passed_on, bind_tc_ok, spec_ok]; exact ⟨_, rfl, rfl⟩
  obtain ⟨⟨sum, rfl, hsum⟩, a2⟩ := t2
  simp only [try_ok, bind_tc_ok]
  refine spec_bind (reader_done_spec r2 req) fun y3 t3 => ?_
  rw [t3, a2]
  by_cases c3 : req.length ≠ revealLen r
  · rw [if_neg (by unfold revealLen at c3; omega)]
    simp only [if_pos c3, try_err, passed_on, bind_tc_ok, spec_ok]; exact ⟨_, rfl, rfl⟩
  rw [if_pos (by unfold revealLen at c3; omega)]
  simp only [if_neg c3, try_ok, bind_tc_ok]
  have lb : (bytes req.val).length = 64 * r.N + 192 * r.bits * r.K := by rw [bytes_length]; unfold revealLen at c3; omega
  have e_ds : bytes ds.val = each (revealOf r (bytes req.val)).1 := by
    have := each_part (n := r.N) (m := 64) (bytes req.val) 0 (by omega)
    simp only [Nat.zero_add, List.drop_zero] at this
    rw [hds, bytes_take, ← this]; rfl
  have e_sum : bytes sum.val = wrapsBytes r (revealOf r (bytes req.val)).2 := by
    rw [hsum, bytes_take, bytes_drop, ← wrapsBytes_wrapsAt r _ _ (by omega)]; rfl
  generalize revealOf r (bytes req.val) = z at e_ds e_sum ⊢
  have l_ds : ds.val.length = 64 * r.N := by rw [← bytes_length, e_ds, each_length]
  have l_sum : sum.val.length = 192 * r.bits * r.K := by rw [← bytes_length, e_sum, wrapsBytes_length]
  step as ⟨j, hj⟩
  refine spec_bind (Usize.mul_spec (by rw [wide16]; show 64 * _ ≤ _; omega)) fun p hp => ?_
  have hp : p.val = 64 * a.i.val := by rw [hp, wide16]; show 64 * _ = _; omega
  step as ⟨p', hp'⟩
  refine spec_bind (vec_range ⟨ds⟩ p p' (by omega) (by rw [vec_mk_val]; omega)) fun s hs => ?_
  have own : s.val = c.digest.to_slice.val ↔ z.1 a.i = m.cm := by
    have e := part_each z.1 [] a.i
    rw [List.append_nil, ← e_ds] at e
    rw [← bytes_inj, hs, hp', Nat.add_sub_cancel_left, vec_mk_val, hp, bytes_take, bytes_drop, ← bs_part _ _ _ (by rw [bytes_length]; omega),
      e, to_slice_val, ← bs_dig, hc.digest]
    exact List.ofFn_injective.eq_iff
  by_cases c4 : z.1 a.i ≠ m.cm
  · simp only [if_pos c4]; rw [if_pos (by simpa only [own, Bool.not_eq_true', decide_eq_false_iff_not] using c4), spec_ok]; exact ⟨_, rfl, rfl⟩
  simp only [if_neg c4]
  rw [if_neg (by simpa only [own, Bool.not_eq_true', decide_eq_false_iff_not] using c4)]
  refine spec_bind (mu_spec hX hg ctx msg) fun y4 t4 => ?_
  split_ifs at t4 with c5
  · simp only [if_pos c5, t4, try_err, passed_on, bind_tc_ok, spec_ok]; exact ⟨_, rfl, rfl⟩
  obtain ⟨mu, rfl, hmu⟩ := t4
  simp only [if_neg c5, try_ok, bind_tc_ok]
  refine spec_bind (hX.session x.g.gid mu _ _ (by simp only [Slice.length, deref_val, vec_mk_val]; omega)
    (by simp only [Slice.length, deref_val, vec_mk_val]; omega)) fun ss hss => ?_
  rw [spec_ok]
  have id : dig ss = run (κ := φ) O (H (.session a.g.gid (bytes mu.val) z.1 z.2) : AllLive.Code r φ.kem Dig) := by
    rw [dig_first hss, deref_val, deref_val, vec_mk_val, vec_mk_val, e_ds, e_sum, ← bs_dig, hx.gid]; rfl
  refine ⟨⟨bytes mu.val, dig ss, z.1, z.2⟩, ?_, _, rfl, ⟨⟨?_, hc.token, hc.nonces, hc.seed, hc.digest⟩, rfl, rfl, e_ds, e_sum⟩, rfl, ?_⟩
  · unfold reveal
    rw [if_pos ⟨by rw [bytes_length]; exact not_le.1 c5, not_not.1 c4⟩, id, hmu, ea]; rfl
  · have := not_or.1 f
    exact ⟨hc.owner.1.trans (not_not.1 this.1), by rw [hc.owner.2, not_not.1 this.2]⟩
  · rw [vec_mk_val, to_slice_val, ← hc.seed]; exact (bs_fixed c.seed).symm
end AllLive.Tie
