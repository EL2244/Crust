import Refine.RimeEarned.Proof.Groups.Run.Start
import Refine.RimeEarned.Proof.Groups.Run.Compare
import Refine.RimeEarned.Proof.Groups.Run.Commit
import Refine.RimeEarned.Proof.Groups.Run.Open
import Refine.RimeEarned.Proof.Groups.Run.Certify
/-! # The claims on a party's run -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
namespace Rn
variable {x : groups.run.KeyGen} {u : Run}
/-- A step, then the next number of the round. -/
theorem next_round {P : groups.run.KeyGen → Run → Prop} {s : Except Why (Run × Bytes)} (hx : x.round.val = u.round) (hr : u.round < 4)
    (hP : ∀ x' y z, P x' y → z.val = u.round + 1 → Stands { x' with round := z } { y with round := u.round + 1 })
    {r x'} (h : Steps P x s r x') {f} (hb : ∀ e, f (.Break (.Err e)) = ok (.Err e))
    (hc : ∀ v, f (.Continue v) = (do let i ← x'.round + 1#u8; ok (.Ok (groups.run.Next.Round { x' with round := i } v)))) :
    (core.result.Result.Insts.CoreOpsTry.branch r >>= f)
      ⦃ (Gives (Follows φ Stands) · ((fun y => .inl ({ y.1 with round := u.round + 1 }, y.2)) <$> s)) ⦄ := by
  rcases cases_of h with ⟨v, y, rfl, rfl, a, b, c⟩ | ⟨e, rfl, rfl⟩
  · rw [branch_ok, bind_tc_ok, hc, c]
    step as ⟨i, hi⟩
    exact ⟨hP x' y.1 i b (by omega), a⟩
  · rw [branch_err, bind_tc_ok, hb]; exact (spec_ok _).2 rfl
/-- On memory that the last round left, the guard holds. -/
theorem guarded_call (h : Guarded x) : groups.run.KeyGen.guarded x = ok true := by
  have : groups.run.KeyGen.guarded x ⦃ r => r = true ⦄ := by
    unfold groups.run.KeyGen.guarded
    refine spec_bind (waiting_call x h.1) fun w hw => ?_
    simp only [whole_index, bind_tc_ok]
    exact spec_mono (same_bytes (arr_bytes hw) (arr_bytes h.2)) fun b hb => hb.2 rfl
  obtain ⟨r, e, rfl⟩ := spec_imp_exists this
  exact e
theorem Late.guarded (h : Late x u) : Guarded x := ⟨by rw [h.share.1]; norm_num, h.guard⟩
theorem reply_call (C : Laws φ) (b : Slice U8) (h : Stands x u)
    (he : u.round = 2 → u.tests (bytes b.val) = .ok () → (u.tossed (bytes b.val)).Ends) :
    groups.run.KeyGen.reply x b ⦃ (Gives (Follows φ Stands) · (u.reply φ (bytes b.val))) ⦄ := by
  obtain ⟨hx, h⟩ := h
  unfold groups.run.KeyGen.reply Run.reply groups.run.KeyGen.step
  rcases h with ⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩
  · have e : x.round = 1#u8 := UScalar.eq_of_val_eq (hx.trans r)
    rw [guarded_call h.guard, bind_tc_ok, if_pos rfl, if_neg (by rw [e]; decide), if_neg (by omega), if_pos r]
    refine spec_bind (Pₘ := fun y => Steps After2 x _ y.1 y.2) (by rw [e]; exact compare_call C h r b) fun ⟨r', x'⟩ g =>
      next_round hx (by omega) (fun x' y z p ez => ⟨ez, .inr (.inl ⟨by dsimp only; omega, ⟨⟨p.desc, p.row, p.party, p.identity, p.hedge, p.held,
        p.dealers, p.own, p.shared⟩, p.run, p.sent, p.listed, p.sid, p.roots, p.sums, p.guard⟩⟩)⟩) g (fun e => leave e) fun _ => rfl
  · have e : x.round = 2#u8 := UScalar.eq_of_val_eq (hx.trans r)
    rw [guarded_call h.guard, bind_tc_ok, if_pos rfl, if_neg (by rw [e]; decide), if_neg (by omega), if_neg (by omega), if_pos r]
    refine spec_bind (Pₘ := fun y => Steps After3 x _ y.1 y.2) (by rw [e]; exact commit_call h r b (he r)) fun ⟨r', x'⟩ g =>
      next_round hx (by omega) (fun x' y z p ez => ⟨ez, .inr (.inr (.inl ⟨by dsimp only; omega, ⟨⟨⟨p.desc, p.row, p.party, p.identity, p.hedge,
        p.held, p.dealers, p.own, p.shared⟩, p.sid, p.salt, p.rho, p.drawn, p.share, p.roots, p.guard⟩, p.mine, p.opening, p.sums, p.ends⟩⟩))⟩)
        g (fun e => leave e) fun _ => rfl
  · have e : x.round = 3#u8 := UScalar.eq_of_val_eq (hx.trans r)
    rw [guarded_call h.toLate.guarded, bind_tc_ok, if_pos rfl, if_neg (by rw [e]; decide), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
    refine spec_bind (Pₘ := fun y => Steps After4 x _ y.1 y.2) (by rw [e]; exact open_call h r b) fun ⟨r', x'⟩ g =>
      next_round hx (by omega) (fun x' y z p ez => ⟨ez, .inr (.inr (.inr ⟨by dsimp only; omega, ⟨⟨⟨p.desc, p.row, p.party, p.identity, p.hedge,
        p.held, p.dealers, p.own, p.shared⟩, p.sid, p.salt, p.rho, p.drawn, p.share, p.roots, p.guard⟩, p.listed⟩⟩))⟩)
        g (fun e => leave e) fun _ => rfl
  · have e : x.round = 4#u8 := UScalar.eq_of_val_eq (hx.trans r)
    rw [guarded_call h.toLate.guarded, bind_tc_ok, if_pos rfl, if_pos e, if_pos r, map_eq_pure_bind]
    exact spec_bind (certify_call C h b) fun _ g => try_gives g (fun e => leave e) fun _ _ p _ => (spec_ok _).2 p
end Rn
omit [rime_earned.Ext] in
theorem runs_all : Runs := fun _ C => ⟨Rn.Stands, Rn.start_call C, fun _ _ b h he => Rn.reply_call C b h he⟩
end Refine.RimeEarned.Groups
