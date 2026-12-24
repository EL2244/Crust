import Refine.RimeEarned.Proof.Session.Pads
import Refine.RimeEarned.Proof.Nonce
import Refine.RimeEarned.Proof.Respond.Tags
/-! # Commit -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {sx : signer.Signer} {a : Signer} {y : process.Process} {p : Process}

namespace Early
theorem token_spec (C : Laws φ) (hs : IsSigner sx a) (fresh : Array U8 48#usize) (stamp : Slice U8) (hl : stamp.length = 80) :
    session.token sx fresh stamp ⦃ tk =>
      bytes tk.val = (φ.block a.own 15 0 (φ.H "token" [a.g.gid, le 2 a.i, bytes fresh.val, bytes stamp.val])).take 64 ⦄ := by
  have := @usize_big
  have g1 : bytes sx.g.gid.val = a.g.gid := hs.group.names.2.1
  unfold session.token
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_spec _ "token" (by decide) (by simp)) fun f ⟨f1, f2⟩ => ?_
  refine spec_bind (part_spec f1 _ (by simp [f2]; omega)) fun f ⟨f1, f3⟩ => ?_
  replace f3 : f.input.length = 72 := by simpa [f2] using f3
  refine spec_bind (word_spec f1 _ (by omega)) fun f ⟨f1, f4⟩ => ?_
  refine spec_bind (part_spec f1 _ (by simp [f3, f4]; omega)) fun f ⟨f1, f5⟩ => ?_
  replace f5 : f.input.length = 138 := by simpa [f3, f4] using f5
  refine spec_bind (part_spec f1 _ (by omega)) fun f ⟨f1, _⟩ => ?_
  refine spec_bind (secret_spec C f1 _) fun l hl => ?_
  step as ⟨block, hb⟩
  refine spec_bind hs.own fun key hkey => ?_
  simp only [full_index_mut, bind_tc_ok]
  refine spec_bind (C.f _ _ _ _ _ (by simp) (by simp)) fun s hs' => ?_
  have ls : s.val.length = 1 := by simpa using congrArg List.length hs'
  have e : (block.from_slice s).val = s.val := Array.from_slice_val _ _ ls
  step as ⟨w, hw⟩
  refine spec_mono (cut_spec _ _ _ (by simp)) fun r hr => ?_
  have e0 : bytes w.val = φ.block a.own 15 0 (φ.H "token" [a.g.gid, le 2 a.i, bytes fresh.val, bytes stamp.val]) := by
    have := congrArg (·[0]?) hs'
    simp only [Head.hash, Array.val_to_slice, g1, hs.party.1, List.nil_append, List.cons_append] at hl
    simp [List.getElem?_eq_getElem (show 0 < s.val.length by omega), hkey, hl, frame.TOKEN] at this
    rw [← this, hw]; simp [e]
  rw [hr, ← e0]; simp [part, bytes_take]

theorem draw_all_spec (C : Laws φ) (h : IsGroup gx g) (tk) : session.draw_all gx tk ⦃ v =>
    match every g.ρ.K (nonce φ g.ρ g.A (bytes tk.val)) with
    | none => v.length ≠ g.ρ.K
    | some z => v.length = g.ρ.K ∧ ∀ j (h : j < v.val.length), IsNonce g.ρ v.val[j] (z j) ⦄ := by
  have := @usize_big
  have eK := h.row.k
  have zK := h.row.sizes.K
  set F := nonce φ g.ρ g.A (bytes tk.val)
  let I (k : ℕ) (s : alloc.vec.Vec nonce.Nonce × Bool) : Prop :=
    if s.2 then s.1.length = k ∧ (∀ j < k, (F j).isSome) ∧ ∀ j (h : j < s.1.val.length), IsNonce g.ρ s.1.val[j] ((F j).getD default)
    else s.1.length < k ∧ ∃ j < k, F j = none
  unfold session.draw_all session.draw_all_loop
  refine index_loop _ I _ _ _ _ (by simp) (by simp [I]) ?_ ?_
  · rintro i it it' ⟨o, good⟩ hi e hI
    unfold nextOf at e
    unfold session.draw_all_loop.body
    simp only [e, bind_tc_ok, lift]
    cases good
    · simp only [I, Bool.false_eq_true, if_false] at hI ⊢
      obtain ⟨h1, j, h2, h3⟩ := hI
      exact (spec_ok _).2 ⟨_, rfl, by simp only [Bool.false_eq_true, if_false]; exact ⟨by omega, j, by omega, h3⟩⟩
    simp only [I, if_true] at hI ⊢
    obtain ⟨h1, h2, h3⟩ := hI
    have ec : (UScalar.cast .U16 i).val = i.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 16; omega)
    refine spec_bind (draw_spec C h tk (UScalar.cast .U16 i)) fun r hr => ?_
    rw [ec] at hr
    change Option.Rel _ r (F i.val) at hr
    generalize eF : F i.val = z at hr
    cases hr with
    | none => exact (spec_ok _).2 ⟨_, rfl, by simp only [Bool.false_eq_true, if_false]; exact ⟨by omega, i.val, by omega, eF⟩⟩
    | some hr =>
      dsimp only
      step as ⟨o', ho⟩
      refine ⟨_, rfl, ?_⟩
      simp only [if_true]
      refine ⟨by simp [ho, ← h1], fun j hj => ?_, fun j hj => ?_⟩
      · by_cases c : j = i.val
        · rw [c, eF]; rfl
        · exact h2 j (by omega)
      · have l1 : o.val.length = i.val := h1
        simp only [ho]
        by_cases c : j < o.val.length
        · rw [List.getElem_append_left c]; exact h3 j c
        · have : j = i.val := by rw [ho] at hj; simp at hj; omega
          subst this
          rw [List.getElem_append_right (by omega), eF]; simpa using hr
  · rintro it it' ⟨o, good⟩ e hI
    unfold nextOf at e
    unfold session.draw_all_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [eK] at hI
    cases good
    · simp only [I, Bool.false_eq_true, if_false] at hI
      obtain ⟨h1, j, h2, h3⟩ := hI
      rw [every, if_neg fun k => by simpa [h3] using k j h2]
      exact h1.ne
    · simp only [I, if_true] at hI
      rw [every, if_pos hI.2.1]
      exact ⟨hI.1, hI.2.2⟩

/-- The draws of Commit, for the seat s and the stamp st. -/
def drawn (φ : Fns) (a : Signer) (s account fresh st b : Bytes) : Except Why (Committed × Bytes) := do
  let ρ := a.g.ρ
  let tk := (φ.block a.own 15 0 (φ.H "token" [a.g.gid, le 2 a.i, fresh, st])).take 64
  let y ← must .nobody (every ρ.K (nonce φ ρ a.g.A tk)); let seeds := φ.H "seeds" [tk] 96
  let (cm, low) ← must .nobody (a.g.low φ a.i (seeds.take 48))
  let (cm', top, fine) ← must .nobody (a.g.high φ a.i (seeds.drop 48))
  pure (⟨⟨ρ, s, a.g.gid, account, cm⟩, cm', tk, seeds, fine, y⟩,
    echo φ b [] ++ cm ++ cm' ++ (List.range ρ.K).flatMap fun j => ρ.encA ((List.range ρ.nP).map fun p =>
      (((y j).k p + nth low (ρ.nP * j + p) + ρ.steps p * top (ρ.nP * j + p)) % (16 * ρ.steps p)).toNat))
theorem commit_step_spec (C : Laws φ) (hs : IsSigner sx a) (seat account fresh) (stamp b : Slice U8) (hl : stamp.length = 80)
    (lb : b.val.length = 73) : session.commit_step sx seat account fresh stamp b ⦃ (Gives (Sends IsCommitted) ·
      (drawn φ a (bytes seat.val) (bytes account.val) (bytes fresh.val) (bytes stamp.val) (bytes b.val))) ⦄ := by
  have := @usize_big
  have hg := hs.group
  have g1 : bytes sx.g.gid.val = a.g.gid := hg.names.2.1
  have g2 := hs.party.1
  have eK := hg.row.k
  have zK := hg.row.sizes.K
  have zl := hg.row.sizes.len
  have zP := hg.row.sizes.nP
  have eS : view.SEED.val = 48 := by simp [view.SEED]
  have eP : view.PAIR.val = 128 := by simp [view.PAIR]
  have hm : a.g.ρ.K * a.g.ρ.lenA ≤ 129 * 2432 := Nat.mul_le_mul zK.2 zl.1
  unfold session.commit_step drawn
  rw [Resp.still_ok hs, bind_tc_ok, branch_ok, bind_tc_ok]
  rw [signer.Signer.group, bind_tc_ok]
  refine spec_bind (row_places_spec hg.row) fun places ep => ?_
  refine spec_bind (token_spec C hs fresh _ hl) fun tk htk => ?_
  refine spec_bind (draw_all_spec C hg tk) fun v hv => ?_
  dsimp only
  rw [← htk]
  generalize every a.g.ρ.K (nonce φ a.g.ρ a.g.A (bytes tk.val)) = o at hv
  cases o with
  | none => rw [if_pos (by simp only [bne_iff_ne]; intro e; apply hv; scalar_tac)]; exact (spec_ok _).2 rfl
  | some z =>
  obtain ⟨v1, v2⟩ := hv
  rw [if_neg (by simp only [bne_iff_ne, not_not]; scalar_tac)]
  simp only [lift, bind_tc_ok, full_index, must_some, ok_bind]
  refine spec_bind (h_spec _ "seeds" (by decide) (by simp)) fun f ⟨f1, f2⟩ => ?_
  refine spec_bind (part_spec f1 _ (by simp [f2]; omega)) fun f ⟨f1, _⟩ => ?_
  refine spec_bind (secret_spec C f1 _) fun seeds hsd => ?_
  simp only [Head.hash, Array.val_to_slice, List.nil_append] at hsd
  change _ = φ.H _ _ 96 at hsd
  step as ⟨s2, e2, l2⟩
  refine spec_bind (low_spec C hg sx.i s2 (by omega)) fun r hr => ?_
  rw [show bytes s2.val = (φ.H "seeds" [bytes tk.val] 96).take 48 by rw [← hsd, e2, eS, ← bytes_take]; simp [List.slice], g2] at hr
  rcases hr.cases with ⟨lo, ⟨cm, P⟩, rfl, e, lo1, lo2⟩ | ⟨w, rfl, e⟩
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, e, err_bind]; exact (spec_ok _).2 rfl
  rw [branch_ok, bind_tc_ok]
  dsimp only
  step as ⟨s3, e3, l3⟩
  refine spec_bind (high_spec C hg sx.i s3 (by simp [eS] at l3; omega)) fun r hr => ?_
  rw [show bytes s3.val = (φ.H "seeds" [bytes tk.val] 96).drop 48 by rw [← hsd, e3, eS, ← bytes_drop]; simp, g2] at hr
  rcases hr.cases with ⟨hi, ⟨cm', T, Q⟩, rfl, e', hi1, hi2, hi3, hi4⟩ | ⟨w, rfl, e'⟩
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, e, e', ok_bind, err_bind]; exact (spec_ok _).2 rfl
  rw [branch_ok, bind_tc_ok]
  simp only [e, e', ok_bind]
  obtain ⟨-, r2, r3⟩ := low_range hg.row.1 (of_must e)
  obtain ⟨-, r5, r6⟩ := high_range hg.row.1 (of_must e')
  dsimp only at lo1 lo2 hi1 hi2 hi3 hi4 r2 r3 r5 r6
  have lp : lo.pads.val.length = a.g.ρ.nP * a.g.ρ.K := by rw [← r2, ← lo2]; simp
  refine spec_bind (coarse_len_spec hg.row) fun i4 f4 => ?_
  step as ⟨i5, f5⟩
  rw [eK, f4] at f5
  step as ⟨i6, f6⟩
  refine spec_bind (reply_spec C b _ i6 (by simp; omega) (by omega)) fun o0 ⟨eo0, lo0⟩ => ?_
  replace lo0 : o0.val.length = 16 := lo0
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o1 eo1 => ?_
  refine spec_bind (extend_spec _ _ (by simp [eo1]; omega)) fun out eo => ?_
  let E (j : ℕ) := a.g.ρ.encA ((List.range a.g.ρ.nP).map fun p =>
    (((z j).k p + nth P (a.g.ρ.nP * j + p) + a.g.ρ.steps p * T (a.g.ρ.nP * j + p)) % (16 * a.g.ρ.steps p)).toNat)
  refine spec_bind (Pₘ := fun o => bytes o.val = bytes out.val ++ (List.range a.g.ρ.K).flatMap E) ?_ fun o ho => ?_
  · unfold session.commit_step_loop
    refine index_loop _ (fun k (s : _ × _ × alloc.vec.Vec U8) => s.1 = lo.pads ∧ s.2.1 = hi.top ∧ s.2.2.val.length ≤ 144 + 2432 * k ∧
      bytes s.2.2.val = bytes out.val ++ (List.range k).flatMap E) _ _ _ _ (by simp) ⟨rfl, rfl, by simp [eo, eo1, lo0], by simp⟩ ?_ ?_
    · rintro j it it' ⟨w, w1, o⟩ hj e ⟨rfl, rfl, a1, a2⟩
      dsimp only at a1 a2
      unfold nextOf at e
      unfold session.commit_step_loop.body
      simp only [e, bind_tc_ok]
      have m1 : a.g.ρ.nP * (j.val + 1) ≤ a.g.ρ.nP * a.g.ρ.K := Nat.mul_le_mul_left _ (by omega)
      have m2 : a.g.ρ.nP * a.g.ρ.K ≤ 2048 * 129 := Nat.mul_le_mul (by omega) zK.2
      have m3 : a.g.ρ.nP / 2 * (j.val + 1) ≤ a.g.ρ.nP / 2 * a.g.ρ.K := Nat.mul_le_mul_left _ (by omega)
      have m4 : 2 * (a.g.ρ.nP / 2 * j.val) = a.g.ρ.nP * j.val := by rw [← Nat.mul_assoc]; congr 1; omega
      rw [Nat.mul_succ] at m1 m3
      have m5 : places.val * j.val = a.g.ρ.nP * j.val := by rw [ep]
      step as ⟨i39, f39⟩
      step as ⟨i40, f40⟩
      have m6 : places.val * i40.val = a.g.ρ.nP * j.val + a.g.ρ.nP := by rw [ep, f40, Nat.mul_succ]
      step as ⟨i42, f42⟩
      rw [m5] at f39; rw [m6] at f42
      step as ⟨pads, p1, p2⟩
      step as ⟨n, en⟩
      step as ⟨i44, f44⟩
      have m7 : i44.val * j.val = a.g.ρ.nP / 2 * j.val := by rw [f44, ep]
      step as ⟨i45, f45⟩
      rw [m7] at f45
      step as ⟨s, s1, s2⟩
      refine spec_bind (put_padded_spec hg.row (en ▸ v2 j.val (by scalar_tac)) pads s o (P := fun p => nth P (a.g.ρ.nP * j.val + p))
        (T := fun p => T (a.g.ρ.nP * j.val + p)) ⟨by omega, fun p hp => ?_⟩ ⟨by omega, fun p hp => ?_⟩ (by scalar_tac)) fun o' ho' => ?_
      · have hp' : p < a.g.ρ.nP := by scalar_tac
        have hq : a.g.ρ.nP * j.val + p < lo.pads.val.length := by omega
        have : pads.val[p] = lo.pads.val[a.g.ρ.nP * j.val + p] := by simp [p1, List.slice, f39]
        have r := r3 (a.g.ρ.nP * j.val + p) (by omega)
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp', ← lo2, nats_get _ hq] at r
        rw [this, nth, ← lo2, nats_get _ hq]
        exact ⟨rfl, by exact_mod_cast r⟩
      · rw [s1, bytes_drop, f45, unpacked_drop, hi3, ← Nat.add_right_cancel_iff.2 m4]
      · refine (spec_ok _).2 ⟨_, rfl, rfl, rfl, ?_, ?_⟩
        · have := congrArg List.length ho'
          simp only [bytes_length, List.length_append] at this
          rw [encA_length hg.row.1 (by simp)] at this
          dsimp only; omega
        · dsimp only; rw [ho', a2, List.range_succ (n := j.val), List.flatMap_append, List.append_assoc, List.flatMap_singleton]
    · rintro it it' ⟨w, w1, o⟩ e ⟨-, -, -, a2⟩
      unfold nextOf at e
      unfold session.commit_step_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, eK ▸ a2⟩
  refine (spec_ok _).2 ⟨⟨⟨hg.row.1, rfl, g1, rfl, lo1⟩, hi1, rfl, hsd, ⟨hi4, r5, r6⟩, v1, v2⟩, ?_⟩
  show bytes o.val = _
  rw [ho, eo, eo1, bytes_append, bytes_append, eo0, empty_bytes, Array.val_to_slice, Array.val_to_slice, lo1, hi1]

theorem commit_spec (C : Laws φ) (hy : IsProcess y p) (account fresh) (b : Slice U8) : session.Process.commit y account fresh b ⦃ r y' =>
    let s := commit φ p (bytes account.val) (bytes fresh.val) (bytes b.val); Gives (Sends IsCommitted) r s.1 ∧ IsProcess y' s.2 ⦄ := by
  unfold session.Process.commit commit
  rw [head_val]
  dsimp only
  rw [bind_tc_ok]
  split
  · next h =>
    rw [need_neg (by simp only [bne_iff_ne] at h; intro k; apply h; simp only [bytes_length] at k; scalar_tac)]
    exact (spec_ok _).2 ⟨rfl, hy⟩
  next h =>
  have lb : b.val.length = 73 := by simp only [bne_iff_ne, not_not] at h; scalar_tac
  rw [need_pos (by simpa using lb), ok_bind, num_head _ (by omega)]
  refine spec_bind (Basics.slice_index b 0#usize (by simpa using (by omega : 0 < b.val.length))) fun w hw => ?_
  have hw : w = b.val[0]! := hw
  have e1 := step_vals.1
  rw [← hw]
  split
  · next h => rw [need_neg fun k => by have := k.1; scalar_tac]; exact (spec_ok _).2 ⟨rfl, hy⟩
  next h2 =>
  simp only [lift, bind_tc_ok]
  step as ⟨z, hz⟩
  have ez : z = true ↔ bytes fresh.val = List.replicate 48 0 := by
    rw [hz, show (List.replicate 48 0 : Bytes) = bytes (List.replicate 48 0#u8) from rfl, bytes_inj]; simp
  split
  · next h => rw [need_neg fun k => k.2 (ez.1 h)]; exact (spec_ok _).2 ⟨rfl, hy⟩
  next h3 =>
  rw [need_pos ⟨by scalar_tac, fun k => h3 (ez.2 k)⟩, ok_bind]
  refine spec_bind (digest_at_spec b 1#usize (by simp [lb])) fun gid hg => ?_
  rw [show part (bytes b.val) 1 64 = bytes gid.val by rw [hg, Basics.bytes_part]; rfl]
  step with stamp_spec hy gid account as ⟨r, y1, hr⟩
  cases ek : p.key (bytes gid.val) with
  | none =>
    rw [ek] at hr
    obtain ⟨rfl, rfl⟩ : r = _ ∧ y1 = _ := hr
    simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨rfl, hy⟩
  | some k =>
  rw [ek] at hr
  rw [must_some, ok_bind]
  by_cases c : bytes account.val ∈ p.accounts
  swap
  · obtain ⟨rfl, rfl⟩ : r = _ ∧ y1 = _ := by simpa [c] using hr
    rw [need_neg c]
    simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨rfl, hy⟩
  obtain ⟨⟨st, rfl, s1, s2⟩, hy1⟩ : (∃ v, r = _ ∧ _) ∧ IsProcess y1 _ := (if_pos c).mp hr
  rw [need_pos c]
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (seat_spec hy1 gid) fun r hr => ?_
  have ek' : Process.key { p with made := (p.made + 1) % 2 ^ 64 } (bytes gid.val) = some k := ek
  rw [ek'] at hr
  rcases hr.cases with ⟨seat, _, rfl, ⟨⟩, es⟩ | ⟨w, rfl, ⟨⟩⟩
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (home_spec hy1 seat gid account) fun r hr => ?_
  rw [ek', must_some, ok_bind, need_pos ⟨es, c⟩] at hr
  rcases hr.cases with ⟨sx, _, rfl, ⟨⟩, hs⟩ | ⟨w, rfl, ⟨⟩⟩
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (commit_step_spec C hs seat account fresh _ b (by simpa using s2) lb) fun r hr => (spec_ok _).2 ⟨?_, hy1⟩
  rw [deref_val, s1, es] at hr
  exact hr
end Early
end Refine.RimeEarned
