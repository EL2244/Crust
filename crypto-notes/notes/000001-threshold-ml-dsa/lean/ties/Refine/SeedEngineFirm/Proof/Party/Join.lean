import Refine.SeedEngineFirm.Proof.Party.Take
import Refine.SeedEngineFirm.Proof.Desk.Serve
/-! # Firm parties: Join, and the claim on take -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {r : run.Run} {x : Member} {k : keys.Keys}

theorem decode_full {c : ℕ} {b : Bytes} (h : c = 8 * b.length) (l : b.length = (c + 7) / 8) : decode .Bit c b = some (bitsOf c (number b)) := by
  have e : (256 : ℕ) ^ b.length = 2 ^ c := by rw [h, pow_mul]; norm_num
  simp only [decode]
  rw [unpackBits, if_pos ⟨l, e ▸ number_lt b⟩]; rfl

theorem joining_spec (O : Others) (B : Below) (W : Words64) {X : Ext} {aes} (A : Aes X aes) (L : Aligns X) (F : FirmOk x.plan) (R : Acts r x)
    (E : Either k) (fit : x.On k) (ph : x.phase = .Joining) (reply : Slice U8) {a} (g : x.joining aes k (bytes reply.val) = .ok a) :
    run.firm.Run.joining r k reply ⦃ o r' => Took x.phase o r' a ⦄ := by
  obtain ⟨⟨s, es, S⟩, -⟩ := R.firm
  obtain ⟨bt, d0, l1⟩ := R.joining ph
  have Bt := F.batch bt
  have um := umax W
  unfold run.firm.Run.joining
  simp only [Member.joining] at g
  have ls : s.sent.val.length = 1 := by rw [← l1, ← S.logs.2.1, List.length_map]
  simp only [run.firm.Run.sent, state_eq es, bind_tc_ok]
  rw [if_pos (by simp [nums, ls])]
  step as ⟨v, hv⟩
  step as ⟨b, hb⟩
  have e0 : x.sent[0]! = bytes v.val := by simp [← S.logs.2.1, hv, ls]
  split <;> rename_i q
  · rw [if_pos (by simpa [e0, hb, bytes] using q), halts_pure] at g
    subst g
    exact spec_mono (take_root_spec R reply) fun _ h => ⟨h, fun c => absurd (by rw [root_keeps]) c⟩
  rw [if_neg (by simpa [e0, hb, bytes] using q)] at g
  simp only [lift, bind_tc_ok]
  step with take_list_spec B W R (Array.make 1#usize [Ring.K]).to_slice reply ⟨1#usize, by simp, by simp, by simp, by simp⟩ as ⟨ok', r1, h1, R1⟩
  obtain ⟨⟨s1, e1, S1⟩, dd⟩ := R1.firm
  have pn : s1.pending = none := by have := S1.tally; generalize s1.pending = p at this; cases this; rfl
  have h1 : ok' = true ↔ x.Passes [.K] (bytes reply.val) := by simpa using h1
  split <;> rename_i c
  swap
  · rw [if_neg (h1.not.1 c), halts_pure] at g
    subst g
    simp only [state_mut_eq e1, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact .of rfl (by simpa [pn] using R1.turn e1 (ph := .Apart) .none S1.works R.logs.2.2.2.2.2.2.2 S1.logs.2.2 R.logs.2.2.2.2.2.2.1 nofun)
  rw [if_pos (h1.1 c)] at g
  obtain ⟨nd, g⟩ := need_bind.1 g
  obtain rfl := halts_pure.1 g
  obtain ⟨ep, em, -, er, -⟩ := R1.fixed
  dsimp only at ep em er
  rw [ep]
  step with O.draws W X aes A L x.plan k r1.store x.mem .Source r1.rid Bt.draw.1 Bt.draw.2 E.keyed fit.2.2.1 R1.store as ⟨s2, h2⟩
  step with O.draws W X aes A L x.plan k s2 _ .Mask r1.rid Bt.draw.1 Bt.draw.2 E.keyed fit.2.2.1 h2 as ⟨s3, h3⟩
  rw [er] at h3
  generalize Batch.drawn aes x.plan k .Mask x.rid _ = m at *
  refine spec_bind (Pₘ := fun u => Stands x.plan u.1 (if x.plan.link.isSome then linkStart x.plan x.me m else m) ∧
    HoldsLink { r1 with link := u.2 } { x.toParty with link := if x.plan.link.isSome then some (.start x.plan) else x.link }) ?_ ?_
  · by_cases d : x.plan.link.isSome <;> simp only [core.option.Option.is_some, d, if_true, Bool.false_eq_true, if_false]
    · step with O.starts x.plan s3 _ r1.me r1.without ⟨W, F.toFramed, ((link_rules F).1 d).2, h3⟩ (em ▸ nd d) as ⟨l, s4, h4, h5⟩
      exact ⟨em ▸ h5, .some h4, fun z hz => by cases hz; exact ⟨d, by simp [Linked.start], nofun⟩⟩
    · exact (spec_ok _).2 ⟨h3, R1.link⟩
  rintro ⟨s4, lk⟩ ⟨S4, L4⟩
  generalize (if x.plan.link.isSome then linkStart x.plan x.me m else m) = m4 at *
  have jv := (B.commits W).1
  obtain ⟨j32, bit⟩ := me_bit R.remains
  simp only [Std.uncurry_apply_pair, run.firm.Run.state, e1, bind_tc_ok]
  step as ⟨i, hi⟩
  step with secret_spec R1 e1 i as ⟨a, ha⟩
  step with ((B.commits W).2 r1.rid r1.rid r1.me r1.me a.to_slice).2.2.1 as ⟨a1, ha1⟩
  step as ⟨note, hn⟩
  step as ⟨i1, h1', _⟩
  have one : i1.val = 2 ^ x.me := by
    rw [h1', em, Nat.one_shiftLeft, Nat.mod_eq_of_lt]; simpa [U32.size, U32.numBits] using Nat.pow_lt_pow_right (by omega : 1 < 2) j32
  have pos := Nat.two_pow_pos x.me
  step as ⟨i2, h2', _⟩
  refine spec_bind (count_members_spec _) fun n hn' => ?_
  have en : (UScalar.cast .Usize n).val = (listed (preparers x.plan)).idxOf x.me := by
    rw [← Desk.rank_eq j32 bit, U32.cast_Usize_val_eq, hn', UScalar.val_and, h2', one]; rfl
  generalize UScalar.cast .Usize n = rank at *
  have lock : bytes note.val = lockOf x.rid x.me (x.secret (2 ^ 16)) := by
    rw [hn, ha1, er, em, to_slice_val, ha, hi, jv]; rfl
  step with decode_spec W (deg x.plan) .Bit 512#usize note.to_slice okBit (by simp) as ⟨o, ho⟩
  have full := decode_full (c := 512) (b := bytes note.val) (by simp) (by simp)
  rw [to_slice_val, full, lock] at ho
  cases o <;> simp only [Matches, orElse] at ho
  rename_i val
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with (B.reads x.plan).2.2.2.1 as ⟨ls', hl⟩
  have lr : rank.val < (locks x.plan).length := by rw [Bt.locks.1.length_eq, en]; exact List.idxOf_lt_length_of_mem R.bounds.1
  have : rank.val < ls'.val.length := by rwa [← hl, nats_length] at lr
  step as ⟨p, hp⟩
  have hp : p.val = (locks x.plan)[(listed (preparers x.plan)).idxOf x.me]! := by simp [← en, ← hl, hp, nats, this]
  obtain ⟨-, p1, -, -, p2, p3⟩ := Desk.lock_facts F (p := p.val) (by rw [hp, ← en, getElem!_pos (locks x.plan) _ lr]; exact List.getElem_mem _)
  have := S4.handed.1
  step as ⟨_, back, _, eb⟩
  simp only [run.firm.Run.state_mut, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  have S5 := S4.set_handed (p := p.val) (by rw [p2, p3]; exact ho) (a := back val) (by simp [eb])
  obtain ⟨v1, v2, v3, v4, v5, -, v7⟩ := R1.logs
  exact .of trivial ⟨⟨rfl, R1.fixed.2⟩, ⟨R1.view.1, rfl, R1.view.2.2⟩, hp ▸ S5, L4, R1.waiting, R1.tables, R1.panels, ⟨R1.bounds.1, R1.bounds.2.1, nofun⟩,
    R1.unused, R1.names, R1.seals, ⟨⟨_, rfl, ⟨S1.fixed.1, rfl, S1.fixed.2.2⟩, S1.logs, S1.tally, S1.works⟩, dd⟩, R1.crew,
    ⟨v1, v2, v3, v4, v5, fun _ => by show x.sent.length ≤ _; omega, v7⟩, nofun⟩

theorem takesFirm (O : Others) (B : Below) : TakesFirm := by
  intro W X aes A L k r x reply a E F R g
  obtain ⟨⟨s, es, S⟩, -⟩ := R.firm
  have fin {o r1 b} (n : x.stage ≠ .Stopped) (T : Took x.phase o r1 b) : (do
      let u ← run.firm.Run.state r1
      let c ← run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq u.phase x.now
      if c then run.Run.ends r1 o else ok (o, r1)) ⦃ o r' => Matches Done o (if b.2.phase = x.phase then Member.ends b else b).1 ∧
        Acts r' (if b.2.phase = x.phase then Member.ends b else b).2 ⦄ := by
    have Rm : Remains r1 b.2 := by
      have := T.1; unfold Ends at this; split at this; exacts [this.2.remains, this.2, this.elim]
    obtain ⟨⟨u, eu, pu, -⟩, -⟩ := Rm.firm
    simp only [state_eq eu, phaseEq_eq, bind_tc_ok, pu, Member.now, if_neg n, decide_eq_true_eq]
    split <;> rename_i c
    · exact ends_spec T.1
    · refine (spec_ok _).2 ⟨?_, T.2 c⟩
      have := T.1; unfold Ends at this; split at this <;> simp_all [Matches, Done]
  simp only [run.Run.take, es, core.option.Option.is_some, Option.isSome_some, if_true, run.firm.Run.take_firm, phase_eq R, bind_tc_ok,
    phaseEq_eq, phaseNe_eq]
  step with fits_spec W R.remains k as ⟨b, hb⟩
  unfold Member.take at g
  have no (c : ¬ (x.On k ∧ (x.now = .Joining ∨ x.now = .Working))) :
      (ok (.Err .Order, r) : Result (core.result.Result Unit Abort × run.Run)) ⦃ o r' => Matches Done o a.1 ∧ Acts r' a.2 ⦄ := by
    rw [if_neg c, halts_pure] at g
    subst g
    exact (spec_ok _).2 ⟨rfl, R⟩
  split <;> rename_i c
  swap
  · exact no fun d => c (hb.2 d.1)
  have live (n : x.now ≠ .Stopped) : x.stage ≠ .Stopped ∧ x.now = x.phase := by
    unfold Member.now at n ⊢; split <;> simp_all
  by_cases j : x.now = .Joining
  · obtain ⟨n, e⟩ := live (by simp [j])
    rw [if_pos ⟨hb.1 c, .inl j⟩, if_pos j] at g
    obtain ⟨b, g', rfl⟩ := halts_map.1 g
    simp only [j, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, decide_true, if_true, bind_assoc_eq]
    refine spec_bind (joining_spec O B W A L F R E (hb.1 c) (e ▸ j) reply g') fun ⟨o, r1⟩ T => ?_
    simpa only [j, Std.uncurry_apply_pair, phaseEq_eq, bind_tc_ok] using fin n T
  by_cases w : x.now = .Working
  swap
  · simpa [j, w] using no fun d => d.2.elim j w
  obtain ⟨n, e⟩ := live (by simp [w])
  rw [if_pos ⟨hb.1 c, .inr w⟩, if_neg j] at g
  obtain ⟨b, g', rfl⟩ := halts_map.1 g
  simp only [w, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, reduceCtorEq, not_false_eq_true, decide_true, if_true,
    bind_assoc_eq]
  refine spec_bind (taken_spec O B W A F R (e ▸ j) reply g') fun ⟨o, r1⟩ T => ?_
  simpa only [w, Std.uncurry_apply_pair, phaseEq_eq, bind_tc_ok] using fin n T

end Refine.SeedEngineFirm.Proof
