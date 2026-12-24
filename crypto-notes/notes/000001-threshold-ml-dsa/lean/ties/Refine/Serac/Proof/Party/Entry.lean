import Refine.Serac.Proof.Party.Next
import Refine.Serac.Proof.Party.Reply
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.party (Party Approval Running)
open serac.profile (Profile)
open Refine.NunatakCores (block deg keyBytes Ident Stand out dropList need)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.NunatakCores (vec_get vec_get_mut rule_ok)
set_option linter.unusedSectionVars false
variable [X : serac.Ext] [G : Given]
omit X G in
theorem in_turn_spec (P : Party) (A : Approval) (i : Usize) (c : Bool) {a : pool.Open} (ha : P.pool.attempts.val[i.val]? = some a) :
    Party.in_turn P A i c ⦃ r => (r = true ↔ ∃ f ∈ a.flight, f.message = A.message ∧ f.waits = c) ⦄ := by
  unfold Party.in_turn
  simp only [vec_get _ _ ha, bind_tc_ok, array_eq, view.Limits.holds, rule.ONCE]
  cases a.flight with
  | none => simp
  | some f =>
    dsimp only
    split
    · split
      · simp_all
      · refine spec_bind (rule_ok _ (by decide) (by decide)) fun _ _ => ?_
        simp_all
    · simp_all

/-- The same for a whole entry, whose head has ten bytes. -/
def Took (P : Party) (out : Bytes) (len : ℕ) (o : Signing.Outcome) (r : core.result.Result Usize Abort) (P' : Party) (out' : Bytes) : Prop :=
  ∃ x, Did P out (len - 10) o x P' out' ∧ counted r = x.map (10 + ·) ∧ ∀ n, x = .ok n → 10 ≤ len

omit X G in
theorem Did.ok_le {P out cap o n P' out'} (h : Did P out cap o (.ok n) P' out') : n ≤ cap := by
  obtain ⟨-, -, -, h⟩ := h
  split at h
  · cases h.1; exact h.2.1
  · cases h

/-- After a step, the attempt is closed or keeps its new flight. -/
theorem afterStep_spec (W : Words64) {Q : Party} (h : FitParty Q) (i : Usize) {a : pool.Open} (ha : Q.pool.attempts.val[i.val]? = some a)
    (g : pool.Flight) (last : Usize) (hl : last.val = lastStep Q.share.group.profile) {σ : Signing.State}
    (e : if g.sent.val = lastStep Q.share.group.profile then σ = Signing.close (stateOf Q false) i.val
      else FitFlight Q.share.group.profile a.signers.val g ∧ σ = Signing.fly (stateOf Q false) i.val (flying g)) :
    (if g.sent = last then pool.Pool.close Q.pool i else ok { Q.pool with attempts := Q.pool.attempts.set i { a with flight := some g } }) ⦃ pl =>
      FitParty { Q with pool := pl } ∧ σ = ⟨memory flying pl, Q.used.2.val, false⟩ ⦄ := by
  split
  · rw [if_pos (by scalar_tac)] at e
    subst e
    exact spec_mono (h.close W i (List.getElem?_eq_some_iff.1 ha).1) fun pl ⟨e1, e2⟩ => ⟨e2, by rw [e1]; rfl⟩
  · rw [if_neg (by scalar_tac)] at e
    obtain ⟨f, rfl⟩ := e
    exact (spec_ok _).2 ⟨h.refly ha _ (by rintro _ ⟨⟩; exact f), by rw [memory_refly flying ha]; rfl⟩

theorem partyEntry_spec (W : Words64) {P : Party} (h : FitParty P) (A : Approval) {secrets} (hd : DrawsSecrets P secrets) (b : Slice U8)
    (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 57) (hu : P.used.2.val + 1 < 2 ^ 64) {o : Signing.Outcome}
    (e : Signing.entry P A secrets (stateOf P false) (bytes b.val) = some o) :
    Party.entry P A b out ⦃ r P' out' => Took P (bytes out.val) b.val.length o r P' (bytes out'.val) ⦄ := by
  have hE : party.ENTRY.val = 10 := by simp [party.ENTRY]
  have h3 : party.CLOSE.val = 3 := by simp [party.CLOSE]
  have h0 : party.START.val = 0 := by simp [party.START]
  have h1 : party.REPLY.val = 1 := by simp [party.REPLY]
  have hb := b.property
  unfold Party.entry
  unfold Signing.entry at e
  dsimp only at e ⊢
  split
  · rw [if_pos (.inl (by rw [bytes_length]; scalar_tac))] at e
    cases e
    exact (spec_ok _).2 ⟨_, Did.refuse h _ _ _ _, rfl, by simp⟩
  have l10 : 10 ≤ b.val.length := by scalar_tac
  have k0 : ((bytes b.val).getD 0 0).val = (b.val[0]'(by omega)).val := bytes_getD (by omega)
  have k9 : ((bytes b.val).getD 9 0).val = (b.val[9]'(by omega)).val := bytes_getD (by omega)
  rw [k0, k9] at e
  have i0 : Slice.index_usize b 0#usize = .ok (b.val[0]'(by omega)) :=
    NunatakCores.Pool.slice_index_eq b 0#usize (by simpa using (by omega : 0 < b.val.length))
  have i9 : Slice.index_usize b 9#usize = .ok (b.val[9]'(by omega)) :=
    NunatakCores.Pool.slice_index_eq b 9#usize (by simpa using (by omega : 9 < b.val.length))
  generalize b.val[0]'(by omega) = kind at *
  generalize b.val[9]'(by omega) = k at *
  obtain ⟨s, es, hs, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨1#usize, 9#usize⟩ b (by decide) (by simpa using (by omega : 9 ≤ b.val.length)))
  obtain ⟨rest, er, hr, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨party.ENTRY⟩ b (by scalar_tac))
  have hs' : bytes s.val = ((bytes b.val).drop 1).take 8 := by rw [hs, ← bytes_drop, ← bytes_take]; rfl
  have hr' : bytes rest.val = (bytes b.val).drop 10 := by rw [hr, ← bytes_drop]; simp only [hE]
  have lr : rest.val.length = b.val.length - 10 := by rw [hr]; simp [hE]
  simp only [i0, i9, lift, bind_tc_ok, core.slice.index.Slice.index, es, er]
  split
  · rw [if_pos (.inr (by scalar_tac))] at e
    cases e
    exact (spec_ok _).2 ⟨_, Did.refuse h _ _ _ _, rfl, by simp⟩
  rw [if_neg (by rw [bytes_length]; scalar_tac), ← hs', ← hr'] at e
  refine spec_bind (((G.pools W _ flying P.pool P.limits).2.2.1 s (UScalar.cast .Usize k)).2.2 (by rw [hs]; simp [List.slice])) fun c hc => ?_
  rw [show (UScalar.cast .Usize k).val = k.val by scalar_tac] at hc
  have hm : (stateOf P false).mem = memory flying P.pool := rfl
  rw [hm, ← hc] at e
  cases c with
  | none =>
    simp only [Option.map_none, Option.bind_none, Option.some.injEq] at e ⊢
    subst e
    split
    · rw [if_pos (by scalar_tac)]
      exact (spec_ok _).2 ⟨.ok 0, did_ok (pl := P.pool) h rfl (Nat.zero_le _) (by simp) (by simp), by simp [counted, hE, Except.map], fun _ _ => l10⟩
    · rw [if_neg (by scalar_tac)]
      exact (spec_ok _).2 ⟨_, Did.refuse h _ _ _ _, rfl, by simp⟩
  | some i =>
    have hi : i.val < P.pool.attempts.val.length := by
      rw [← memory_length flying]
      exact (List.findIdx?_eq_some_iff_getElem.1 hc.symm).1
    obtain ⟨a, ha⟩ : ∃ a, P.pool.attempts.val[i.val]? = some a := ⟨_, List.getElem?_eq_getElem hi⟩
    simp only [Option.map_some, Option.bind_some, memory_at flying ha] at e ⊢
    split
    · rw [if_pos (by scalar_tac)] at e
      cases e
      exact spec_bind (h.close W i hi) fun pl ⟨e1, e2⟩ => (spec_ok _).2
        ⟨.ok 0, did_ok e2 (by rw [e1]; rfl) (Nat.zero_le _) (by simp) (by simp), by simp [counted, hE, Except.map], fun _ _ => l10⟩
    rw [if_neg (by scalar_tac)] at e
    simp only [vec_get _ _ ha, bind_tc_ok]
    have sa : (openedOf flying a).signers = a.signers.val := rfl
    split
    · rw [if_pos (by rw [sa]; scalar_tac)] at e
      cases e
      exact (spec_ok _).2 ⟨_, Did.refuse h _ _ _ _, rfl, by simp⟩
    rw [if_neg (by rw [sa]; scalar_tac)] at e
    split
    · rw [if_pos (by scalar_tac)] at e
      cases e
      refine spec_bind (partyStart_spec W h A i out ha ho (b.val.length - 10)) ?_
      rintro ⟨r | r, P', out'⟩ d <;> simp only [uncurry_apply_pair, NunatakCores.tryBranch, bind_tc_ok, NunatakCores.residual, core.convert.FromSame.from]
      · exact (spec_ok _).2 ⟨_, d, by simp [counted, uncounted, hE, Except.map], fun _ _ => l10⟩
      · exact (spec_ok _).2 ⟨_, d, rfl, by simp [uncounted]⟩
    rw [if_neg (by scalar_tac)] at e
    refine spec_bind (in_turn_spec P A i _ ha) fun t ht' => ?_
    have kk : kind = party.REPLY ↔ kind.val = 1 := ⟨fun x => x ▸ h1, fun x => UScalar.eq_of_val_eq (x.trans h1.symm)⟩
    split
    swap
    · have : (openedOf flying a).flight.filter (fun f => f.message = bytes A.message.val ∧ (f.waits ↔ kind.val = 1)) = none := by
        have n := mt ht'.2 ‹_›
        cases hf : a.flight with
        | none => simp [openedOf, hf]
        | some f =>
          simp only [openedOf, hf, Option.map_some, Option.filter_eq_none_iff, Option.some.injEq, forall_eq', decide_eq_true_eq, flying,
            NunatakCores.arr_inj]
          rintro ⟨m1, m2⟩
          exact n ⟨f, hf, m1, by rw [Bool.eq_iff_iff, m2, decide_eq_true_iff, kk]⟩
      rw [this] at e
      cases e
      exact (spec_ok _).2 ⟨_, Did.refuse h _ _ _ _, rfl, by simp⟩
    obtain ⟨f, hf, m1, m2⟩ := ht'.1 ‹_›
    have : (openedOf flying a).flight.filter (fun f => f.message = bytes A.message.val ∧ (f.waits ↔ kind.val = 1)) = some (flying f) := by
      simp [openedOf, Option.mem_def.1 hf, flying, m1, m2, kk]
    rw [this] at e
    dsimp only at e
    split
    · rw [if_pos (kk.1 ‹_›)] at e
      cases e
      refine spec_bind (partyReply_spec W h i rest (bytes out.val) ha hf) ?_
      rintro ⟨r | r, P'⟩ d <;> simp only [uncurry_apply_pair, NunatakCores.tryBranch, bind_tc_ok, NunatakCores.residual, core.convert.FromSame.from]
      · have := d.ok_le
        refine spec_bind (Usize.add_spec (by scalar_tac)) fun j hj => (spec_ok _).2 ⟨_, lr ▸ d, ?_, fun _ _ => l10⟩
        simp [counted, Except.map, hj, hE]
      · exact (spec_ok _).2 ⟨_, lr ▸ d, rfl, by simp [counted]⟩
    rw [if_neg (mt kk.2 ‹_›)] at e
    simp only [vec_get_mut _ _ ha, bind_tc_ok, uncurry_apply_pair, core.option.Option.take, Option.mem_def.1 hf]
    refine spec_bind (advance_spec W h hd i rest out ha hf ho hu e) ?_
    rintro ⟨r, Q, g, out'⟩ ⟨⟨q1, q2⟩, q3, q4, q5⟩
    have sh : Q.share = P.share := by rw [q1]
    have st := q2.row.stages
    have big := @usize_big
    obtain ⟨n, en, hn⟩ := NunatakCores.Pool.succ_eq Q.share.group.profile.cores.stages (n := 8) (by simp only [stages] at st; omega) (by omega)
    obtain ⟨last, el, hl⟩ : ∃ l : Usize, (n + UScalar.cast_fromBool .Usize (decide (Q.share.group.profile.kind = .First)) : Result Usize) = ok l ∧
        l.val = lastStep Q.share.group.profile := by
      have v : (UScalar.cast_fromBool .Usize (decide (Q.share.group.profile.kind = .First))).val =
        if Q.share.group.profile.kind = .First then 1 else 0 := by
          by_cases c : Q.share.group.profile.kind = .First
          · rw [decide_eq_true c, if_pos c]; simp
          · rw [decide_eq_false c, if_neg c]; rfl
      simp only [stages] at st
      refine (spec_imp_exists (Usize.add_spec (x := n) (y := _) (by rw [v]; split <;> omega))).imp fun x e => ⟨e.1, ?_⟩
      rw [e.2, v, hn, lastStep]; split <;> rfl
    simp only [uncurry_apply_pair, en, el, kindEq_eq, bind_tc_ok, vec_get_mut _ _ q3]
    have moved {pl} (g : FitParty { Q with pool := pl }) : Moved P { Q with pool := pl } false := ⟨by rw [q1], g⟩
    obtain ⟨o1, σ⟩ := o
    cases o1 with
    | error why =>
      obtain ⟨rfl, rfl⟩ := q5
      simp only [core.result.Result.is_err, bind_tc_ok, if_true, bind_assoc, uncurry_apply_pair, NunatakCores.tryBranch, NunatakCores.residual,
        core.convert.FromSame.from]
      refine spec_bind (q2.close W i (List.getElem?_eq_some_iff.1 q3).1) fun pl ⟨e1, e2⟩ => (spec_ok _).2
        ⟨.error why, ⟨moved e2, ?_, q4, rfl⟩, rfl, by simp⟩
      rw [stateOf, e1]; rfl
    | ok z =>
      obtain ⟨len, more⟩ := z
      obtain ⟨⟨m, rfl, rfl⟩, l1, l2, l3, l4⟩ := q5
      simp only [core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false, bind_assoc, uncurry_apply_pair, NunatakCores.tryBranch]
      refine spec_bind (afterStep_spec W q2 i q3 g last hl (σ := σ) (by rw [sh]; exact l4)) fun pl ⟨e1, e2⟩ => ?_
      subst e2
      refine spec_bind (Usize.add_spec (by rw [hE]; omega)) fun j hj => (spec_ok _).2
        ⟨.ok m.val, ⟨moved e1, rfl, q4, rfl, lr ▸ l1, l2, l3, rfl⟩, ?_, fun _ _ => l10⟩
      simp [counted, Except.map, hj, hE]

end Refine.Serac.Proof
