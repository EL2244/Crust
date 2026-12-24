import Refine.NunatakCores.Proof.Party.Next
import Refine.NunatakCores.Proof.Party.Approved
import Refine.NunatakCores.Proof.Party.Reply
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.party (Party Approval)
open nunatak_cores.profile (Profile)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.NunatakCores.Proof
set_option linter.unusedSectionVars false
variable [X : nunatak_cores.Ext]

omit X in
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
def Took (P : Party) (out : Bytes) (len : ℕ) (o : Signer.Outcome) (r : core.result.Result Usize Abort) (P' : Party) (out' : Bytes) : Prop :=
  ∃ x, Did P out (len - 10) o x P' out' ∧ counted r = x.map (10 + ·) ∧ ∀ n, x = .ok n → 10 ≤ len

omit X in
theorem Did.ok_le {P out cap o n P' out'} (h : Did P out cap o (.ok n) P' out') : n ≤ cap := by
  obtain ⟨-, -, h⟩ := h
  split at h
  · cases h.1; exact h.2.1
  · cases h.1

theorem entry_spec (W : Words64) {P : Party} (h : FitParty P) (A : Approval) (b : Slice U8) (out : alloc.vec.Vec U8)
    (ho : out.val.length < 2 ^ 59) {o : Signer.Outcome} (e : Signer.entry P A (memory flying P.pool) (bytes b.val) = some o) :
    Party.entry P A b out ⦃ r P' out' => Took P (bytes out.val) b.val.length o r P' (bytes out'.val) ⦄ := by
  have hE : party.ENTRY.val = 10 := by simp [party.ENTRY]
  have h3 : party.CLOSE.val = 3 := by simp [party.CLOSE]
  have h4 : party.APPROVED.val = 4 := by simp [party.APPROVED]
  have h0 : party.START.val = 0 := by simp [party.START]
  have h1 : party.REPLY.val = 1 := by simp [party.REPLY]
  have hb := b.property
  unfold Party.entry
  unfold Signer.entry at e
  dsimp only at e ⊢
  split
  · rw [if_pos (.inl (by rw [bytes_length]; scalar_tac))] at e
    cases e
    exact (spec_ok _).2 ⟨_, Did.refuse h _ _ _ _, rfl, by simp⟩
  have l10 : 10 ≤ b.val.length := by scalar_tac
  have k0 : ((bytes b.val).getD 0 0).val = (b.val[0]'(by omega)).val := bytes_getD (by omega)
  have k9 : ((bytes b.val).getD 9 0).val = (b.val[9]'(by omega)).val := bytes_getD (by omega)
  rw [k0, k9] at e
  have i0 : Slice.index_usize b 0#usize = .ok (b.val[0]'(by omega)) := Pool.slice_index_eq b 0#usize (by simpa using (by omega : 0 < b.val.length))
  have i9 : Slice.index_usize b 9#usize = .ok (b.val[9]'(by omega)) := Pool.slice_index_eq b 9#usize (by simpa using (by omega : 9 < b.val.length))
  generalize b.val[0]'(by omega) = kind at *
  generalize b.val[9]'(by omega) = k at *
  obtain ⟨top, et, ht⟩ : ∃ t : U8, (party.CLOSE + UScalar.cast_fromBool .U8 (decide (P.share.group.profile.approvers > 0#usize)) : Result U8) = .ok t ∧
      t.val = if P.share.group.profile.approvers.val = 0 then 3 else 4 := by
    have v : (UScalar.cast_fromBool .U8 (decide (P.share.group.profile.approvers > 0#usize))).val =
        if P.share.group.profile.approvers.val = 0 then 0 else 1 := by
      by_cases c : P.share.group.profile.approvers > 0#usize
      · rw [decide_eq_true c, if_neg (by scalar_tac)]; rfl
      · rw [decide_eq_false c, if_pos (by scalar_tac)]; rfl
    refine (spec_imp_exists (U8.add_spec (x := party.CLOSE) (y := _) (by rw [v, h3]; split <;> scalar_tac))).imp fun t x => ⟨x.1, ?_⟩
    rw [x.2, v, h3]; split <;> rfl
  obtain ⟨s, es, hs, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨1#usize, 9#usize⟩ b (by decide) (by simpa using (by omega : 9 ≤ b.val.length)))
  obtain ⟨rest, er, hr, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨party.ENTRY⟩ b (by scalar_tac))
  have hs' : bytes s.val = ((bytes b.val).drop 1).take 8 := by rw [hs, ← bytes_drop, ← bytes_take]; rfl
  have hr' : bytes rest.val = (bytes b.val).drop 10 := by rw [hr, ← bytes_drop]; simp only [hE]
  have lr : rest.val.length = b.val.length - 10 := by rw [hr]; simp [hE]
  simp only [i0, i9, lift, bind_tc_ok, et, core.slice.index.Slice.index, es, er]
  split
  · rw [if_pos (.inr (by rw [← ht]; scalar_tac))] at e
    cases e
    exact (spec_ok _).2 ⟨_, Did.refuse h _ _ _ _, rfl, by simp⟩
  rw [if_neg (by rw [bytes_length, ← ht]; scalar_tac), ← hs', ← hr'] at e
  refine spec_bind ((pools_holds _ flying P.pool P.limits).2.1 s (UScalar.cast .Usize k) (by rw [hs]; simp [List.slice])) fun c hc => ?_
  rw [show (UScalar.cast .Usize k).val = k.val by scalar_tac] at hc
  rw [← hc] at e
  cases c with
  | none =>
    simp only [Option.map_none, Option.bind_none, Option.some.injEq] at e ⊢
    subst e
    split
    · rw [if_pos (by scalar_tac)]
      exact (spec_ok _).2 ⟨.ok 0, ⟨rfl, h, rfl, Nat.zero_le _, by simp, by simp, rfl⟩, by simp [counted, hE, Except.map], fun _ _ => l10⟩
    · rw [if_neg (by scalar_tac)]
      exact (spec_ok _).2 ⟨_, Did.refuse h _ _ _ _, rfl, by simp⟩
  | some i =>
    obtain ⟨a', ha', -⟩ := Memory.attempt_some hc.symm
    have hi : i.val < P.pool.attempts.val.length := by rw [← memory_length flying]; exact (List.getElem?_eq_some_iff.1 ha').1
    obtain ⟨a, ha⟩ : ∃ a, P.pool.attempts.val[i.val]? = some a := ⟨_, List.getElem?_eq_getElem hi⟩
    simp only [Option.map_some, Option.bind_some, memory_at flying ha] at e ⊢
    have counts : ∀ {o : Signer.Outcome} {P' : Party} {n : Usize}, Did P (bytes out.val) rest.val.length o (.ok n.val) P' (bytes out.val) →
        (do let j ← party.ENTRY + n; Result.ok (core.result.Result.Ok j, P', out)) ⦃ r P' out' =>
          Took P (bytes out.val) b.val.length o r P' (bytes out'.val) ⦄ := fun {o P' n} d => by
      have := d.ok_le
      refine spec_bind (Usize.add_spec (by scalar_tac)) fun j hj => (spec_ok _).2 ⟨_, lr ▸ d, ?_, fun _ _ => l10⟩
      simp [counted, Except.map, hj, hE]
    split
    · rw [if_pos (by scalar_tac)] at e
      cases e
      exact spec_bind (h.close i hi) fun pl ⟨e1, e2⟩ => (spec_ok _).2
        ⟨.ok 0, ⟨rfl, e2, rfl, Nat.zero_le _, by simp, by simp, e1⟩, by simp [counted, hE, Except.map], fun _ _ => l10⟩
    rw [if_neg (by scalar_tac)] at e
    split
    · rw [if_pos (by scalar_tac)] at e
      cases e
      refine spec_bind (approved_spec W h A i rest (bytes out.val) ha) ?_
      rintro ⟨r | r, P'⟩ d <;> simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
      · exact counts d
      · exact (spec_ok _).2 ⟨_, lr ▸ d, rfl, by simp [counted]⟩
    rw [if_neg (by scalar_tac)] at e
    split
    · rw [if_pos (by scalar_tac)] at e
      cases e
      refine spec_bind (start_spec W h A i out ha ho (b.val.length - 10)) ?_
      rintro ⟨r | r, P', out'⟩ d <;> simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
      · exact (spec_ok _).2 ⟨_, d, by simp [counted, uncounted, hE, Except.map], fun _ _ => l10⟩
      · exact (spec_ok _).2 ⟨_, d, rfl, by simp [uncounted]⟩
    rw [if_neg (by scalar_tac)] at e
    refine spec_bind (in_turn_spec P A i _ ha) fun t ht' => ?_
    have kk : kind = party.REPLY ↔ kind.val = 1 := ⟨fun x => x ▸ h1, fun x => UScalar.eq_of_val_eq (x.trans h1.symm)⟩
    split
    · obtain ⟨f, hf, m1, m2⟩ := ht'.1 ‹_›
      have : (opened flying a).flight.filter (fun f => f.message = bytes A.message.val ∧ (f.waits ↔ kind.val = 1)) = some (flying f) := by
        simp [opened, Option.mem_def.1 hf, flying, m1, m2, kk]
      rw [this] at e
      dsimp only at e
      split
      · rw [if_pos (kk.1 ‹_›)] at e
        cases e
        refine spec_bind (reply_spec W h i rest (bytes out.val) ha hf) ?_
        rintro ⟨r | r, P'⟩ d <;> simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
        · exact counts d
        · exact (spec_ok _).2 ⟨_, lr ▸ d, rfl, by simp [counted]⟩
      · rw [if_neg (mt kk.2 ‹_›)] at e
        refine spec_bind (advance_spec W h i out ha hf ho (b.val.length - 10) e) ?_
        rintro ⟨r | r, P', out'⟩ d <;> simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
        · exact (spec_ok _).2 ⟨_, d, by simp [counted, uncounted, hE, Except.map], fun _ _ => l10⟩
        · exact (spec_ok _).2 ⟨_, d, rfl, by simp [uncounted]⟩
    · have : (opened flying a).flight.filter (fun f => f.message = bytes A.message.val ∧ (f.waits ↔ kind.val = 1)) = none := by
        have n := mt ht'.2 ‹_›
        cases hf : a.flight with
        | none => simp [opened, hf]
        | some f =>
          simp only [opened, hf, Option.map_some, Option.filter_eq_none_iff, Option.some.injEq, forall_eq', decide_eq_true_eq, flying, arr_inj]
          rintro ⟨m1, m2⟩
          exact n ⟨f, hf, m1, by rw [Bool.eq_iff_iff, m2, decide_eq_true_iff, kk]⟩
      rw [this] at e
      cases e
      exact (spec_ok _).2 ⟨_, Did.refuse h _ _ _ _, rfl, by simp⟩

end Refine.NunatakCores
