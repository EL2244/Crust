import Refine.Serac.Proof.Party.Entry
import Refine.Serac.Proof.Party.Faithful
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
/-- What the loop over entries leaves: the machine's result, where a refusal has yet to close the attempts in flight. -/
def Ended (P : Party) (x : Except Abort Bytes) (σ : Signing.State) (r : Party × alloc.vec.Vec U8 × core.result.Result Unit Abort) : Prop :=
  Moved P r.1 σ.failed ∧ match x with
    | .ok sent => r.2.2 = .Ok () ∧ bytes r.2.1.val = sent ∧ stateOf r.1 σ.failed = σ
    | .error e => r.2.2 = .Err e ∧ σ = ⟨(memory flying r.1.pool).closeFlights, r.1.used.2.val, σ.failed⟩

omit X G in
theorem Moved.trans {P Q R : Party} {failed : Bool} (a : Moved P Q false) (b : Moved Q R failed) : Moved P R failed := by
  refine ⟨?_, b.2⟩
  rw [b.1, a.1]; rfl
omit X G in
theorem Moved.entry {P Q : Party} (a : Moved P Q false) (A secrets σ b) : Signing.entry Q A secrets σ b = Signing.entry P A secrets σ b := by
  rw [a.1]; rfl
omit G in
theorem Moved.draws {P Q : Party} (a : Moved P Q false) {secrets} (h : DrawsSecrets P secrets) : DrawsSecrets Q secrets := by
  rw [a.1]; exact h
omit X G in
theorem lt_len (i : Usize) (b : Slice U8) : i < b.len ↔ i.val < b.val.length := by scalar_tac
omit X G in
theorem lt_most (n : Usize) : n < party.MOST_ENTRIES ↔ n.val < 256 := by
  have : party.MOST_ENTRIES.val = 256 := by simp [party.MOST_ENTRIES]
  scalar_tac

theorem sign_loop_spec (W : Words64) {P : Party} (h : FitParty P) (A : Approval) {secrets} (hd : DrawsSecrets P secrets) (b : Slice U8)
    (hu : P.used.2.val + 256 < 2 ^ 64) (s : core.result.Result Unit Abort) {x : Except Abort Bytes} {σ : Signing.State}
    (e : match s with
      | .Ok _ => Signing.entries P A secrets 256 (stateOf P false) (bytes b.val) [] = some (x, σ)
      | .Err why => x = .error why ∧ σ = ⟨(memory flying P.pool).closeFlights, P.used.2.val, false⟩) :
    Party.sign_loop P A.key A.signers A.message A.mu b (alloc.vec.Vec.new U8) 0#usize 0#usize s ⦃ Ended P x σ ⦄ := by
  unfold Party.sign_loop
  have hb := b.property
  refine loop.spec_decr_nat (fun y => 2 * (257 - y.2.2.2.1.val) + match y.2.2.2.2 with | .Ok _ => 1 | .Err _ => 0)
    (fun y => y.2.2.2.1.val ≤ 256 ∧ match y.2.2.2.2 with
      | .Ok _ => Moved P y.1 false ∧ y.1.used.2.val ≤ P.used.2.val + y.2.2.2.1.val ∧ y.2.1.val.length ≤ 8192 * y.2.2.2.1.val ∧
        y.2.2.1.val ≤ b.val.length ∧
        Signing.entries P A secrets (256 - y.2.2.2.1.val) (stateOf y.1 false) ((bytes b.val).drop y.2.2.1.val) (bytes y.2.1.val) = some (x, σ)
      | .Err why => Moved P y.1 σ.failed ∧ x = .error why ∧ σ = ⟨(memory flying y.1.pool).closeFlights, y.1.used.2.val, σ.failed⟩) _ _ _ ?_ ?_
  swap
  · refine ⟨by simp, ?_⟩
    cases s with
    | Ok _ => exact ⟨⟨rfl, h⟩, le_rfl, le_rfl, Nat.zero_le _, e⟩
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨⟨rfl, h⟩, rfl, rfl⟩
  clear e
  rintro ⟨Q, out, i, n, st⟩ ⟨q3, q4⟩
  dsimp only at q3 q4 ⊢
  unfold Party.sign_loop.body
  cases st with
  | Err why =>
    obtain ⟨q1, rfl, q4⟩ := q4
    simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 ⟨q1, rfl, q4⟩
  | Ok u =>
    obtain ⟨q1, q2, q4, q5, q7⟩ := q4
    simp only [core.result.Result.is_ok, bind_tc_ok, if_true]
    split
    swap
    · rw [List.drop_of_length_le (by have := mt (lt_len i b).2 ‹_›; rw [bytes_length]; omega), Signing.entries] at q7
      cases q7
      exact (spec_ok _).2 ⟨q1, rfl, rfl, rfl⟩
    have hi : i.val < b.val.length := (lt_len i b).1 ‹_›
    have ne : (bytes b.val).drop i.val ≠ [] := fun c => by
      have := congrArg List.length c
      simp only [List.length_drop, bytes_length, List.length_nil] at this; omega
    split
    swap
    · have : n.val = 256 := by have := mt (lt_most n).2 ‹_›; omega
      rw [this, Nat.sub_self, Signing.entries] at q7
      · cases q7
        simp only [bind_tc_ok, uncurry_apply_pair]
        exact (spec_ok _).2 ⟨⟨q3, q1, rfl, rfl⟩, by dsimp only; omega⟩
      · exact ne
    have hn : n.val < 256 := (lt_most n).1 ‹_›
    obtain ⟨rest, er, hr, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨i⟩ b hi.le)
    have lr : rest.val.length = b.val.length - i.val := by rw [hr]; simp
    have hr' : (bytes b.val).drop i.val = bytes rest.val := by rw [hr, bytes_drop]
    obtain ⟨n1, en, hn1⟩ := NunatakCores.Pool.succ_eq n (n := 256) hn (by have := @usize_big; omega)
    rw [show 256 - n.val = 256 - n1.val + 1 by omega, Signing.entries] at q7
    swap
    · exact ne
    obtain ⟨o, eo, q7⟩ := Option.bind_eq_some_iff.1 q7
    rw [← q1.entry, hr'] at eo
    simp only [core.slice.index.Slice.index, er, bind_tc_ok, bind_assoc]
    refine spec_bind (partyEntry_spec W q1.2 A (q1.draws hd) rest out (by omega) (by omega) eo) ?_
    rintro ⟨r, Q', out'⟩ ⟨y, ⟨d1, d2, d6, d3⟩, d4, d5⟩
    obtain ⟨o1, σ'⟩ := o
    cases o1 with
    | error why =>
      subst d3
      cases r with
      | Ok _ => cases d4
      | Err why' =>
        cases d4
        cases q7
        simp only [uncurry_apply_pair, bind_tc_ok]
        refine (spec_ok _).2 ⟨⟨q3, q1.trans d1, rfl, ?_⟩, by dsimp only; omega⟩
        dsimp only at d2 ⊢
        rw [← d2]; rfl
    | ok z =>
      obtain ⟨len, more⟩ := z
      obtain ⟨rfl, l1, l2, l3, l4⟩ := d3
      have l5 := d5 _ rfl
      cases r with
      | Err _ => cases d4
      | Ok read =>
        have hread : read.val = 10 + len := Except.ok.inj d4
        obtain ⟨j, ej, hj⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := read) (by omega))
        have lo : out'.val.length ≤ 8192 * n1.val := by have := congrArg List.length l2; simp only [bytes_length, List.length_append] at this; omega
        dsimp only at q7 l4 d1 d2 d6
        rw [l4] at d1 d2
        rw [List.drop_drop, ← hread, ← hj, ← l2, ← d2] at q7
        simp only [uncurry_apply_pair, bind_tc_ok, en, ej]
        exact (spec_ok _).2 ⟨⟨by dsimp only; omega, q1.trans d1, by dsimp only; omega, lo, by dsimp only; omega, q7⟩, by dsimp only; omega⟩

theorem signsAll_of : SignsAll := by
  refine fun W => ⟨fun P h => ⟨?_, fun A secrets b x σ hd hu e => ?_⟩, fun _ _ _ _ => flying_inj⟩
  · unfold Party.withdraw
    exact spec_bind (h.closeFlights W) fun pl ⟨_, e2, e3⟩ => (spec_ok _).2 ⟨rfl, e2, e3⟩
  unfold Party.sign
  unfold Signing.signs at e
  refine spec_bind (Pair.Insts.CoreCmpPartialEqPair.ne_spec _ _ _ _ _ _ (array_ne ..) (array_ne ..)) fun c hc => ?_
  refine spec_bind (Pₘ := fun s => s = .Ok () ∧ A.key = (P.share.group.kid, P.share.group.tr) ∨
    s = .Err .Order ∧ A.key ≠ (P.share.group.kid, P.share.group.tr)) ?_ fun s hs => ?_
  · split
    · refine (spec_ok _).2 (.inr ⟨rfl, fun k => ?_⟩)
      simp_all
    · refine (spec_ok _).2 (.inl ⟨rfl, Prod.ext ?_ ?_⟩) <;> simp_all
  refine spec_bind (sign_loop_spec W h A hd b hu s (x := x) (σ := σ) ?_) ?_
  · rcases hs with ⟨rfl, c⟩ | ⟨rfl, c⟩
    · simpa only [if_pos c, stateOf] using e
    · simp only [if_neg c] at e; cases e; exact ⟨rfl, rfl⟩
  rintro ⟨Q, out, st⟩ ⟨⟨q1, q2⟩, q3⟩
  dsimp only at q1 q2 q3
  simp only [uncurry_apply_pair]
  cases x with
  | ok sent =>
    obtain ⟨rfl, q3, q4⟩ := q3
    exact (spec_ok _).2 ⟨q3, congrArg (·.mem) q4, congrArg (·.releases) q4, q2, q1⟩
  | error why =>
    obtain ⟨rfl, q3⟩ := q3
    refine spec_bind (q2.closeFlights W) fun pl ⟨e1, _, e2⟩ => (spec_ok _).2
      ⟨rfl, e1.trans (congrArg (·.mem) q3).symm, (congrArg (·.releases) q3).symm, e2, ?_⟩
    rw [q1]

end Refine.Serac.Proof
