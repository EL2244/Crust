import Refine.NunatakCores.Proof.Party.Entry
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

/-- What the loop over entries leaves: the machine's result, where a refusal has yet to close the attempts in flight. -/
def Ended (P : Party) (x : Except Abort Bytes) (m : Memory Flying) (r : Party × alloc.vec.Vec U8 × core.result.Result Unit Abort) : Prop :=
  r.1 = { P with pool := r.1.pool } ∧ FitParty r.1 ∧ match x with
    | .ok sent => r.2.2 = .Ok () ∧ bytes r.2.1.val = sent ∧ memory flying r.1.pool = m
    | .error e => r.2.2 = .Err e ∧ (memory flying r.1.pool).closeFlights = m

omit X in
theorem entry_pool (P : Party) (pl : pool.Pool) (A m b) : Signer.entry { P with pool := pl } A m b = Signer.entry P A m b := rfl

omit X in
theorem lt_len (i : Usize) (b : Slice U8) : i < b.len ↔ i.val < b.val.length := by scalar_tac
omit X in
theorem most_iff (n : Usize) : n = party.MOST_ENTRIES ↔ n.val = 256 := by
  have : party.MOST_ENTRIES.val = 256 := by simp [party.MOST_ENTRIES]
  scalar_tac

theorem sign_loop_spec (W : Words64) {P : Party} (h : FitParty P) (A : Approval) (b : Slice U8) (s : core.result.Result Unit Abort)
    {x : Except Abort Bytes} {m : Memory Flying}
    (e : match s with
      | .Ok _ => Signer.entries P A 256 (memory flying P.pool) (bytes b.val) [] = some (x, m)
      | .Err why => x = .error why ∧ (memory flying P.pool).closeFlights = m) :
    Party.sign_loop P A.kid A.tr A.message A.mu b (alloc.vec.Vec.new U8) 0#usize 0#usize s ⦃ Ended P x m ⦄ := by
  unfold Party.sign_loop
  have hb := b.property
  refine loop.spec_decr_nat (fun y => 257 - y.2.2.2.1.val) (fun y => y.1 = { P with pool := y.1.pool } ∧ FitParty y.1 ∧ y.2.2.2.1.val ≤ 256 ∧
    match y.2.2.2.2 with
      | .Ok _ => y.2.1.val.length ≤ 4416 * y.2.2.2.1.val ∧ y.2.2.1.val ≤ b.val.length ∧ (y.2.2.2.1.val = 256 → y.2.2.1.val = b.val.length) ∧
        Signer.entries P A (256 - y.2.2.2.1.val) (memory flying y.1.pool) ((bytes b.val).drop y.2.2.1.val) (bytes y.2.1.val) = some (x, m)
      | .Err why => x = .error why ∧ (memory flying y.1.pool).closeFlights = m) _ _ _ ?_ ⟨rfl, h, by simp, by cases s <;> simpa using e⟩
  clear e
  rintro ⟨Q, out, i, n, st⟩ ⟨q1, q2, q3, q4⟩
  dsimp only at q1 q2 q3 q4 ⊢
  unfold Party.sign_loop.body
  cases st with
  | Err why =>
    obtain ⟨rfl, q4⟩ := q4
    simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 ⟨q1, q2, rfl, q4⟩
  | Ok u =>
    obtain ⟨q4, q5, q6, q7⟩ := q4
    simp only [core.result.Result.is_ok, bind_tc_ok, if_true]
    split
    swap
    · rw [List.drop_of_length_le (by have := mt (lt_len i b).2 ‹_›; rw [bytes_length]; omega), Signer.entries] at q7
      cases q7
      exact (spec_ok _).2 ⟨q1, q2, rfl, rfl, rfl⟩
    have hi : i.val < b.val.length := (lt_len i b).1 ‹_›
    have hn : n.val < 256 := by omega
    obtain ⟨rest, er, hr, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨i⟩ b hi.le)
    have lr : rest.val.length = b.val.length - i.val := by rw [hr]; simp
    have hr' : (bytes b.val).drop i.val = bytes rest.val := by rw [hr, bytes_drop]
    obtain ⟨n1, en, hn1⟩ := Pool.succ_eq n (n := 256) hn (by have := @usize_big; omega)
    rw [hr', show 256 - n.val = 256 - n1.val + 1 by omega, Signer.entries] at q7
    swap
    · intro c; have := congrArg List.length c; simp only [bytes_length, List.length_nil] at this; omega
    obtain ⟨o, eo, q7⟩ := Option.bind_eq_some_iff.1 q7
    rw [← entry_pool P Q.pool, ← q1] at eo
    simp only [core.slice.index.Slice.index, er, bind_tc_ok]
    refine spec_bind (entry_spec W q2 A rest out (by omega) eo) ?_
    rintro ⟨r, Q', out'⟩ ⟨y, ⟨d1, d2, d3⟩, d4, d5⟩
    have e' : Q' = { P with pool := Q'.pool } := by rw [d1, q1]
    obtain ⟨o1, m'⟩ := o
    cases o1 with
    | error why =>
      obtain ⟨rfl, d3⟩ := d3
      cases r with
      | Ok _ => cases d4
      | Err why' =>
        cases d4
        cases q7
        simp only [uncurry_apply_pair, bind_tc_ok, en, Bool.false_eq_true, if_false]
        exact (spec_ok _).2 ⟨⟨e', d2, by dsimp only; omega, rfl, Memory.closeFlights_congr d3⟩, by dsimp only; omega⟩
    | ok z =>
      obtain ⟨len, more⟩ := z
      obtain ⟨rfl, l1, l2, l3, l4⟩ := d3
      have l5 := d5 _ rfl
      cases r with
      | Err _ => cases d4
      | Ok read =>
        have hread : read.val = 10 + len := Except.ok.inj d4
        obtain ⟨j, ej, hj⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := read) (by omega))
        have lo : out'.val.length ≤ 4416 * n1.val := by have := congrArg List.length l2; simp only [bytes_length, List.length_append] at this; omega
        dsimp only at q7 l4
        rw [← hr', List.drop_drop, ← hread, ← hj, ← l2, ← l4] at q7
        simp only [uncurry_apply_pair, bind_tc_ok, en, ej, if_true]
        split
        · have c : n1.val = 256 := (most_iff _).1 ‹_›
          split
          · have : (bytes b.val).drop j.val ≠ [] := fun c => by
              have := (lt_len j b).1 ‹_›
              have := congrArg List.length c; simp only [List.length_drop, bytes_length, List.length_nil] at this; omega
            rw [c, Nat.sub_self, Signer.entries] at q7
            · cases q7
              exact (spec_ok _).2 ⟨⟨e', d2, by dsimp only; omega, rfl, rfl⟩, by dsimp only; omega⟩
            · exact this
          · have := mt (lt_len j b).2 ‹_›
            exact (spec_ok _).2 ⟨⟨e', d2, by dsimp only; omega, lo, by dsimp only; omega, fun _ => by dsimp only; omega, q7⟩, by dsimp only; omega⟩
        · have := mt (most_iff n1).2 ‹_›
          exact (spec_ok _).2 ⟨⟨e', d2, by dsimp only; omega, lo, by dsimp only; omega, fun c => (this c).elim, q7⟩, by dsimp only; omega⟩

theorem sign_spec (W : Words64) {P : Party} (h : FitParty P) (A : Approval) (b : Slice U8) {x : Except Abort Bytes} {m : Memory Flying}
    (e : Signer.signs P A (bytes b.val) = some (x, m)) :
    Party.sign P A b ⦃ r P' => Matches Sent r x ∧ P' = { P with pool := P'.pool } ∧ memory flying P'.pool = m ∧ FitParty P' ⦄ := by
  unfold Party.sign
  unfold Signer.signs at e
  simp only [array_ne, bind_tc_ok]
  refine spec_bind (Pₘ := fun s => s = .Ok () ∧ Signer.Under P A ∨ s = .Err .Order ∧ ¬ Signer.Under P A) ?_ fun s hs => ?_
  · unfold Signer.Under
    split
    · simp_all
    · split <;> simp_all
  refine spec_bind (sign_loop_spec W h A b s (x := x) (m := m) ?_) ?_
  · rcases hs with ⟨rfl, c⟩ | ⟨rfl, c⟩
    · simpa only [if_pos c] using e
    · simp only [if_neg c] at e; cases e; exact ⟨rfl, rfl⟩
  rintro ⟨Q, out, st⟩ ⟨q1, q2, q3⟩
  dsimp only at q1 q2 q3
  simp only [uncurry_apply_pair]
  cases x with
  | ok sent =>
    obtain ⟨rfl, q3, q4⟩ := q3
    exact (spec_ok _).2 ⟨q3, q1, q4, q2⟩
  | error why =>
    obtain ⟨rfl, q3⟩ := q3
    exact spec_bind q2.closeFlights fun pl ⟨e1, e2⟩ => (spec_ok _).2 ⟨rfl, by rw [q1], e1.trans q3, e2⟩

end Refine.NunatakCores
