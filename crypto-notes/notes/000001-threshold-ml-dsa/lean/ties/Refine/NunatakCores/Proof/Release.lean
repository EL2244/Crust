import Refine.NunatakCores.Statement.Release
import Refine.NunatakCores.Proof.Party.Sign
/-! # sign_and_tell -/
noncomputable section
namespace Refine.NunatakCores.Release
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.party (Party Approval)
open seed_engine (Abort)
open Common (Bytes)
open Refine.NunatakCores.Proof
set_option linter.unusedSectionVars false
variable [X : nunatak_cores.Ext]

/-! ## One entry -/
/-- What the code reads off the first entry before it takes it. -/
def dueOf (stages : ℕ) (m : Memory Flying) (b : Bytes) : Option Bytes :=
  if 10 ≤ b.length ∧ (b.getD 0 0).val = 2 then
    ((Signer.target m b).bind (·.flight)).bind fun f => if stages < f.sent then some (f.view.ct.take 48) else none
  else none
theorem due_spec (P : Party) (b : Slice U8) : party.release.Party.due P b ⦃ d =>
    d.map (bytes ·.val) = dueOf P.share.group.profile.stages.val (memory flying P.pool) (bytes b.val) ⦄ := by
  have hE : party.ENTRY.val = 10 := by simp [party.ENTRY]
  have h2 : party.NEXT.val = 2 := by simp [party.NEXT]
  unfold party.release.Party.due dueOf
  dsimp only
  split
  · rw [if_neg (by rw [bytes_length]; scalar_tac)]; simp
  have l10 : 10 ≤ b.val.length := by scalar_tac
  have k0 : ((bytes b.val).getD 0 0).val = (b.val[0]'(by omega)).val := bytes_getD (by omega)
  have k9 : ((bytes b.val).getD 9 0).val = (b.val[9]'(by omega)).val := bytes_getD (by omega)
  have i0 : Slice.index_usize b 0#usize = .ok (b.val[0]'(by omega)) := Pool.slice_index_eq b 0#usize (by simpa using (by omega : 0 < b.val.length))
  have i9 : Slice.index_usize b 9#usize = .ok (b.val[9]'(by omega)) := Pool.slice_index_eq b 9#usize (by simpa using (by omega : 9 < b.val.length))
  unfold Signer.target
  rw [k0, k9]
  generalize b.val[0]'(by omega) = kind at *
  generalize b.val[9]'(by omega) = k at *
  obtain ⟨s, es, hs, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨1#usize, 9#usize⟩ b (by decide) (by simpa using (by omega : 9 ≤ b.val.length)))
  have hs' : bytes s.val = ((bytes b.val).drop 1).take 8 := by rw [hs, ← bytes_drop, ← bytes_take]; rfl
  simp only [i0, i9, lift, bind_tc_ok, core.slice.index.Slice.index, es]
  split
  · rw [if_neg (by scalar_tac)]; simp
  rw [if_pos ⟨by rw [bytes_length]; exact l10, by scalar_tac⟩, ← hs']
  refine spec_bind ((pools_holds _ flying P.pool P.limits).2.1 s (UScalar.cast .Usize k) (by rw [hs]; simp [List.slice])) fun c hc => ?_
  rw [show (UScalar.cast .Usize k).val = k.val by scalar_tac] at hc
  rw [← hc]
  cases c with
  | none => simp
  | some i =>
    obtain ⟨a', ha', -⟩ := Memory.attempt_some hc.symm
    have hi : i.val < P.pool.attempts.val.length := by rw [← memory_length flying]; exact (List.getElem?_eq_some_iff.1 ha').1
    obtain ⟨a, ha⟩ : ∃ a, P.pool.attempts.val[i.val]? = some a := ⟨_, List.getElem?_eq_getElem hi⟩
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, vec_get _ _ ha, Option.map_some, Option.bind_some, memory_at flying ha, opened]
    cases a.flight with
    | none => simp
    | some f =>
      simp only [Option.map_some, Option.bind_some, flying]
      by_cases c : f.sent ≤ P.share.group.profile.stages
      · rw [if_pos c, if_neg (by scalar_tac)]; simp
      rw [if_neg c, if_pos (by scalar_tac)]
      simp only [Array.to_slice_mut, uncurry_apply_pair]
      step as ⟨s1, h1⟩
      step as ⟨s2, h2⟩
      simp [shown, h2, h1, bytes]

omit X in
/-- On an entry that is taken, this is what the specification tells. -/
theorem due_told {P : Party} (h : FitParty P) (A : Approval) {b len more m'}
    (e : Signer.entry P A (memory flying P.pool) b = some (.ok (len, more), m')) :
    dueOf P.share.group.profile.stages.val (memory flying P.pool) b = Signer.told P A (memory flying P.pool) m' b more := by
  unfold dueOf Signer.told
  by_cases two : (b.getD 0 0).val = 2
  swap
  · simp only [two, and_false, false_and, if_false]; simp
  unfold Signer.entry at e
  dsimp only at e
  have long : ¬ (b.length < 10 ∨ (if P.share.group.profile.approvers.val = 0 then 3 else 4) < (b.getD 0 0).val) := fun c => by
    rw [if_pos c] at e; cases e
  rw [if_neg long] at e
  rw [if_pos ⟨by omega, two⟩]
  unfold Signer.target
  split at e
  · rw [if_neg (by omega)] at e; cases e
  rename_i i a ea
  obtain ⟨j, ej, ea⟩ := Option.bind_eq_some_iff.1 ea
  obtain ⟨a', ea', ea⟩ := Option.map_eq_some_iff.1 ea
  cases ea
  simp only [two, Nat.reduceEqDiff, if_false] at e
  split at e
  · cases e
  rename_i f ef
  obtain ⟨hf, turn⟩ := Option.filter_eq_some_iff.1 ef
  simp only [ej, ea', Option.bind_some, hf, two, true_and, Option.map_some, Signer.Advances]
  have le : f.sent ≤ P.share.group.profile.stages.val + 1 := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? ea')
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hf
    exact ((h.pool.attempts (opened id x) (List.mem_map_of_mem hx)).2.2.2.2.2 g (by simpa [opened] using hg)).2.2.1
  unfold Signer.advance at e
  dsimp only at e
  by_cases last : f.sent + 1 = P.share.group.profile.stages.val + 2
  · rw [if_pos last] at e
    obtain ⟨x, ex, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    simp at turn
    simp [last, ex, turn, show P.share.group.profile.stages.val < f.sent by omega]
  · rw [if_neg (by omega), if_neg]
    rw [if_neg last]
    rintro ⟨-, -, x, -, -, -, -, y⟩
    split at y
    · cases y.2
    · obtain ⟨_, -, y⟩ := y; cases y

/-- entry_told is entry, and it appends what is due if the entry is taken. -/
theorem entry_told_spec {P A b out r P' out'} (told : alloc.vec.Vec (Array U8 48#usize)) (ht : told.val.length ≤ 256)
    (e : Party.entry P A b out = .ok (r, P', out')) :
    ∃ told', party.release.Party.entry_told P A b out told = .ok (r, P', out', told') ∧ told'.val.length ≤ told.val.length + 1 ∧
      ∀ n, r = .Ok n → told'.val.map (bytes ·.val) =
        told.val.map (bytes ·.val) ++ (dueOf P.share.group.profile.stages.val (memory flying P.pool) (bytes b.val)).toList := by
  obtain ⟨d, ed, hd⟩ := spec_imp_exists (due_spec P b)
  unfold party.release.Party.entry_told
  rw [← hd]
  cases r with
  | Err w =>
    exact ⟨told, by simp [ed, e, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual], by omega, nofun⟩
  | Ok n =>
    cases d with
    | none => exact ⟨told, by simp [ed, e, core.result.Result.Insts.CoreOpsTry.branch], by omega, by simp⟩
    | some x =>
      obtain ⟨t, et, ht⟩ := spec_imp_exists (alloc.vec.Vec.push_spec told x (by have := @usize_big; omega))
      exact ⟨t, by simp [ed, e, et, core.result.Result.Insts.CoreOpsTry.branch], by simp [ht], by simp [ht]⟩

/-! ## The loop -/
omit X in
theorem bind_ok {α β : Type} {x : Result α} {f : α → Result β} {y} (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp_all
omit X in
theorem ok_inj {α : Type} {a b : α} (h : (.ok a : Result α) = .ok b) : a = b := by simpa using h
omit X in
theorem loop_turn {σ β : Type} (body : σ → Result (ControlFlow σ β)) (s : σ) :
    loop body s = body s >>= fun r => match r with | .cont s' => loop body s' | .done y => .ok y := by
  rw [loop]; rfl

/-- One turn of the two loops, where the loop of sign returns. -/
theorem turn (A : Approval) (b : Slice U8) {Q out i n st} (told : alloc.vec.Vec (Array U8 48#usize)) (ht : told.val.length ≤ 256) {z}
    (e : Party.sign_loop.body A.kid A.tr A.message A.mu b Q out i n st = .ok z) : match z with
    | .done (Q', out', st') => (Q', out', st') = (Q, out, st) ∧ (st = .Ok () → b.val.length ≤ i.val) ∧
      party.release.Party.sign_and_tell_loop.body A.kid A.tr A.message A.mu b Q out told i n st = .ok (.done (Q, out, told, st))
    | .cont (Q', out', i', n', st') => st = .Ok () ∧ n'.val = n.val + 1 ∧ (st' = .Ok () → n'.val = 256 → b.val.length ≤ i'.val) ∧ i.val < b.val.length ∧
      ∃ told' rest r, party.release.Party.sign_and_tell_loop.body A.kid A.tr A.message A.mu b Q out told i n st =
        .ok (.cont (Q', out', told', i', n', st')) ∧ told'.val.length ≤ told.val.length + 1 ∧ rest.val = b.val.drop i.val ∧
        Party.entry Q A rest out = .ok (r, Q', out') ∧ (st' = .Ok () → ∃ read, r = .Ok read ∧ i'.val = i.val + read.val ∧ told'.val.map (bytes ·.val) =
          told.val.map (bytes ·.val) ++ (dueOf Q.share.group.profile.stages.val (memory flying Q.pool) (bytes rest.val)).toList) := by
  unfold Party.sign_loop.body at e
  unfold party.release.Party.sign_and_tell_loop.body
  cases st with
  | Err why => simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false] at e ⊢; cases ok_inj e; simp
  | Ok u =>
    simp only [core.result.Result.is_ok, bind_tc_ok, if_true] at e ⊢
    by_cases hi : i < b.len
    swap
    · rw [if_neg hi] at e
      cases ok_inj e
      exact ⟨rfl, fun _ => by have := mt (lt_len i b).2 hi; omega, by rw [if_neg hi]⟩
    rw [if_pos hi] at e
    have lt := (lt_len i b).1 hi
    obtain ⟨rest, er, hr, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨i⟩ b lt.le)
    simp only [core.slice.index.Slice.index, er, bind_tc_ok] at e
    obtain ⟨⟨r, Q', out'⟩, ee, e⟩ := bind_ok e
    obtain ⟨told', et, lt', same⟩ := entry_told_spec told ht ee
    simp only [if_pos hi, core.slice.index.Slice.index, er, bind_tc_ok, et, uncurry_apply_pair] at e ⊢
    obtain ⟨⟨j, st1⟩, ej, e⟩ := bind_ok e
    obtain ⟨n1, en, e⟩ := bind_ok e
    have hn : n1.val = n.val + 1 := by have := UScalar.add_equiv n 1#usize; rw [en] at this; simpa using this.2.1
    simp only [en, bind_tc_ok] at ⊢
    cases r with
    | Err why =>
      cases ok_inj ej
      simp only [bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false] at e ⊢
      cases ok_inj e
      exact ⟨trivial, hn, nofun, lt, told', rest, _, rfl, lt', hr, ee, nofun⟩
    | Ok read =>
      obtain ⟨j', ej', ej⟩ := bind_ok ej
      cases ok_inj ej
      have hj : j.val = i.val + read.val := by have := UScalar.add_equiv i read; rw [ej'] at this; simpa using this.2.1
      simp only [ej', bind_tc_ok, uncurry_apply_pair, if_true] at e ⊢
      by_cases most : n1 = party.MOST_ENTRIES
      · by_cases more : j < b.len
        · simp only [if_pos most, if_pos more] at e ⊢
          cases ok_inj e
          exact ⟨trivial, hn, nofun, lt, told', rest, _, rfl, lt', hr, ee, nofun⟩
        · simp only [if_pos most, if_neg more] at e ⊢
          cases ok_inj e
          exact ⟨trivial, hn, fun _ _ => by have := mt (lt_len j b).2 more; omega, lt, told', rest, _, rfl, lt', hr, ee,
            fun _ => ⟨read, rfl, hj, same _ rfl⟩⟩
      · simp only [if_neg most] at e ⊢
        cases ok_inj e
        exact ⟨trivial, hn, fun _ c => (most ((most_iff _).2 c)).elim, lt, told', rest, _, rfl, lt', hr, ee, fun _ => ⟨read, rfl, hj, same _ rfl⟩⟩

/-- What the entries from i on tell, if at most 256 - n are left. -/
abbrev rest (P : Party) (A : Approval) (b : Slice U8) (Q : Party) (i n : Usize) : List Bytes :=
  Signer.released P A (256 - n.val) (memory flying Q.pool) ((bytes b.val).drop i.val)

/-- The two loops end alike, and on a party that fits the second tells what the specification tells. -/
theorem loops (W : Words64) (P : Party) (A : Approval) (b : Slice U8) (s : core.result.Result Unit Abort) {y}
    (e : Party.sign_loop P A.kid A.tr A.message A.mu b (alloc.vec.Vec.new U8) 0#usize 0#usize s = .ok y) :
    party.release.Party.sign_and_tell_loop P A.kid A.tr A.message A.mu b (alloc.vec.Vec.new U8) (alloc.vec.Vec.new _) 0#usize 0#usize s ⦃ r =>
      (r.1, r.2.1, r.2.2.2) = y ∧ (FitParty P → (Signer.entries P A 256 (memory flying P.pool) (bytes b.val) []).isSome → r.2.2.2 = .Ok () →
        r.2.2.1.val.map (bytes ·.val) = Signer.released P A 256 (memory flying P.pool) (bytes b.val)) ⦄ := by
  unfold party.release.Party.sign_and_tell_loop
  refine loop.spec_decr_nat (fun x => 257 - x.2.2.2.2.1.val) (fun x =>
    Party.sign_loop x.1 A.kid A.tr A.message A.mu b x.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = .ok y ∧ x.2.2.1.val.length ≤ x.2.2.2.2.1.val ∧
    x.2.2.2.2.1.val ≤ 256 ∧ (x.2.2.2.2.2 = .Ok () → x.2.2.2.2.1.val = 256 → b.val.length ≤ x.2.2.2.1.val) ∧
    (FitParty P → (Signer.entries P A 256 (memory flying P.pool) (bytes b.val) []).isSome → x.2.2.2.2.2 = .Ok () →
      x.1 = { P with pool := x.1.pool } ∧ FitParty x.1 ∧ x.2.1.val.length ≤ 4416 * x.2.2.2.2.1.val ∧
      (Signer.entries P A (256 - x.2.2.2.2.1.val) (memory flying x.1.pool) ((bytes b.val).drop x.2.2.2.1.val) (bytes x.2.1.val)).isSome ∧
      x.2.2.1.val.map (bytes ·.val) ++ rest P A b x.1 x.2.2.2.1 x.2.2.2.2.1 = Signer.released P A 256 (memory flying P.pool) (bytes b.val)))
    _ _ _ ?_ ⟨e, by simp, by simp, by simp, fun h g _ => ⟨rfl, h, by simp, by simpa using g, by simp [rest]⟩⟩
  rintro ⟨Q, out, told, i, n, st⟩ ⟨q1, q2, q3, q4, q5⟩
  dsimp only at q1 q2 q3 q4 q5 ⊢
  unfold Party.sign_loop at q1
  rw [loop_turn] at q1
  obtain ⟨z, ez, q2'⟩ := bind_ok q1
  clear q1
  have t := turn A b told (by omega) ez
  rcases z with ⟨Q', out', i', n', st'⟩ | ⟨Q', out', st'⟩
  swap
  · obtain ⟨same, past, t⟩ := t
    cases same
    rw [t]
    refine (spec_ok _).2 ⟨ok_inj q2', fun h g ok => ?_⟩
    have := (q5 h g ok).2.2.2.2
    rw [rest, List.drop_of_length_le (by rw [bytes_length]; exact past ok), Signer.released, List.append_nil] at this
    exact this
  obtain ⟨rfl, hn, t3, lt, told', s', r, t, lt', hs, ee, took⟩ := t
  have n256 : n.val < 256 := by by_contra c; have := q4 rfl (by omega); omega
  rw [t]
  refine (spec_ok _).2 ⟨⟨q2', by dsimp only; omega, by dsimp only; omega, t3, fun h g ok => ?_⟩, by dsimp only; omega⟩
  dsimp only at ok ⊢
  obtain ⟨f1, f2, f3, f4, f5⟩ := q5 h g rfl
  obtain ⟨read, rfl, hi, ht⟩ := took ok
  have hs' : (bytes b.val).drop i.val = bytes s'.val := by rw [hs, bytes_drop]
  have ne : bytes s'.val ≠ [] := fun c => by
    have := congrArg List.length c; simp only [bytes_length, hs, List.length_drop, List.length_nil] at this; omega
  have k : 256 - n.val = 256 - n'.val + 1 := by omega
  rw [hs', k, Signer.entries, Option.isSome_iff_exists] at f4
  swap
  · exact ne
  obtain ⟨x, f4⟩ := f4
  obtain ⟨o, eo, f4⟩ := Option.bind_eq_some_iff.1 f4
  have eo' := eo
  rw [← entry_pool P Q.pool, ← f1] at eo'
  have d := entry_spec W f2 A s' out (by omega) eo'
  rw [ee] at d
  obtain ⟨w, ⟨d1, d2, d3⟩, d4, -⟩ := (spec_ok _).1 d
  obtain ⟨_ | ⟨len, more⟩, m'⟩ := o
  · obtain ⟨rfl, -⟩ := d3; cases d4
  obtain ⟨rfl, -, l2, l3, l4⟩ := d3
  have hread : read.val = 10 + len := Except.ok.inj d4
  dsimp only at f4 l2 l4
  have drop : (bytes s'.val).drop (10 + len) = (bytes b.val).drop i'.val := by rw [← hs', List.drop_drop, hi, hread]
  refine ⟨by rw [d1, f1], d2, ?_, by rw [← drop, l2, l4, f4]; rfl, ?_⟩
  · have := congrArg List.length l2; simp only [bytes_length, List.length_append] at this; omega
  · rw [← f5, ht, due_told f2 A eo', rest, rest, hs', k, Signer.released, eo, ← drop, l4, List.append_assoc]
    · rw [f1]; rfl
    · exact ne

omit X in
theorem holds : Claim := fun W _ P A b => by
  have key (r P') (e : Party.sign P A b = .ok (r, P')) : party.release.Party.sign_and_tell P A b ⦃ r' P'' => (answer r' = r ∧ P'' = P') ∧
      (FitParty P → (Signer.entries P A 256 (memory flying P.pool) (bytes b.val) []).isSome → ∀ v l, r' = .Ok (v, l) →
        l.val.map (bytes ·.val) = Signer.released P A 256 (memory flying P.pool) (bytes b.val)) ⦄ := by
    unfold Party.sign at e
    unfold party.release.Party.sign_and_tell
    obtain ⟨c, ec, e⟩ := bind_ok e
    obtain ⟨s, es, e⟩ := bind_ok e
    obtain ⟨⟨Q, out, st⟩, el, e⟩ := bind_ok e
    rw [ec, bind_tc_ok, es, bind_tc_ok]
    refine spec_bind (loops W P A b s el) ?_
    rintro ⟨Q', out', told, st'⟩ ⟨same, tells⟩
    cases same
    simp only [uncurry_apply_pair] at e ⊢
    cases st' with
    | Ok _ =>
      cases ok_inj e
      exact (spec_ok _).2 ⟨⟨rfl, rfl⟩, fun h g _ _ x => by cases x; exact tells h g rfl⟩
    | Err why =>
      obtain ⟨p, ep, e⟩ := bind_ok e
      cases ok_inj e
      simp only [ep, bind_tc_ok]
      exact (spec_ok _).2 ⟨⟨rfl, rfl⟩, fun _ _ _ _ x => by cases x⟩
  refine ⟨fun r P' e => spec_mono (key r P' e) fun _ x => x.1, fun h sent m e => ?_⟩
  obtain ⟨⟨r, P'⟩, er, hr, -⟩ := spec_imp_exists (sign_spec W h A b e)
  refine spec_mono (key r P' er) ?_
  rintro ⟨⟨v, l⟩ | _, _⟩ ⟨⟨x, -⟩, tells⟩
  · refine ⟨v, l, rfl, tells h ?_ _ _ rfl⟩
    unfold Signer.signs at e
    dsimp only at e
    split at e
    · rw [e]; rfl
    · cases e
  · cases x; cases hr

end Refine.NunatakCores.Release
