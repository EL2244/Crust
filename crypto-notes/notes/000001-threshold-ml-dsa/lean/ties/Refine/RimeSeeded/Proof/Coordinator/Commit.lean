import Refine.RimeSeeded.Proof.SessionGroup
import Refine.Rime.Proof.Coordinator.Modes
import Refine.Rime.Proof.Coordinator.Begin
/-! # coordinator.rs: the state as a desk, Begin, the Commit values and the Reveal requests -/
noncomputable section
namespace Rime.Tie.Seeded.Signing.Coord
attribute [local instance] flagsForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Tie.Coord
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Estimates.Masked (Wraps)
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ} {K : ℕ}
export Rime.Tie.Coord (Verdict Kept Flags Reads)
/-- The code's session holds the desk t. -/
structure IsDesk (O : Oracles (ρ := ρ.toRow) φ κ) (g : Group (G φ κ)) (x : coordinator.Session) (t : Desk φ κ) : Prop where
  stage : x.stage.val = t.stage
  six : t.stage ≠ 6
  bound : x.bound = false
  gid : dig x.gid = g.gid
  set : IsSet x.s t.S.1
  members : AreParties x.members.val (listOf t.S.1)
  handles : x.handles.val.map (bytes ·.val) = (listOf t.S.1).map fun j => (t.hd j).bytes
  made : x.made.val = t.made ∧ (t.stage ≤ 2 → t.made = 0)
  passed : x.passed.val = t.passed ∧ (t.stage ≤ 3 → t.passed = 0)
  commits : 1 ≤ t.stage → bytes x.cms.val = Encoding.members t.S.1 (t.cm ·) ∧ bytes x.sum.val = wraps t.sum ∧
    x.sws.val.length = ρ.t ∧ ∀ m (h : m < (listOf t.S.1).length), AreWraps (x.sws.val[m]!).val (t.sw (listOf t.S.1)[m])
  text : 2 ≤ t.stage → bytes x.ctx.val = t.ctx ∧ bytes x.msg.val = t.msg ∧ t.ctx.length < 256 ∧ Room t.msg.length
  picks : (t.stage = 3 → ArePicks g x.picks.val (t.mu O g) t.opened (t.pick O g)) ∧
    (t.stage = 4 → ArePicks g x.picks.val (t.mu O g) t.opened (t.pick O g) ∧ (∀ k, t.want k → (t.pick O g k).isSome) ∧
      x.wanted.val.length = ρ.K ∧ ∀ k : Fin ρ.K, (x.wanted.val[k.val]!).val = (t.want k).toNat)
/-- What the coordinator reads of a group. -/
structure Serves (O : Oracles (ρ := ρ.toRow) φ κ) (y : group.Group) (g : Group (G φ κ)) : Prop where
  keyed : Keyed O y g
  pk : bytes y.pk.val = g.pk.encode
  set : y.set = .MlDsa65
  expanded : ∃ k, y.«public» = some k ∧ k.set = .MlDsa65 ∧ ∃ tr, Refine.Mldsa.IsPublicOn k g.pk.encode (hat g.A) tr
variable {S : SignerSet (G φ κ)}
theorem count (S : SignerSet (G φ κ)) : (listOf S.1).length = ρ.t := (listOf_length S.1).trans S.2
theorem party_at {l : List U16} (h : AreParties l (listOf S.1)) {m : ℕ} (hm : m < (listOf S.1).length) :
    IsParty l[m]! (listOf S.1)[m] := by
  rw [IsParty, ← nats_get, h, getElem!_pos _ m (by simpa using hm)]; simp
theorem parties_len {l : List U16} (h : AreParties l (listOf S.1)) : l.length = ρ.t := by
  rw [← count S]; simpa using congrArg List.length h
theorem entry_at {v : List (alloc.vec.Vec U8)} (h : v.length = ρ.t) {m : ℕ} (hm : m < (listOf S.1).length) :
    entry v (listOf S.1) (listOf S.1)[m] = bytes (v[m]!).val := by
  have : m < v.length := by rw [h, ← count S]; exact hm
  rw [entry, (listOf_nodup S.1).idxOf_getElem, getElem!_pos v m this]
  simp [owned, this]
theorem map_eq {T β : Type} [Inhabited T] {v : List T} {f : T → β} {g : Fin ρ.n → β} (h : v.length = ρ.t)
    (e : ∀ m (hm : m < (listOf S.1).length), f v[m]! = g (listOf S.1)[m]) : v.map f = (listOf S.1).map g :=
  List.ext_getElem (by simp [h, S.2]) fun m h1 h2 => by
    have := e m (by simpa using h2)
    rw [getElem!_pos v m (by simpa using h1)] at this
    simpa using this
theorem map_at {T β : Type} [Inhabited T] {v : List T} {f : T → β} {g : Fin ρ.n → β} (e : v.map f = (listOf S.1).map g)
    {m : ℕ} (hm : m < (listOf S.1).length) : f v[m]! = g (listOf S.1)[m] := by
  have hl : v.length = (listOf S.1).length := by simpa using congrArg List.length e
  have := List.getElem_of_eq e (i := m) (by simpa [hl] using hm)
  rw [getElem!_pos v m (hl ▸ hm)]
  simpa using this
theorem mem_at {m : ℕ} (hm : m < (listOf S.1).length) : (listOf S.1)[m] ∈ S.1 := (mem_listOf ..).1 (List.getElem_mem hm)
/-- The verdict of a loop over the members names the first member that fails. -/
theorem naming_of {l : List U16} (hl : AreParties l (listOf S.1)) {fails : Fin ρ.n → Prop} {good : ℕ → Prop}
    (hg : ∀ m (hm : m < (listOf S.1).length), good m ↔ ¬ fails (listOf S.1)[m]) {fine : Bool} {w : Abort}
    (h : Verdict ρ.t good (fun m => .Party l[m]!) fine w) :
    Seeded.naming (φ := φ) (κ := κ) (listOf S.1) fails = if fine then none else some (why w) := by
  unfold Verdict at h
  unfold Seeded.naming
  split_ifs at h ⊢
  · rw [List.find?_eq_none.2, Option.map_none]
    intro j hj
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hj
    simpa using (hg m hm).1 (h m (count S ▸ hm))
  · obtain ⟨m, hm, a, b, rfl⟩ := h
    have hm' : m < (listOf S.1).length := count S ▸ hm
    rw [List.find?_eq_some_iff_getElem.2 ⟨by simpa using (hg m hm').not.1 a, m, hm', rfl, fun k hk => by
      simpa using (hg k (by omega)).1 (b k hk)⟩, Option.map_some, why, party_at hl hm']
    rfl
/-- The same, with nobody named if a value is empty. -/
theorem judging_of {l : List U16} (hl : AreParties l (listOf S.1)) {fails : Fin ρ.n → Prop} {good : ℕ → Prop}
    (hg : ∀ m (hm : m < (listOf S.1).length), good m ↔ ¬ fails (listOf S.1)[m]) {fine : Bool} {w : Abort}
    (h : Verdict ρ.t good (fun m => .Party l[m]!) fine w) {v} :
    Seeded.judging (φ := φ) (κ := κ) (listOf S.1) v fails = if fine then none else some (why (Rime.Tie.Heard.quiet v w)) := by
  rw [Seeded.judging, naming_of hl hg h]
  cases fine
  · simp only [Bool.false_eq_true, if_false, Option.map_some, Rime.Tie.Heard.quiet]; split <;> rfl
  · rfl
theorem sum_list {M : Type} [AddCommMonoid M] (f : Fin ρ.n → M) :
    ∑ m ∈ Finset.range ρ.t, (((listOf S.1)[m]?).map f).getD 0 = ∑ j ∈ S.1, f j := by
  rw [← count S, ← Fin.sum_univ_eq_sum_range fun m => (((listOf S.1)[m]?).map f).getD 0]
  simp only [Fin.is_lt, getElem?_pos, Option.map_some, Option.getD_some]
  rw [← List.sum_ofFn, List.ofFn_getElem_eq_map, ← List.sum_toFinset _ (listOf_nodup S.1)]
  congr 1; ext j; simp
theorem put_wraps {K : ℕ} (v : Slice Poly) {x : Fin K → Wrap 1} (hv : AreWraps v.val x) (h : K ≤ 480) :
    pack.put (alloc.vec.Vec.new U8) v 10#u32 ⦃ r => bytes r.val = wraps x ⦄ := by
  have := big
  refine spec_mono (pack_put_spec _ v _ (by simp) (by simp [hv.1]; omega)) fun r hr => ?_
  rw [hr, ← bitPack_wraps x (fun i => (coef v.val i % 2 ^ 10).toNat) (fun k i => ?_) (n := v.length * 256) (by simp [hv.1]; ring)]
  · rfl
  · have := wrap_lt (x k i)
    rw [hv.2]; omega
@[simp] theorem commitBytes_length (c : Dig × Wraps ρ × Dig) : (commitBytes c).length = 64 + 1920 * ρ.K + 64 := by
  simp [commitBytes, add_assoc]
theorem commitBytes_of (b : Bytes) (h : b.length = 64 + 1920 * ρ.K + 64) : ∃ c : Dig × Wraps ρ × Dig, b = commitBytes c := by
  refine ⟨⟨fix 64 b, fun k => (streamOf ((b.drop 64).take (1920 * ρ.K))).wrap 1 (1920 * k), fix 64 (b.drop (64 + 1920 * ρ.K))⟩, ?_⟩
  rw [commitBytes, wraps_of _ (by simp; omega), bytes_fix _ (by omega), bytes_fix_self _ (by simp; omega), ← List.drop_drop,
    List.append_assoc, List.take_append_drop, List.take_append_drop]
theorem commit_parts (c : Dig × Wraps ρ × Dig) : (commitBytes c).take 64 = c.1.bytes ∧
    ((commitBytes c).drop 64).take (1920 * ρ.K) = wraps c.2.1 ∧ ((commitBytes c).drop (64 + 1920 * ρ.K)).take 64 = c.2.2.bytes := by
  rw [commitBytes]
  refine ⟨by rw [List.append_assoc, List.take_left' (by simp)], by
    rw [List.append_assoc, List.drop_left' (by simp), List.take_left' (by simp)], ?_⟩
  rw [List.drop_left' (by simp), List.take_of_length_le (by simp)]
theorem is_quorum_spec {row : params.Row} (hr : IsRow row ρ) (s : U16) (l : Slice U16)
    (hl : nats l.val = ((List.range 16).filter s.val.testBit).map (· + 1)) :
    coordinator.is_quorum row s l ⦃ r => r = true ↔ ∃ S : SignerSet (G φ κ), s.val = setNo S.1 ⦄ := by
  obtain ⟨t2, tn, n5, -, k256, -⟩ := sizes ρ hr.mem
  have key : ∀ S : SignerSet (G φ κ), s.val = setNo S.1 → AreParties l.val (listOf S.1) := fun S h => by
    rw [AreParties, hl, h, members_nums (show (G φ κ).n ≤ 16 from n5.trans (by omega))]
  unfold coordinator.is_quorum core.slice.Slice.is_empty
  simp only [bind_tc_ok]
  split_ifs with c
  · refine (spec_ok _).2 ⟨nofun, fun ⟨S, h⟩ => ?_⟩
    have := parties_len (key S h)
    have c : l.val.length = 0 := by simpa using c
    omega
  · have c : 0 < l.val.length := by simp at c; exact List.length_pos_iff.2 c
    refine spec_bind (slice_index _ _ c) fun j hj => spec_mono (quorum_spec _ _ _ _ (by rw [hr.n]; omega)) fun r h => h.trans ?_
    rw [hr.n, hr.t]
    refine ⟨fun ⟨a, b, _⟩ => ⟨⟨bitsOf ρ.n s.val, b⟩, (setNo_bitsOf a).symm⟩, fun ⟨S, e⟩ => ?_⟩
    have h0 : 0 < (listOf S.1).length := by rw [count]; omega
    have p : j.val = _ := hj ▸ party_at (key S e) h0
    refine ⟨e ▸ setNo_lt _, by rw [e, bitsOf_setNo]; exact S.2, by omega, ?_⟩
    rw [p, e, Nat.add_sub_cancel, testBit_setNo]
    exact ⟨_, mem_at h0⟩
/-- What the lists hold after i values: the parts of each value c m. -/
def Read (c : ℕ → Dig × Wraps ρ × Dig) (i : ℕ) (all : coordinator.Commits) : Prop :=
  bytes all.cms.val = (List.range i).flatMap (fun m => (c m).1.bytes) ∧ Kept (fun m v => AreWraps v.val (c m).2.1) i all.sws.val ∧
    Kept (fun m v => bytes v.val = (c m).2.2.bytes) i all.next.val
theorem read_commit_spec {row : params.Row} (hr : IsRow row ρ) (j : U16) (b : Slice U8) (all : coordinator.Commits) {i : ℕ} (hi : i < 10)
    (h : all.cms.val.length = 64 * i ∧ all.sws.val.length = i ∧ all.next.val.length = i) : coordinator.read_commit row j b all ⦃ r all' =>
      if b.val.length = 64 + 1920 * ρ.K + 64 then r = .Ok () ∧ ∀ c : Dig × Wraps ρ × Dig, bytes b.val = commitBytes c →
        bytes all'.cms.val = bytes all.cms.val ++ c.1.bytes ∧ (∃ v, all'.sws.val = all.sws.val ++ [v] ∧ AreWraps v.val c.2.1) ∧
          ∃ v, all'.next.val = all.next.val ++ [v] ∧ bytes v.val = c.2.2.bytes
      else r = .Err (.Party j) ⦄ := by
  obtain ⟨t2, tn, n5, -, k256, -⟩ := sizes ρ hr.mem
  have := big; have hK := hr.attempts; have k6 := hr.level.k
  have l : b.length = b.val.length := rfl
  have s : (64#usize).val = 64 := rfl
  have bad : ∀ {r : pack.Reader}, r.refusal = .Party j → b.val.length ≠ 64 + 1920 * ρ.K + 64 → ∀ {Q : Res Unit → coordinator.Commits → Prop},
      (do let r8 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame Abort) (.Err r.refusal)
          ok (r8, all) : Result (Res Unit × coordinator.Commits)) ⦃ r all' =>
        if b.val.length = 64 + 1920 * ρ.K + 64 then Q r all' else r = .Err (.Party j) ⦄ := fun e c Q => by
    rw [residual, bind_tc_ok, spec_ok]; exact (if_neg c).mpr (by rw [e])
  unfold coordinator.read_commit
  refine spec_bind (reader_new_spec _) fun r ⟨r0, r1⟩ => spec_bind (reader_take_spec r b _ (by omega)) ?_
  rintro ⟨x, r2⟩ ⟨e2, h2⟩
  split_ifs at h2 with c2
  swap
  · rw [h2.1]; exact try_err _ _ (bad r1 (by omega))
  obtain ⟨⟨cm, rfl, hcm⟩, a2⟩ := h2
  refine try_ok _ _ (spec_bind (part_len_at hr) fun n hn => spec_bind (Usize.mul_spec (by rw [hn, hK]; omega)) fun n1 hn1 => ?_)
  rw [hn, hK] at hn1
  refine spec_bind (reader_take_spec r2 b _ (by omega)) ?_
  rintro ⟨x, r4⟩ ⟨e4, h4⟩
  split_ifs at h4 with c4
  swap
  · rw [h4.1]; exact try_err _ _ (bad (e2.trans r1) (by omega))
  obtain ⟨⟨sw, rfl, hsw⟩, a4⟩ := h4
  refine try_ok _ _ (spec_bind (reader_take_spec r4 b _ (by omega)) ?_)
  rintro ⟨x, r6⟩ ⟨e6, h6⟩
  split_ifs at h6 with c6
  swap
  · rw [h6.1]; exact try_err _ _ (bad (e4.trans (e2.trans r1)) (by omega))
  obtain ⟨⟨nx, rfl, hnx⟩, a6⟩ := h6
  refine try_ok _ _ (spec_bind (reader_done_spec r6 b) fun x hx => ?_)
  split_ifs at hx with c7 <;> subst hx
  swap
  · exact try_err _ _ (bad (e6.trans (e4.trans (e2.trans r1))) (by omega))
  have hl : b.val.length = 64 + 1920 * ρ.K + 64 := by omega
  obtain ⟨c, hc⟩ := commitBytes_of (ρ := ρ) (bytes b.val) (by simpa using hl)
  have parts : ∀ c : Dig × Wraps ρ × Dig, bytes b.val = commitBytes c →
      bytes cm.val = c.1.bytes ∧ bytes sw.val = wraps c.2.1 ∧ bytes nx.val = c.2.2.bytes := fun c e => by
    obtain ⟨p1, p2, p3⟩ := commit_parts c
    rw [← p1, ← p2, ← p3, ← e, hcm, hsw, hnx, a4, a2, r0, hn1]
    simp [bytes_take, bytes_drop]
  refine try_ok _ _ (spec_bind (extend_spec _ _ (by rw [deref_val, hcm]; simp; omega)) fun v hv => ?_)
  rw [bits_at hr, bind_tc_ok]
  refine spec_bind (Usize.mul_spec (by rw [k6, hK]; omega)) fun n3 hn3 =>
    spec_bind (take_wraps _ n3 (by rw [hn3, k6, hK]) c.2.1 (by rw [deref_val, (parts c hc).2.1])) fun w hw =>
    spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v2 h2 => spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v3 h3 =>
    (spec_ok _).2 ((if_pos hl).mpr ⟨rfl, fun c' e => ?_⟩)
  obtain ⟨p1, p2, p3⟩ := parts c' e
  exact ⟨by rw [hv, deref_val, bytes_append, p1], ⟨w, h2, wraps_inj (p2.symm.trans (parts c hc).2.1) ▸ hw⟩, nx, h3, p3⟩
theorem read_commits_spec {row : params.Row} (hr : IsRow row ρ) (l : Slice U16) (v : Slice (alloc.vec.Vec U8))
    (hl : l.val.length = ρ.t) (hv : v.val.length = ρ.t) :
    coordinator.read_commits row l v ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ ⦃ r all => ∃ fine w,
      Verdict ρ.t (fun m => (v.val[m]!).val.length = 64 + 1920 * ρ.K + 64) (fun m => .Party l.val[m]!) fine w ∧ if fine then r = .Ok () ∧
        ∀ c : ℕ → Dig × Wraps ρ × Dig, (∀ m < ρ.t, bytes (v.val[m]!).val = commitBytes (c m)) → Read c ρ.t all else r = .Err w ⦄ := by
  obtain ⟨t2, tn, n5, -, k256, -⟩ := sizes ρ hr.mem
  unfold coordinator.read_commits coordinator.read_commits_loop
  refine spec_bind (try_loop _ _ (fun m => (v.val[m]!).val.length = 64 + 1920 * ρ.K + 64) (fun m => .Party l.val[m]!)
    (fun i (x : coordinator.Commits) => (x.cms.val.length = 64 * i ∧ x.sws.val.length = i ∧ x.next.val.length = i) ∧
      ∀ c : ℕ → Dig × Wraps ρ × Dig, (∀ m < i, bytes (v.val[m]!).val = commitBytes (c m)) → Read c i x) _ _
      (by simp [Read, Kept]) ?_ ?_ ?_) ?_
  · rintro i it it' s w hi e ⟨h1, h2⟩
    have hi : i.val < ρ.t := by simpa [hl] using hi
    unfold coordinator.read_commits_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, if_true]
    refine spec_bind (slice_index _ i (by omega)) fun j hj => spec_bind (slice_index _ i (by omega)) fun a ha =>
      spec_bind (read_commit_spec hr j _ s (i := i.val) (by omega) h1) ?_
    rintro ⟨x, s'⟩ hx
    rw [deref_val, ha] at hx
    split_ifs at hx with c
    · obtain ⟨rfl, hx⟩ := hx
      refine (spec_ok _).2 (.inl ⟨c, _, rfl, ?_, fun d hd => ?_⟩)
      · obtain ⟨d, hd⟩ := commitBytes_of (ρ := ρ) (bytes (v.val[i.val]!).val) (by simpa using c)
        obtain ⟨p1, ⟨_, p2, -⟩, _, p3, -⟩ := hx d hd
        have := congrArg List.length p1
        simp at this
        simp [p2, p3]; omega
      · obtain ⟨p1, ⟨_, p2, q2⟩, _, p3, q3⟩ := hx (d i.val) (hd _ (by omega))
        obtain ⟨u1, u2, u3⟩ := h2 d fun m hm => hd m (by omega)
        exact ⟨by rw [p1, u1, List.range_succ, List.flatMap_append]; simp, p2 ▸ u2.push q2, p3 ▸ u3.push q3⟩
    · subst hx hj; exact (spec_ok _).2 (.inr ⟨c, _, rfl⟩)
  · intro i it it' s w e
    unfold coordinator.read_commits_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  · rintro it it' ⟨s, f, w⟩ e
    unfold coordinator.read_commits_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  · rintro ⟨s, f, w⟩ ⟨a, b⟩
    have e : (Slice.len l).val = ρ.t := by simpa using hl
    rw [e] at a b
    cases f
    · exact (spec_ok _).2 ⟨_, w, a, by simp⟩
    · exact (spec_ok _).2 ⟨_, w, a, by simpa using (b rfl).2⟩
variable {y : group.Group} {g : Group (G φ κ)} {x : coordinator.Session} {t : Desk φ κ}
theorem begin_spec (hr : IsRow y.row ρ) (hg : dig y.gid = g.gid) (s : U16) (hds : Slice (alloc.vec.Vec U8)) (salts : Slice (Array U8 32#usize)) :
    coordinator.Session.begin y s hds salts ⦃ r =>
    ((∀ S : SignerSet (G φ κ), s.val ≠ setNo S.1) → Refuses r .refused) ∧ ∀ S : SignerSet (G φ κ), s.val = setNo S.1 →
      if hds.length ≠ ρ.t ∨ salts.length ≠ ρ.t then Refuses r .refused else
      (judging (listOf S.1) hds.val fun j => (entry hds.val (listOf S.1) j).length ≠ 64).elim
        (Gives r fun z => owned z.2.val = List.zipWith (fun h s => bytes h.val ++ bytes s.val) hds.val salts.val ∧
          IsDesk O g z.1 ⟨0, S, fun j => fix 64 (entry hds.val (listOf S.1) j), 0, 0, [], [], 0, 0, 0, fun _ => true⟩) (Refuses r) ⦄ := by
  obtain ⟨t2, tn, n5, -, k256, -⟩ := sizes ρ hr.mem
  have no : Refuses (.Err .Refused : Res (coordinator.Session × alloc.vec.Vec (alloc.vec.Vec U8))) .refused := ⟨_, rfl, rfl⟩
  unfold coordinator.Session.begin
  refine spec_bind (members_spec s) fun l hl =>
    spec_bind (is_quorum_spec (φ := φ) (κ := κ) hr s _ (by rw [deref_val, hl])) fun q hq => ?_
  cases q
  · exact (spec_ok _).2 ⟨fun _ => no, fun S h => nomatch hq.2 ⟨S, h⟩⟩
  obtain ⟨S, hS⟩ := hq.1 rfl
  have hp : AreParties l.val (listOf S.1) := by rw [AreParties, hl, hS, members_nums (show (G φ κ).n ≤ 16 from n5.trans (by omega))]
  have ll := parties_len hp
  refine spec_mono (P₀ := fun r => if hds.length ≠ ρ.t ∨ salts.length ≠ ρ.t then Refuses r .refused else _) ?_ fun r h =>
    ⟨fun n => absurd hS (n S), fun S' e => by obtain rfl : S = S' := Subtype.ext (setNo_injective (hS.symm.trans e)); exact h⟩
  simp only [if_true]
  by_cases c1 : hds.length = ρ.t
  swap
  · rw [if_pos (by scalar_tac), spec_ok, if_pos (.inl c1)]; exact no
  by_cases c2 : salts.length = ρ.t
  swap
  · rw [if_neg (by scalar_tac), if_pos (by scalar_tac), spec_ok, if_pos (.inr c2)]; exact no
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
  simp only [if_neg (not_or.2 ⟨not_not.2 c1, not_not.2 c2⟩)]
  have c1 : hds.val.length = ρ.t := c1
  refine spec_bind (handles_of_spec hds _ (by rw [deref_val]; omega)) ?_
  rintro r ⟨fine, w, hv, h⟩
  rw [deref_val, ll] at hv h
  refine Rime.Tie.Heard.heard_bind ?_
  rw [judging_of (h := hv) hp fun m hm => by rw [entry_at c1 hm, Rust.bytes_length, not_not]]
  cases fine
  · subst h
    refine try_err _ _ ?_
    dsimp only; rw [residual]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  rw [if_pos rfl] at h
  rw [Verdict, if_pos rfl] at hv
  obtain ⟨x, rfl, hx⟩ := h
  refine try_ok _ _ ?_
  dsimp only
  rw [coordinator.binding, hr.bound]
  simp only [Bool.false_eq_true, if_false, bind_tc_ok]
  refine spec_bind (commit_requests_spec _ salts _ (by simp) (by rw [deref_val, hx.1]; exact c2.symm)) fun out ho =>
    (spec_ok _).2 ⟨_, rfl, ?_, ⟨rfl, by simp, rfl, hg, hS, hp, map_eq hx.1 fun m hm => ?_, by simp, by simp, by simp, by simp, by simp⟩⟩
  · rw [ho, deref_val]
    refine List.ext_getElem (by simp [hx.1, c1]) fun j h1 h2 => ?_
    have hj : j < ρ.t := by simp [hx.1] at h1; omega
    have := hx.2 j hj
    rw [getElem!_pos x.val j (by rw [hx.1]; exact hj), getElem!_pos hds.val j (by omega)] at this
    simp [this]
  · have hm' : m < ρ.t := count S ▸ hm
    dsimp only
    rw [entry_at c1 hm, bytes_fix_self _ (by rw [Rust.bytes_length]; exact hv m hm'), hx.2 m hm']
theorem ready_at (h : IsDesk O g x t) (hg : dig y.gid = g.gid) (k : U8) (v : Slice (alloc.vec.Vec U8)) :
    coordinator.Session.ready_for x y k (Slice.len v) =
    ok (if t.stage ≠ k.val ∨ v.length ≠ ρ.t then .Err .Refused else .Ok ()) := by
  rw [ready_for_eq, if_pos (h.gid.trans hg.symm), ready_spec, h.stage, parties_len h.members]; rfl
theorem range_members (S : SignerSet (G φ κ)) {β : Type} (f : Fin ρ.n → List β) (d : Fin ρ.n) :
    (List.range ρ.t).flatMap (fun m => f ((listOf S.1).getD m d)) = (listOf S.1).flatMap f := by
  rw [← count S, ← List.flatMap_map (g := f)]
  congr 1
  exact List.ext_getElem (by simp) fun m h1 h2 => by rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem]
theorem committed_spec (hr : IsRow y.row ρ) (hg : dig y.gid = g.gid) (R : Links φ κ) (hR : R.desk = IsDesk O) (h : IsDesk O g x t) (v : Slice (alloc.vec.Vec U8)) :
    coordinator.Session.committed x y v ⦃ r x' =>
    AtStage R g t 0 v r x' (fun _ b => ∃ c : Dig × Wraps ρ × Dig, b = commitBytes c)
      (∀ c : Fin ρ.n → Dig × Wraps ρ × Dig, (∀ j ∈ t.S.1, entry v.val (listOf t.S.1) j = commitBytes (c j)) →
        Gives r (fun out => Each out.val (listOf t.S.1) fun j => (c j).2.2.bytes) ∧
          R.desk g x' { t with stage := 1, cm := fun j => (c j).1, sw := fun j => (c j).2.1 }) ⦄ := by
  obtain ⟨t2, tn, n5, -, k256, -⟩ := sizes ρ hr.mem
  have := big; have hK := hr.attempts; have k6 := hr.level.k
  unfold coordinator.Session.committed AtStage
  rw [hR]
  dsimp only
  rw [ready_at h hg, bind_tc_ok]
  by_cases c0 : t.stage ≠ 0 ∨ v.length ≠ ρ.t
  · rw [if_pos (by exact c0)]
    refine try_err _ _ ?_
    dsimp only; rw [residual, bind_tc_ok, spec_ok]; exact (if_pos c0).mpr ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_neg (by exact c0)]
  simp only [if_neg c0]
  obtain ⟨s0, hv⟩ : t.stage = 0 ∧ v.val.length = ρ.t := by simpa using c0
  refine try_ok _ _ (spec_bind (read_commits_spec hr _ v (by rw [deref_val, parties_len h.members]) hv) ?_)
  rintro ⟨r, all⟩ ⟨fine, w, hw, ha⟩
  rw [deref_val] at hw
  refine Rime.Tie.Heard.heard_bind ?_
  rw [judging_of (h := hw) h.members fun m hm => by
    rw [entry_at hv hm, not_not]
    exact ⟨fun e => commitBytes_of _ (by simpa using e), fun ⟨c, e⟩ => by simpa using congrArg List.length e⟩]
  cases fine
  · subst ha
    refine try_err _ _ ?_
    dsimp only; rw [residual, bind_tc_ok]; exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_pos rfl] at ha
  rw [Verdict, if_pos rfl] at hw
  obtain ⟨rfl, ha⟩ := ha
  have d : Fin ρ.n := ⟨0, by omega⟩
  choose c₀ hc₀ using fun m (hm : m < ρ.t) => commitBytes_of (ρ := ρ) (bytes (v.val[m]!).val) (by simpa using hw m hm)
  have a₀ := ha (fun m => if hm : m < ρ.t then c₀ m hm else 0) fun m hm => by rw [dif_pos hm]; exact hc₀ m hm
  refine try_ok _ _ ?_
  dsimp only
  rw [bits_at hr, bind_tc_ok]
  refine spec_bind (Usize.mul_spec (by rw [k6, hK]; omega)) fun n hn =>
    spec_bind (sum_of_spec _ n (by rw [hn, k6, hK]) _ (by rw [deref_val]; exact a₀.2.1)) fun s hs =>
    spec_bind (put_wraps _ (by rw [deref_val]; exact hs) k256) fun sum hsum => (spec_ok _).2 fun c hc => ?_
  have e (m) (hm : m < (listOf t.S.1).length) : bytes (v.val[m]!).val = commitBytes (c (listOf t.S.1)[m]) :=
    (entry_at hv hm).symm.trans (hc _ (mem_at hm))
  obtain ⟨a1, a2, a3⟩ := ha (fun m => c ((listOf t.S.1).getD m d)) fun m hm => by
    rw [List.getD_eq_getElem _ _ (count t.S ▸ hm)]; exact e m _
  have at' (m) (hm : m < (listOf t.S.1).length) : (listOf t.S.1).getD m d = (listOf t.S.1)[m] := List.getD_eq_getElem _ _ hm
  refine ⟨⟨_, rfl, map_eq a3.1 fun m hm => by rw [← at' m hm]; exact a3.2 m (count t.S ▸ hm)⟩,
    rfl, by simp, h.bound, h.gid, h.set, h.members, h.handles, ⟨h.made.1, fun _ => h.made.2 (by omega)⟩,
    ⟨h.passed.1, fun _ => h.passed.2 (by omega)⟩, fun _ => ⟨?_, ?_, a2.1, fun m hm => ?_⟩, by simp, by simp⟩
  · exact a1.trans ((range_members t.S (fun j => (c j).1.bytes) d).trans (members_eq _ _).symm)
  · rw [hsum, Desk.sum, ← sum_list]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm := Finset.mem_range.1 hm
    have hm' : m < (listOf t.S.1).length := count t.S ▸ hm
    have := (hc₀ m hm).symm.trans (e m hm')
    dsimp only
    rw [dif_pos hm, List.getElem?_eq_getElem hm']
    exact wraps_inj ((commit_parts _).2.1.symm.trans (this ▸ (commit_parts _).2.1))
  · rw [← at' m hm]; exact a2.2 m (count t.S ▸ hm)
theorem reveal_spec (hρ : ρ ∈ Estimates.rows) (h : IsDesk O g x t) (ctx msg : Slice U8) (hm : Room msg.length) :
    coordinator.Session.reveal x ctx msg ⦃ r x' => if 255 < ctx.length ∨ t.stage ≠ 1 then Refuses r .refused ∧ IsDesk O g x' t else
      Gives r (fun out => Each out.val (listOf t.S.1) fun j => revealBytes (t.hd j) t.S t.cm t.sum (bytes ctx.val) (bytes msg.val)) ∧
        IsDesk O g x' { t with stage := 2, ctx := bytes ctx.val, msg := bytes msg.val } ⦄ := by
  obtain ⟨t2, tn, n5, -, k256, -⟩ := sizes ρ hρ
  unfold coordinator.Session.reveal
  dsimp only
  by_cases c : 255 < ctx.length
  · rw [if_pos (by scalar_tac), spec_ok]; exact (if_pos (.inl c)).mpr ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_neg (by scalar_tac), ready_spec, bind_tc_ok, h.stage]
  by_cases s1 : t.stage = 1
  swap
  · rw [if_pos (.inl (by exact s1))]
    refine try_err _ _ ?_
    dsimp only; rw [residual, bind_tc_ok, spec_ok]; exact (if_pos (.inr s1)).mpr ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_neg (by simp [s1])]
  simp only [if_neg (not_or.2 ⟨c, not_not.2 s1⟩)]
  obtain ⟨c1, c2, c3, c4⟩ := h.commits s1.ge
  have l1 : x.cms.val.length = 64 * ρ.t := by rw [of_bytes c1, members_eq, row_length, count]
  have l2 : x.sum.val.length = 1920 * ρ.K := by rw [of_bytes c2, wraps_length]
  have l3 : ctx.val.length ≤ 255 := not_lt.1 c
  have l4 : msg.val.length + 2 ^ 22 ≤ Usize.max := hm
  refine try_ok _ _ (spec_bind (to_vec_spec ctx) fun v hv => spec_bind (to_vec_spec msg) fun v1 hv1 => ?_)
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (pack_join_spec _ _ (by simp; omega)) fun t0 h0 => ?_
  have e0 : t0.val.length = 2 + 64 * ρ.t := by simp [h0, l1]
  refine spec_bind (extend_spec _ _ (by rw [deref_val]; omega)) fun t1 h1 => ?_
  have e1 : t1.val.length = 2 + 64 * ρ.t + 1920 * ρ.K := by simp [h1, e0, l2]
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun t2 h2 => spec_bind (extend_spec _ _ (by simp [h2]; omega)) fun t3 h3 =>
    spec_bind (extend_spec _ _ (by simp [h3, h2]; omega)) fun t4 h4 =>
    spec_bind (addressed_spec _ _ (by simp [h4, h3, h2]; omega)) fun out ho => (spec_ok _).2 ⟨⟨_, rfl, ?_⟩,
      rfl, by simp, h.bound, h.gid, h.set, h.members, h.handles, ⟨h.made.1, fun _ => h.made.2 (by omega)⟩,
      ⟨h.passed.1, fun _ => h.passed.2 (by omega)⟩, fun _ => ⟨c1, c2, c3, c4⟩,
      fun _ => ⟨by rw [hv], by rw [hv1], by simp; omega, by simpa using hm⟩, by simp⟩
  have b : byte (UScalar.cast .U8 (Slice.len ctx)) = .ofNat 256 (bytes ctx.val).length := Fin.ext (by simp [UScalar.cast_val_eq])
  show owned out.val = _
  rw [ho, deref_val, deref_val, show (fun a : Array U8 64#usize => bytes a.val ++ bytes t4.val) = (· ++ bytes t4.val) ∘ (bytes ·.val) from rfl,
    ← List.map_map, h.handles, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp, revealBytes, h4, h3, h2, h1, h0, deref_val, bytes_append, bytes_cons, to_slice_val, u16_to_le,
    c1, c2, b, le16_eq, show x.s.val = _ from h.set, List.append_assoc, List.cons_append, List.nil_append]
end Rime.Tie.Seeded.Signing.Coord
