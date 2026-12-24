import Refine.MoulinMajorityFull.Proof.BatchRels
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeSession
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeTurn
import Refine.MoulinMajorityFull.Proof.CoordinatorRoundForms
import Refine.MoulinMajorityFull.Proof.KeyShareCommittee
import Refine.MoulinMajorityFull.Proof.OnlinePure
import Refine.MoulinMajorityFull.Proof.QuorumOf
open Refine.MoulinMajorityFull.Online MoulinMajority
open _root_.Rust moulin_majority_full.coordinator moulin_majority_full.quorum moulin_majority_full.signer.session
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G}
variable {ρ : Rels} {h : Session G} {A : coordinator.Coordinator}

theorem old_spec (s : Slice U8) (e : nats s.val = t.partyList.map G.point) (few : t.partyList.length ≤ 128) : signer.session.old s ⦃ v => Placed t.partyList v.val ⦄ := by
  have ln : s.val.length = t.partyList.length := by simpa using congrArg List.length e
  unfold signer.session.old old_loop
  refine Plan.span_loop _ (fun k (v : alloc.vec.Vec signer.session.Party) => v.val = (s.val.take k).map .Old) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' v _ hk nx hv
    have hk : k.val < s.val.length := by simpa using hk
    have vl : v.val.length = k.val := by simp [hv, hk.le]
    simp only [old_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, hx⟩
    step as ⟨v', hv'⟩
    rw [hv', hv, List.take_succ_eq_append_getElem hk, List.map_append, hx]; rfl
  · intro it v nx hv
    simp only [old_loop.body, nx, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [hv, List.take_of_length_le (by simp)]
    exact ⟨by rw [← e, List.map_map]; rfl, by simp⟩
theorem new_spec {a : alloc.sync.Arc quorum.Quorum} (hc : QuorumFits a.val t) (start errand) {job : Job G} (tk : job.task = t) (hj : ρ.job start errand job)
    (lg) {L : Option (Log G)} (hl : Option.Rel (LogIs a.val t) lg L) (e : ∀ x ∈ L, x.sent = [] ∧ x.commons = []) :
    Coordinator.new a { group := a, start, job := errand } lg ⟨false⟩ ⦃ A => A.whole = a ∧ ∀ (b : alloc.sync.Arc quorum.Quorum) u, QuorumFits b.val u → t = u ∨ t = u.afterCommit →
      CoordinatorIs ρ { A with whole := b } { t := t, job := job, log := L, whole := u } ⦄ := by
  unfold Coordinator.new
  simp only [Rc.clone_arc, bind_tc_ok]
  refine spec_bind nothing_spec fun y z => (spec_ok _).2 ⟨rfl, fun b u hb hu => ⟨hc, ⟨hb, hu⟩,
    ⟨rfl, tk ▸ hc, by rw [if_neg (by simp), tk], hj, rfl, rfl, rfl, rfl, rfl, rfl⟩, .none, .none, .none, rfl, rfl, hl, .none, z, rfl, rfl,
    by simp, by simp, rfl, fun _ => rfl, nofun, nofun, fun x m => by simp [e x m], fun _ _ _ => nofun⟩⟩
theorem CoordinatorIs.olds (e : CoordinatorIs ρ A h) : h.t.partyList <+: h.whole.partyList := e.whole.2.elim (· ▸ List.prefix_rfl) (· ▸ after_olds _)
theorem batch_of (y u A) (h : Session G) (s : Slice signer.session.Party) (_ : TurnIs y u) (e : CoordinatorIs ρ A h) (et : h.whole = t)
    (pl : ∃ P, h.t.partyList <+: P ∧ P <+: t.partyList ∧ s.val.map pointOf = P.map G.point) (old : ∀ x ∈ s.val, x matches .Old _) :
    ReadyBatch.Insts.Moulin_majority_fullSignerSessionOutcome.of y (some A) s ⦃ r _ => ∃ a, r = .Ok a ∧ BatchIs ρ t a h ⦄ := by
  obtain ⟨P, ⟨Q, rfl⟩, -, eq⟩ := pl
  have ln : h.t.partyList.length ≤ s.val.length := by have := congrArg List.length eq; simp at this; omega
  have few := e.group.few
  unfold ReadyBatch.Insts.Moulin_majority_fullSignerSessionOutcome.of ReadyBatch.Insts.Moulin_majority_fullSignerSessionOutcome.of_loop
  simp only [plain, bind_tc_ok, uncurry_apply_pair, Coordinator.impl.quorum]
  refine spec_bind (Out.quorum_len e.group) fun n en => ?_
  refine bind_at (fun v => nats v.val = h.t.partyList.map G.point) ?_ fun v ev => ?_
  · refine Plan.span_loop _ (fun k (v : alloc.vec.Vec U8) => nats v.val = (h.t.partyList.take k).map G.point) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
    · intro k it it' v _ hk nx hv
      have u : k.val < h.t.partyList.length := by omega
      have hk : k.val < s.val.length := by omega
      obtain ⟨a, ea, pa⟩ : ∃ a : U8, s.val[k.val] = .Old a ∧ a.val = G.point h.t.partyList[k.val] := by
        have p := congrArg (·[k.val]?) eq
        simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_append_left u, List.getElem?_eq_getElem u,
          Option.map_some, Option.some.injEq] at p
        have o := old _ (List.getElem_mem hk)
        cases q : s.val[k.val] <;> rw [q] at o p <;> first | exact ⟨_, rfl, p⟩ | cases o
      have vl : v.val.length = k.val := by simpa [u.le] using congrArg List.length hv
      simp only [ReadyBatch.Insts.Moulin_majority_fullSignerSessionOutcome.of_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
      step as ⟨x, hx⟩
      rw [hx, ea]
      simp only [old_index, bind_tc_ok]
      step as ⟨v', hv'⟩
      rw [hv', nats_append, hv, List.take_succ_eq_append_getElem u, List.map_append]; simp [nats, pa]
    · intro it v nx hv
      simp only [ReadyBatch.Insts.Moulin_majority_fullSignerSessionOutcome.of_loop.body, nx, bind_tc_ok, uncurry_apply_pair, spec_ok]
      simpa [en] using hv
  · exact (spec_ok _).2 ⟨_, rfl, et, e, ev⟩
theorem online_of (y u) (A : coordinator.Coordinator) (s : Slice signer.session.Party) (ty : TurnIs y u) :
    alloc.vec.VecSignature.Insts.Moulin_majority_fullSignerSessionOutcome.of y (some A) s ⦃ r o => match (match u with | .signed s => some s | .ready => none) with
      | some b => ∃ a, r = .Ok a ∧ a.val.map (fun s => bytes (show alloc.vec.Vec U8 from s).val) = b | none => o = some A ∧ ∃ x, r = .Err x ⦄ := by
  unfold alloc.vec.VecSignature.Insts.Moulin_majority_fullSignerSessionOutcome.of
  cases y <;> cases u <;> first | exact ty.elim | exact (spec_ok _).2 ⟨rfl, _, rfl⟩ | skip
  rename_i v b
  refine bind_at (fun r => r.val = v.val) ?_ fun r er => (spec_ok _).2 ⟨r, rfl, by rw [er]; exact ty⟩
  unfold alloc.vec.VecSignature.Insts.Moulin_majority_fullSignerSessionOutcome.of_loop
  refine Plan.span_loop (σ := alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec signer.values.Signature) _ (fun k y => y.1.val.length = v.val.length ∧
    y.1.val.drop k = v.val.drop k ∧ y.2.val = v.val.take k) _ 0#usize v.len (v, .new _) (by simp) (by simp) ?_ ?_
  · rintro k it it' ⟨w, r⟩ _ hk nx ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hk : k.val < v.val.length := by simpa using hk
    have := v.property
    have wk : w.val[k.val]'(by omega) = v.val[k.val] := by
      have := congrArg (·[0]?) h2
      simp only [List.getElem?_drop, Nat.add_zero] at this
      rwa [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hk, Option.some_inj] at this
    have rl : r.val.length = k.val := by rw [h3, List.length_take]; omega
    simp only [alloc.vec.VecSignature.Insts.Moulin_majority_fullSignerSessionOutcome.of_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨z, back, hz, hback⟩
    step as ⟨r', hr'⟩
    refine ⟨by simp [hback, h1], ?_, by rw [hr', h3, List.take_succ_eq_append_getElem hk, hz, wk]⟩
    rw [hback, alloc.vec.Vec.set_val_eq, List.drop_set_of_lt (by omega), ← List.drop_drop, h2, List.drop_drop]
  · rintro it ⟨w, r⟩ nx ⟨-, -, h3⟩
    simp only [alloc.vec.VecSignature.Insts.Moulin_majority_fullSignerSessionOutcome.of_loop.body, nx, bind_tc_ok, uncurry_apply_pair, spec_ok]
    simpa using h3
theorem whole_array (x : Array U8 64#usize) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) x () ⦃ s => s.val = x.val ⦄ :=
  (spec_ok _).2 (by simp)
variable [X : MoulinMajority.Rust.Ext]
theorem open_ref (law : Courses X ρ) {Out} (I : Outcome Out) (e : CoordinatorIs ρ A h) (v : alloc.vec.Vec signer.session.Party) (pl : Placed h.t.partyList v.val) :
    Ref X.toTables (Session.«open» I A v) h.opening fun r o =>
      match o with | some h' => ∃ s, r = .Ok s ∧ SessionIs ρ h.whole s h' | none => ∃ x, r = .Err x := by
  refine ref_map fun l z rn cl => ?_
  unfold Session.«open»
  refine spec_bind (turn_ref law e l z rn cl) ?_
  rintro ⟨r, A'⟩ ⟨e', ⟨et, st⟩, k⟩
  have pl' : (∃ P, z.2.t.partyList <+: P ∧ P <+: h.whole.partyList ∧ v.val.map pointOf = P.map G.point) ∧ ∀ x ∈ v.val, x matches .Old _ :=
    ⟨⟨_, st.elim (· ▸ List.prefix_rfl) (· ▸ after_olds _), e.olds, pl.1⟩, pl.2⟩
  obtain ⟨_ | _ | u, h'⟩ := z
  · obtain ⟨x, rfl⟩ := k
    obtain ⟨x', ex⟩ := from_end (T := signer.session.Session Out) x
    simp only [plain, bind_tc_ok, uncurry_apply_pair, ex]; exact (spec_ok _).2 ⟨_, rfl⟩
  · cases k; simp only [plain, bind_tc_ok, uncurry_apply_pair]; exact (spec_ok _).2 ⟨_, rfl, et, A', rfl, e', pl'⟩
  · obtain ⟨y, rfl, -⟩ := k
    simp only [plain, bind_tc_ok, uncurry_apply_pair]; exact (spec_ok _).2 ⟨_, rfl, et, A', rfl, e', pl'⟩
theorem attempts_spec (e : CoordinatorIs (coordinatorRels X.toTables) A h) : A.attempts ⦃ v => nats v.val = h.attempts ⦄ := by
  unfold Coordinator.attempts Session.attempts
  have r := e.ready
  generalize A.ready = u, h.ready = u' at r
  cases r with
  | none => exact (spec_ok _).2 rfl
  | @some a y r =>
    obtain ⟨⟨-, -, ti, rest⟩, -⟩ := r
    have few : a.attempts.attempts.val.length ≤ 32 := by tauto
    refine spec_mono (Online.left_spec ti (by omega)) fun v ev => ?_
    obtain ⟨n, en⟩ := Nat.exists_eq_add_of_le few
    rw [ev, Option.elim_some, en, List.range_add, List.filter_append, List.filter_eq_nil_iff (l := List.map _ _) |>.2, List.append_nil]
    · exact List.filter_congr fun τ _ => by cases y.2.image τ <;> rfl
    · intro τ m
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 m
      have := (ti.held (a.attempts.attempts.val.length + x)).2
      simpa [Option.isSome_iff_ne_none] using this
theorem online_ref (e : CoordinatorIs (coordinatorRels X.toTables) A h) (ts m : Slice U8) (few : ts.val.length ≤ 32) (hm : m.val.length < 2 ^ 60) :
    Ref X.toTables (A.signing ts m) (h.sign (nats ts.val) (bytes m.val)) fun r z => CoordinatorIs (coordinatorRels X.toTables) r.2 z.2 ∧ (z.2.t = h.t ∧ z.2.whole = h.whole) ∧
      match z.1 with
      | some (w, o) => ∃ B y, r.1 = .Ok (B, y) ∧ CoordinatorIs (coordinatorRels X.toTables) B w ∧ (w.t = h.t ∧ w.whole = h.whole) ∧ bytes y.val = o
      | none => z.2 = h ∧ ∃ x, r.1 = .Err x := by
  have big := Out.wide e.group.wide
  unfold Coordinator.signing Session.sign
  simp only [plain, bind_tc_ok, e.failed]
  have r := e.ready
  cases u : A.ready <;> cases u' : h.ready <;> rw [u, u'] at r <;> cases r
  · refine ref_pure ?_
    split_ifs <;> exact (spec_ok _).2 ⟨e, ⟨rfl, rfl⟩, rfl, _, rfl⟩
  rename_i a y r
  obtain ⟨D, p⟩ := y
  obtain ⟨⟨rid, dg, ti, short, n17, due, seat, k0, small⟩, tk⟩ := r
  dsimp only at rid dg ti short n17 due seat k0 small tk ⊢
  by_cases f : h.failed = true
  · rw [if_pos f, if_pos (.inl f)]; exact ref_pure ((spec_ok _).2 ⟨e, ⟨rfl, rfl⟩, rfl, _, rfl⟩)
  rw [if_neg f]
  refine ref_code (counted_spec ts (by omega)) fun b eb => ref_code (take_spec ti true b.deref m) ?_
  rintro ⟨r, rest⟩ k
  have lt := nats_lt ts.val
  by_cases good : nats ts.val ≠ [] ∧ (nats ts.val).Pairwise (· < ·) ∧ ∀ τ ∈ nats ts.val, p.image τ ≠ none
  swap
  · rw [if_pos (.inr good)]
    rw [if_neg] at k
    · obtain ⟨rfl, rfl⟩ := k
      simp only [plain, bind_tc_ok, uncurry_apply_pair]
      exact ref_pure ((spec_ok _).2 ⟨by rw [← u]; exact e, ⟨rfl, rfl⟩, rfl, _, rfl⟩)
    · rintro ⟨-, ne, im⟩
      cases q : risingIn (bytes b.deref.val) with
      | none => rw [q] at ne; exact ne rfl
      | some l =>
        obtain ⟨ri, el⟩ := risingIn_eq_some.1 q
        obtain rfl : l = nats ts.val := counted_inj ri.2.2 lt (by rw [el, Plan.deref_val, eb])
        rw [q] at ne im
        exact good ⟨ne, ri.2.1, fun τ m => Option.isSome_iff_ne_none.1 (im τ m)⟩
  have q : risingIn (bytes b.deref.val) = some (nats ts.val) := risingIn_eq_some.2 ⟨⟨by simp; omega, good.2.1, lt⟩, by rw [Plan.deref_val, eb]⟩
  simp only [q, Option.getD_some] at k
  rw [if_pos ⟨trivial, good.1, fun τ m => Option.isSome_iff_ne_none.2 (good.2.2 τ m)⟩] at k
  obtain ⟨w, rfl, hw, ti', same⟩ := k
  rw [if_neg (by simp only [f]; simpa using good)]
  refine ref_compute (Lifted.computes_hashAt _ _) (ref_pure ?_)
  simp only [plain, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (whole_array _) fun s1 e1 => ?_
  step as ⟨s3, e3⟩
  refine spec_bind (Code.hashed_spec (spells_toStr _ (by decide +kernel)) s3) fun x ex => ?_
  refine spec_bind (whole_array _) fun s4 e4 => ?_
  step as ⟨s6, e6⟩
  have p6 : parts s6.val = [D.l.sid, counted (nats ts.val), bytes m.val] := by simp [e6, parts, e4, ← rid, eb, Array.make]
  have bl : b.val.length ≤ 33 := by have := congrArg List.length eb; rw [counted_length] at this; simp at this; omega
  have rl : D.l.sid.length = 64 := by simp [← rid]
  refine spec_bind (encode_spec' s6 (by rw [p6, ← eb]; intro z mz; simp at mz; rcases mz with rfl | rfl | rfl <;> simp <;> omega)
    (by rw [p6, ← eb]; simp [Code.roomOf_cons, Code.roomOf]; omega)) fun s7 e7 => ?_
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨o, eo⟩
  simp only [channel.Course.new, bind_tc_ok]
  have fl : A.failed = ⟨false⟩ := by have := e.failed; cases v : A.failed; simp_all
  rw [fl]
  refine spec_bind (new_spec (ρ := coordinatorRels X.toTables) e.group _ (.Signing w) (job := .session { D with l := { D.l with
      digest := X.hashed "sign" [D.l.digest, counted (nats ts.val), bytes m.val], start := D.l.n, attempts := (nats ts.val).length }, past := [], kept := false } p (nats ts.val) (bytes m.val)) tk
    ⟨by simpa [Array.make] using rid, by simpa [Array.make, e3, parts, e1, dg, eb] using ex, rfl, good.1, rfl, n17, rfl, due, seat, hw,
      good.2.1.imp ne_of_lt, fun τ m => by
        obtain ⟨_, u⟩ := (ti.held τ).2 (Option.isSome_iff_ne_none.2 (good.2.2 τ m))
        exact (List.getElem?_eq_some_iff.1 u).1.trans_le short, small.1, small.2, rfl, good.2.1, k0⟩ none .none nofun)
    fun B hB => ?_
  have st := e.steps
  rcases v : A.steps with _ | s <;> rw [v] at st
  swap; · exact nomatch u'.symm.trans st.2.2.2.2.2.2.2.2.2
  refine (spec_ok _).2 ⟨⟨e.group, e.whole, st, e.round, e.done, .some ⟨⟨rid, dg, ti', same.le.trans short, n17, due, seat, k0, small⟩, tk⟩, e.last, e.opened, e.log, e.inquiry,
      e.found, e.noted, by simpa using f, e.parties, e.small, e.silent, e.fresh, e.begun, e.open', e.logs, e.fields⟩, _, o, rfl, hB.2 _ _ e.whole.1 e.whole.2, ?_⟩
  rw [← p6, ← e7, ← Plan.deref_val s7, eo]
theorem opens_ref (law : Courses X (coordinatorRels X.toTables)) (k : Kit G) (j₀ : MoulinMajority.Party G) (key) {r} (e : BatchIs (coordinatorRels X.toTables) t r h) {n m}
    (hn : n ≤ 32) (hm : m.length < 2 ^ 60) : Ref X.toTables ((code j₀).opens r n m) ((model (G := G) k.K key).opens h n m)
    fun a b => Option.Rel (fun a b => SessionIs (coordinatorRels X.toTables) t a.1 b.1 ∧ a.2 = b.2) a.1 b.1 ∧ BatchIs (coordinatorRels X.toTables) t a.2 b.2 := by
  obtain ⟨rfl, e, seats⟩ := e
  have big := Out.wide e.group.wide
  have tl : h.attempts.length ≤ 32 := by unfold Session.attempts; cases h.ready <;> simp; exact (List.length_filter_le ..).trans (by simp)
  simp only [code, model, usizeOf, if_pos (show n ≤ Usize.max by omega), bind_tc_ok]
  generalize ec : (⟨BitVec.ofNat _ n⟩ : Usize) = cn
  have ecn : cn.val = n := by
    rw [← ec]; show (BitVec.ofNat _ n).toNat = n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp [UScalarTy.numBits, e.group.wide]; omega)]
  refine ref_code (vec_spec m (by omega)) fun w ew => ?_
  unfold ReadyBatch.signing_on
  simp only [LawfulMonad.bind_assoc]
  refine ref_code (attempts_spec e) fun v ev => ?_
  have vl : v.val.length = h.attempts.length := by rw [← ev, nats_length]
  refine ref_code (P := fun x : Usize => x.val = min n v.val.length) (by split_ifs <;> simp only [spec_ok] <;> scalar_tac) fun x ex => ?_
  refine ref_code (P := fun s : Slice U8 => s.val = v.val.take x.val) (by step as ⟨s, hs⟩; simpa using hs) fun s es => ?_
  have ns : nats s.val = h.attempts.take n := by rw [es, ← ev, ex]; simp [nats, List.map_take, List.take_eq_take_iff]
  have on := online_ref e s w.deref (by simp [es]; omega) (by rw [Plan.deref_val, ← bytes_length, ew]; exact hm)
  rw [ns, Plan.deref_val, ew] at on
  refine ref_bind on ?_
  rintro ⟨y, A'⟩ ⟨o, h'⟩ ⟨e', et, q⟩
  have bt : BatchIs (coordinatorRels X.toTables) h.whole { r with coordinator := A' } h' := ⟨et.2, e', et.1 ▸ seats⟩
  rcases o with _ | ⟨u, o⟩
  · obtain ⟨rfl, x, rfl⟩ := q
    obtain ⟨x', ex⟩ := from_end (T := signer.session.Session (alloc.vec.Vec signer.values.Signature) × signer.values.Opening) x
    simp only [plain, bind_tc_ok, uncurry_apply_pair, ex]; exact ref_pure ((spec_ok _).2 ⟨.none, bt⟩)
  obtain ⟨B, z, rfl, hB, ut, rfl⟩ := q
  simp only [plain, bind_tc_ok, uncurry_apply_pair, LawfulMonad.bind_assoc]
  refine ref_code (old_spec _ (by rw [Plan.deref_val]; exact seats) e.group.few) fun pv pl => ref_map fun l z' rn cl => ?_
  refine spec_bind (open_ref law _ hB pv (ut.1 ▸ pl) l z' rn cl) fun r' q => ?_
  cases z' with
  | none => obtain ⟨x, rfl⟩ := q; simp only [plain, bind_tc_ok]; exact (spec_ok _).2 ⟨.none, bt⟩
  | some h'' => obtain ⟨s', rfl, hs⟩ := q; simp only [plain, bind_tc_ok]; exact (spec_ok _).2 ⟨.some ⟨ut.2 ▸ hs, rfl⟩, bt⟩
omit X in
theorem complaint_spec {r : signer.session.ReadyBatch} (e : BatchIs ρ t r h) (a : U8) (w : Slice U8) : r.complaint a w ⦃ y r' =>
    let z := ((h.party a.val).bind (h.takeLast · (bytes w.val))).elim (none, h) fun y => (some y.2.found, { y.2 with found := {} })
    (match y with | .Ok y => some (toldOf y) | .Err _ => none) = z.1 ∧ BatchIs ρ t r' z.2 ⦄ := by
  obtain ⟨rfl, e, seats⟩ := e
  unfold ReadyBatch.complaint
  refine spec_bind (old_spec _ (by rw [Plan.deref_val]; exact seats) e.group.few) fun v pl => ?_
  refine spec_bind (place_of_spec _ (by rw [Plan.deref_val]; exact pl) a) fun y k => ?_
  simp only [Session.party]
  cases q : h.t.partyList.find? (G.point · = a.val) <;> rw [q] at k
  · subst k; simp only [plain, bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, rfl, e, seats⟩
  obtain ⟨p, rfl, hp⟩ := k
  simp only [plain, bind_tc_ok, Option.bind_some]
  refine spec_bind (take_last_spec e hp w) ?_
  rintro ⟨y, A'⟩ k
  cases q' : h.takeLast _ (bytes w.val) <;> rw [q'] at k
  · obtain ⟨rfl, rfl⟩ := k; exact (spec_ok _).2 ⟨rfl, rfl, e, seats⟩
  · obtain ⟨e', ⟨et, ew⟩, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := k
    all_goals
      refine spec_bind (found_spec e') ?_
      rintro ⟨f, A''⟩ ⟨ef, e''⟩
      exact (spec_ok _).2 ⟨congrArg some ef, ew, e'', et ▸ seats⟩
end Refine.MoulinMajorityFull.Coordinator
