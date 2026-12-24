import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRound
import Refine.MoulinMajorityFull.Proof.CoordinatorPlain
import Refine.MoulinMajorityFull.Proof.PackedShapeCommit
import Refine.MoulinMajorityFull.Proof.ReplayCode
import Rust.MoulinMajorityFull.Funs.Coordinator
open Common MoulinMajority
open MoulinMajority moulin_majority_full.coordinator moulin_majority_full.coordinator.channel
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : _root_.MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {α β : Type}

theorem bind_at {c : Result α} {f : α → Result β} {Q : β → Prop} (P : α → Prop) (h : c ⦃ a => P a ⦄) (u : ∀ a, P a → f a ⦃ b => Q b ⦄) :
    (c >>= f) ⦃ b => Q b ⦄ := spec_bind h u

theorem exec_line (X : Tables) (p : Common.Prog Query Query.Ans α) : ∀ l, Bare l → l.stopped = false → l.out = none →
    match exec X p l with
    | (.ok _, l') => l'.stopped = false ∧ l'.out = none
    | (.stop, l') => l'.out ≠ none → l'.left = none ∧ l'.stopped = true
    | (.spent, l') => l'.out = none := by
  induction p with
  | ret a => exact fun _ _ a b => ⟨a, b⟩
  | draw p k ih => exact fun l => ih _ l
  | ask q k ih =>
    rintro ⟨past, host, made, out, left, stopped⟩ ⟨rfl, hp⟩ rfl rfl
    have host (is make) (hi : ∀ r, is (.got r) = false) : Line.onHost ⟨past, none, made, none, left, false⟩ is make =
        (none, ⟨past, none, made, none, left, true⟩) := by
      rcases past with _ | ⟨a, rest⟩
      · rfl
      · obtain ⟨r, rfl⟩ := hp a (by simp); simp [Line.onHost, hi]
    cases q with
    | fn f => exact ih _ _ ⟨rfl, hp⟩ rfl rfl
    | ora z => exact ih _ _ ⟨rfl, hp⟩ rfl rfl
    | leave m => exact ih _ _ ⟨rfl, hp⟩ rfl rfl
    | spent => exact rfl
    | trade m =>
      rcases past with _ | ⟨a, rest⟩
      · exact fun _ => ⟨rfl, rfl⟩
      · obtain ⟨r, rfl⟩ := hp a (by simp)
        exact ih r ⟨rest, none, made, none, none, false⟩ ⟨rfl, fun a h => hp a (by simp [h])⟩ rfl rfl
    | fresh pu => simp only [exec, Line.fresh]; rw [host _ _ fun _ => rfl]; exact fun h => (h rfl).elim
    | lacks a => simp only [exec, Line.lacks]; rw [host _ _ fun _ => rfl]; exact fun h => (h rfl).elim
    | create a x => simp only [exec, Line.create]; rw [host _ _ fun _ => rfl]; exact fun h => (h rfl).elim
    | filled e => simp only [exec, Line.filled]; rw [host _ _ fun _ => rfl]; exact fun h => (h rfl).elim
    | dec c => simp only [exec, Line.dec]; rw [host _ _ fun _ => rfl]; exact fun h => (h rfl).elim
theorem rel_isSome {β} {r : α → β → Prop} {a b} (h : Option.Rel r a b) : a.isSome = b.isSome := by cases h <;> rfl
theorem taped_bare (tape : List Got) : Bare (taped tape) := ⟨rfl, by simp [Line.start]⟩

theorem join_grows (l : List Told) : ∀ y : Told, y.blamed.length ≤ (l.foldl Told.join y).blamed.length ∧
    (y.misfit ≠ none → (l.foldl Told.join y).misfit ≠ none) ∧ (l.foldl Told.join y).disputes = y.disputes ∧ (l.foldl Told.join y).silent = y.silent := by
  induction l with
  | nil => exact fun _ => ⟨le_rfl, id, rfl, rfl⟩
  | cons a l ih =>
    intro y; obtain ⟨h1, h2, h3, h4⟩ := ih (y.join a)
    refine ⟨le_trans (by simp [Told.join]) h1, fun h => h2 ?_, h3, h4⟩
    cases e : a.misfit <;> simp [Told.join, e, h]
theorem joins_spec (l : List plan.Finding) : ∀ y, ((l.map toldOf).foldl Told.join (toldOf y)).blamed.length ≤ 128 →
    l.foldlM coordinator.join y ⦃ r => toldOf r = (l.map toldOf).foldl Told.join (toldOf y) ⦄ := by
  induction l with
  | nil => exact fun _ _ => (spec_ok _).2 rfl
  | cons a l ih =>
    intro y h
    have := (join_grows (l.map toldOf) ((toldOf y).join (toldOf a))).1
    refine spec_bind (join_spec y a ?_) fun r e => ?_
    · have := this.trans h; simp [Told.join, toldOf, Rust.nats] at this; scalar_tac
    · rw [List.map_cons, List.foldl_cons, ← e] at h ⊢; exact ih r h
theorem join_nil {y z : Told} (h : y.join z = {}) : y = {} := by
  obtain ⟨a, b, c, d⟩ := y
  simp only [Told.join, Told.mk.injEq, List.append_eq_nil_iff, Option.or_eq_none_iff] at h
  rw [h.1.1, h.2.1, h.2.2.1, h.2.2.2.2]
theorem nil_join (y : Told) (p : y.disputes = []) (s : y.silent = []) : Told.join {} y = y := by
  obtain ⟨a, b, c, d⟩ := y; cases p; cases s; simp [Told.join]

theorem after_after (t : _root_.MoulinMajority.Task G) : t.afterCommit.afterCommit = t.afterCommit := after_plain t.after_k
theorem QuorumFits.after (h : QuorumFits c t) {c'} (u : QuorumIs c' t.afterCommit) : QuorumFits c' t.afterCommit := by
  refine ⟨u, h.ok, ⟨Task.Ok.after h.ok h.batch.1, ?_⟩, h.wide⟩
  obtain ⟨S', key, ⟨K, _ | k', w⟩, rfl⟩ := h.batch.form <;> rfl
theorem cargos_append (t : _root_.MoulinMajority.Task G) (l : List Inbound) (y : Option Inbound) :
    cargosOf t (l ++ y.toList) = cargosOf t l ++ (y.map (cargoAt t l.length)).toList := by
  cases y <;> simp [cargosOf, List.zipIdx_append]
variable {ρ : Rels} {A : coordinator.Coordinator} {h : Session G}
theorem board_keeps [Rust.Ext] (e : CoordinatorIs ρ { A with steps := none } { h with live := false }) {s} (hs : A.steps = some s) (live : h.live = true)
    (none' : h.round = none) (fd : h.found = {}) (cr : QuorumFits s.group.val h.job.task)
    (now : h.t = if h.job.task.slots ≠ 0 ∧ 19 ≤ h.opened then h.job.task.afterCommit else h.job.task) (job : ρ.job s.start s.job h.job)
    (tape : cargosOf h.job.task s.tape = h.tape) (held : s.held = []) (noted : h.noted = []) (inq : h.inquiry = none) (rdy : h.ready = none)
    (len : h.tape.length = h.opened) (lg0 : ∀ L ∈ h.log, L.commons.length = h.opened) {y : Outbound} {n} {b : Board G}
    (hb : BoardIs h.job.task n y b) (sound : b.Sound (if b.kept then h.t.afterCommit else h.t)) (op : h.opened = b.n) :
    A.schedule y ⦃ A' => CoordinatorIs ρ A' (h.board b) ∧ A'.readers = A.readers ⦄ := by
  have lt := sound.1
  have kp := hb.late.1
  generalize hT : h.job.task = T at *
  generalize ht' : (if b.kept then h.t.afterCommit else h.t) = t' at sound
  have e' : t' = if b.kept then T.afterCommit else T := by
    rw [← ht', now]; by_cases k : b.kept = true
    · rw [if_pos k, if_pos k]; split_ifs; exacts [after_after T, rfl]
    · rw [if_neg k, if_neg k, if_neg fun u => k (kp.trans (decide_eq_true ⟨u.1, by omega⟩))]
  have plain' (k : b.kept = true) : t'.slots = 0 := by rw [e', if_pos k]; exact T.after_k
  have same (k : ¬ b.kept = true) : t' = h.t ∧ t' = T := ⟨by rw [← ht', if_neg k], by rw [e', if_neg k]⟩
  unfold Coordinator.schedule
  refine bind_at (fun a => QuorumFits a.val t' ∧ (¬ b.kept = true → a = A.quorum)) ?_ fun a ⟨ca, ea⟩ => ?_
  · rw [hb.kept]
    by_cases k : b.kept = true
    swap; · rw [if_neg k]; exact (spec_ok _).2 ⟨(same k).1 ▸ e.group, fun _ => rfl⟩
    have kd := e.group.is.kind
    rw [if_pos k] at ht' ⊢
    simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    by_cases z : h.t.slots = 0
    · rw [Rc.not_packed e.group z]
      simp only [bind_tc_ok, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 ⟨by rw [← ht', after_plain z]; exact e.group, (absurd k ·)⟩
    · rw [show A.quorum.val.kind = .Packed from kd.trans (kindOf_packed.2 z), show task.Kind.Insts.CoreCmpPartialEqKind.eq .Packed .Packed = .ok true by
        simp [task.Kind.Insts.CoreCmpPartialEqKind.eq]]
      simp only [bind_tc_ok, if_true]
      exact spec_bind (MoulinMajorityFull.Packed.commit_kept_spec e.group.is z) fun c' u => (spec_ok _).2 ⟨ht' ▸ e.group.after u, (absurd k ·)⟩
  have hf := hb.fields; have rd := hb.reads
  rw [← e'] at hf rd
  have sh : b.fields = if t'.slots ≠ 0 then t'.rounds.getD b.n [] else codeFields b.fields := by
    have := hb.clear
    by_cases k : b.kept = true
    · have u := of_decide_eq_true (kp.symm.trans k)
      rw [if_neg (by omega)] at this; rwa [if_neg (not_not.2 (plain' k))]
    · rw [(same k).2]
      refine this.trans (if_congr ⟨And.left, fun z => ⟨z, by_contra fun u => k (kp.trans (decide_eq_true ⟨z, by omega⟩))⟩⟩ rfl rfl)
  have tb : List.Forall₂ (Tabled t' b.covers) y.fields.val (codeFields b.fields) := by
    by_cases k : b.kept = true
    swap; · rw [(same k).2]; exact hb.packs
    obtain ⟨l, el, on, -⟩ := sound.2.2
    have un := unpacked (l := l) (el ▸ plain' k)
    have all : ∀ f ∈ codeFields b.fields, Packs f = false := fun f m => un f (on.fields ▸ List.mem_of_mem_filter m)
    have := hb.packs
    generalize y.fields.val = u, codeFields b.fields = v at this all
    induction this with
    | nil => exact .nil
    | @cons c f _ _ _ _ ih =>
      refine .cons ?_ (ih fun f m => all f (by simp [m]))
      have := all f (by simp)
      cases f <;> first | trivial | cases this
  refine bind_at (fun o => o = if y.logged then A.log else none) (by split_ifs <;> simp [*]) fun o eo => ?_
  obtain ⟨F, eF, hF, ef, wd, -⟩ := spec_imp_exists (round_new_spec ca sound y sh hf tb rd hb.word hb.sums.1)
  have lg : (match o with
      | none => ok none
      | some log => do let log1 ← replay.Log.open log (alloc.vec.Vec.deref y.fields); ok (some log1)) ⦃ o' =>
        Option.Rel (LogIs a.val t') o' (if b.logged then h.log.map (·.open b.fields) else none) ∧ (t'.slots ≠ 0 → ∀ L ∈ o', L.fields = y.fields) ⦄ := by
    subst eo
    rw [hb.logged]
    cases g : b.logged
    · exact (spec_ok _).2 ⟨.none, nofun⟩
    have k : ¬ b.kept = true := fun k => by cases g.symm.trans (hb.late.2 k)
    obtain rfl := ea k
    obtain rfl := (same k).1
    have := e.log; have ls := e.logs
    dsimp only at this ls
    generalize A.log = u, h.log = v at this ls
    cases this with
    | none => exact (spec_ok _).2 ⟨.none, nofun⟩
    | @some a L r =>
      have s := (ls L rfl).1
      refine spec_bind (log_open_spec ca r _ (by omega) fun one => ?_) fun a' r' => (spec_ok _).2 ⟨.some r'.1, fun z L m => ?_⟩
      · have n1 : b.n = 1 := by omega
        have cf : codeFields b.fields = b.fields := by
          by_cases z : h.t.slots = 0
          · rw [if_neg (not_not.2 z)] at sh; exact sh.symm
          · rw [if_pos z, n1] at sh; rw [sh]
            obtain ⟨S, key, ⟨K, _ | k, w⟩, u⟩ := ca.batch.form <;> rw [u] at z ⊢ <;> first | exact (z rfl).elim | rfl
        have st := hF.code.fields
        have cv : b.covers = [] := (hb.sums.2 fun m two u => by
          obtain ⟨c, -, s⟩ := forall₂_left st.flip _ (show Field.packed m ∈ (Round.new h.t b).code.b.fields from (show _ ∈ codeFields b.fields from cf.symm ▸ u))
          have z := s.formal.1
          rw [if_pos z, n1] at sh; rw [sh] at u
          obtain ⟨S, key, ⟨K, _ | k, w⟩, v⟩ := ca.batch.form <;> rw [v] at z u <;> first | exact z rfl | simp [Task.rounds] at u; omega).2
        rw [ef] at st
        exact ⟨by simpa [Round.code, Round.new, Board.summed, n1, cf, alloc.vec.Vec.deref] using st, by simpa [cv, cf, alloc.vec.Vec.deref] using tb⟩
      · cases m; exact alloc.vec.Vec.ext _ _ (by simpa [alloc.vec.Vec.deref] using r'.2 z)
  refine spec_bind lg fun o' ⟨ho, fo⟩ => ?_
  refine bind_at (· = a) ((spec_ok _).2 rfl) ?_
  rintro _ rfl
  rw [eF, bind_tc_ok]
  have := e.opened
  step as ⟨k, hk⟩
  simp only [Session.board, ht']
  refine ⟨ca, ⟨e.whole.1, ?_⟩, ?_, .some hF, e.done, ?_, hb.last, by simp at this ⊢; omega, ho, ?_, e.found, by simpa [noted] using e.noted, e.failed,
    by simp [noted], ⟨by simp; omega, e.small.2⟩, e.silent, fun _ => fd, fun _ => Nat.succ_ne_zero _, ?_, ?_, fun z L m F' m' => by cases m'; exact (fo z L m).trans ef.symm⟩
  · have w : h.t = h.whole ∨ h.t = h.whole.afterCommit := e.whole.2
    show t' = h.whole ∨ t' = h.whole.afterCommit
    rw [← ht']; split_ifs
    · exact .inr (w.elim (congrArg Task.afterCommit) fun u => by rw [u, after_after])
    · exact w
  · simp only [hs, hT]
    exact ⟨live, cr, e'.trans (if_congr (by rw [kp, decide_eq_true_eq]; exact and_congr_right fun _ => by omega) rfl rfl), job, tape, held, noted, inq,
      len, rdy⟩
  · have := e.ready; dsimp only at this ⊢; rw [rdy] at this ⊢; generalize A.ready = u at this; cases this; exact .none
  · have := e.inquiry; dsimp only at this ⊢; rw [inq] at this ⊢; generalize A.inquiry = u at this; cases this; exact .none
  · rintro _ ⟨⟩ _
    exact ⟨wd, congrArg (· + 1) op.symm, fun j m tk => nomatch tk⟩
  · intro L m
    dsimp only at m ⊢
    split_ifs at m with g
    · obtain ⟨L₀, m₀, rfl⟩ := Option.map_eq_some_iff.1 m
      have := (e.logs L₀ m₀).1; have := lg0 L₀ m₀; simp [Log.open] at *; omega
    · cases m
variable [X : Rust.Ext]
theorem course_run (law : Courses X ρ) {s : Course} (hc : QuorumFits s.group.val t) {job : Job G} (ht : job.task = t) (hj : ρ.job s.start s.job job)
    (y : Option Inbound) (cl : Clean X.toTables (asked X.toTables job.run.run (taped ((cargosOf t (s.tape ++ y.toList)).map Cargo.got)))) :
    match exec X.toTables job.run.run (taped ((cargosOf t (s.tape ++ y.toList)).map Cargo.got)) with
    | (.spent, _) => True
    | (e, l) => ((e matches .stop) → l.out ≠ none) → s.run y ⦃ r s' => s' = { s with tape := s.tape ++ y.toList, held := s'.held } ∧
        let z := (s'.held.map toldOf).foldl Told.join {}
        match l.out, e with
        | some m, _ => z = {} ∧ l.left = none ∧ ∃ b n, r = .Ok (.Waiting b) ∧ m = some (stow (boardOf t n b))
        | none, .ok (.ok d) => z = {} ∧ l.left = none ∧ ∃ o, r = .Ok (.Done o) ∧ DoneIs ρ o d ∧ ∀ D p, d = .ready D p → D.l.task = t.afterCommit
        | none, .ok (.error _) => l.left = (if z = {} then none else some (some (stow z))) ∧ ∃ x, r = .Err x
        | _, _ => True ⦄ := by
  have m := law G s.group t s.start s.job job (s.tape ++ y.toList) hc ht hj
  replace m := m cl.points
  have k := exec_line X.toTables job.run.run _ (taped_bare ((cargosOf t (s.tape ++ y.toList)).map Cargo.got)) rfl rfl
  have run (r d) (hd : (do let d ← Relay.new { past := s.tape ++ y.toList } s.group s.start.val[0]! s.start.val[1]!
                           carry d s.job) = ok (r, d)) : s.run y = ok (match (generalizing := false) d.channel.out, r with
      | some b, _ => .Ok (.Waiting b) | none, .Ok done => .Ok (.Done done) | none, .Err e => .Err e,
      { s with tape := s.tape ++ y.toList, held := if d.channel.stopped then d.channel.left else d.channel.left ++ [d.found] }) := by
    have i0 : Array.index_usize s.start 0#usize = ok s.start.val[0]! := by
      obtain ⟨x, e, p⟩ := spec_imp_exists (Array.index_usize_spec s.start 0#usize (by simp)); rw [e, p, getElem!_pos _ _ (by simp)]; rfl
    have i1 : Array.index_usize s.start 1#usize = ok s.start.val[1]! := by
      obtain ⟨x, e, p⟩ := spec_imp_exists (Array.index_usize_spec s.start 1#usize (by simp)); rw [e, p, getElem!_pos _ _ (by simp)]; rfl
    simp only [Relay.new, nothing, bind_tc_ok] at hd
    simp only [Course.run, i0, i1, coordinator.run, Relay.new, nothing, hd, Relay.leave, core.mem.replace, Channel.leave, bind_tc_ok,
      uncurry_apply_pair]
    cases d.channel.stopped <;> simp only [Bool.false_eq_true, if_true, if_false] <;> cases d.channel.out <;> cases r <;> rfl
  rcases e : exec X.toTables job.run.run _ with ⟨(x | x) | _ | _, l⟩ <;> rw [e] at m k <;> dsimp only at m k ⊢
  · intro _
    obtain ⟨r, d, hd, rfl, x, rfl⟩ := m
    have st : d.channel.stopped = false := k.1
    have ou : d.channel.out = none := by simpa [runStateLine] using k.2
    rw [run _ _ hd, spec_ok]
    simp [runStateLine, ou, st, leftOf]
  · intro _
    obtain ⟨r, d, hd, rfl, o, rfl, dn, dt, z⟩ := m
    have st : d.channel.stopped = false := k.1
    have ou : d.channel.out = none := by simpa [runStateLine] using k.2
    rw [run _ _ hd, spec_ok]
    have z' := z
    simp only [leftOf, List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at z'
    simpa [runStateLine, ou, st, z, z', dn] using dt
  · intro ho
    obtain ⟨r, d, hd, rfl, -⟩ := m (ho rfl)
    rw [run _ _ hd, spec_ok]
    cases ou : d.channel.out with
    | none => simp [runStateLine, ou]
    | some b =>
      obtain ⟨lf, st⟩ := k (by simp [runStateLine, ou])
      have z : leftOf d = {} := by by_contra n; simp [runStateLine, n] at lf
      have st : d.channel.stopped = true := st
      have z' : (d.channel.left.map toldOf).foldl Told.join {} = {} := by
        rw [leftOf, List.map_append, List.foldl_append] at z; exact join_nil z
      simp only [runStateLine, ou, st, z, z', uncurry_apply_pair, if_true, Option.map_some, true_and]
      exact ⟨rfl, z', b, _, rfl, rfl⟩
omit X in
theorem left_spec (s : Course) (few : ((s.held.map toldOf).foldl Told.join {}).blamed.length ≤ 128) :
    s.left ⦃ y s' => toldOf y = (s.held.map toldOf).foldl Told.join {} ∧ s' = { s with held := [] } ⦄ := by
  unfold Course.left
  refine spec_bind nothing_spec fun y e => ?_
  rw [← e] at few ⊢
  exact spec_bind (joins_spec _ y few) fun r er => (spec_ok _).2 ⟨er, rfl⟩
end Refine.MoulinMajorityFull.Coordinator
