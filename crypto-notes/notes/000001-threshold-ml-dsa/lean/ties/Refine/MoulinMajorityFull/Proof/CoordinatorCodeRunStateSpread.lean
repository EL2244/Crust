import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateList
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateOpen
open Common _root_.Rust MoulinMajority MoulinMajority.Check
open moulin_majority_full.coordinator.Relay.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t tt : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {F : Type} {m : ℕ} [Fact m.Prime] {d : coordinator.Relay} {D : RunState G} {b : Board G}
variable {OpI : open.Opens F} {L : Laws OpI.fieldScalarInst m} {h : Half m} {q' : Bool} {count : ℕ}
open Refine.MoulinMajorityFull.Coordinator.AtRunState'
namespace AtRunState'
theorem symbols_fit {x : Party G → Vals} (u : (fit G.point t.parties t.f x).isSome) (a : ℕ) :
    (fit G.point t.parties t.f fun j => codeword t.f (x j) a).isSome := by
  obtain ⟨c, hc⟩ := fit_isSome.1 u
  exact fit_isSome.2 ⟨fun k => codeword t.f (c k) a, fun j hj => (congrArg (codeword t.f · _) (hc j hj)).trans (map_curve (MoulinMajority.symbolsL _ _) ..)⟩
theorem fit_zero (S : Sided OpI L h q') (ok : G.Ok) (ht : t.Ok) {y : Party G → Bytes} {f}
    (e : fit G.point t.parties t.f (fun j => MoulinMajority.unpack [(q', count)] (y j)) = some f) : (∀ n, h.other (f 0 n)) ∧ ∀ n, count ≤ n → f 0 n = 0 := by
  have hx : Set.InjOn G.point (t.parties : Set (Party G)) := fun a ha b hb e => ((ok.2 t.committee).1.injOn) (ht.1 ha) (ht.1 hb) e
  have hf : t.f + 1 ≤ t.parties.card := by have := f_lt_olds ht; simpa [Task.partyList] using this
  have p (n) (z : ∀ j, (MoulinMajority.unpack [(q', count)] (y j) n).1 = 0) : (f 0 n).1 = 0 :=
    coef_unique (fun j => ((G.point j : ℕ) : Moulin.Fp)) t.parties t.f (injOn_P hx fun a _ => (ok.1 a).2) hf (fun k => (f k n).1) 0 (fun j hj => by
      have := congrArg (·.1) (congrFun (fit_spec e j hj) n)
      simp only [z, curve_apply] at this; simpa [Prod.fst_sum] using this.symm) 0 (Nat.zero_le _)
  have q (n) (z : ∀ j, (MoulinMajority.unpack [(q', count)] (y j) n).2 = 0) : (f 0 n).2 = 0 :=
    coef_unique (fun j => ((G.point j : ℕ) : Fq)) t.parties t.f (injOn_q hx fun a _ => (ok.1 a).2) hf (fun k => (f k n).2) 0 (fun j hj => by
      have := congrArg (·.2) (congrFun (fit_spec e j hj) n)
      simp only [z, curve_apply] at this; simpa [Prod.snd_sum] using this.symm) 0 (Nat.zero_le _)
  refine ⟨fun n => (S.half _).2 ?_, fun n u => Prod.ext (p n fun j => by rw [unpack_zero _ _ u]; rfl) (q n fun j => by rw [unpack_zero _ _ u]; rfl)⟩
  have o (j) := (S.half _).1 (S.other count (y j) n)
  cases q'
  exacts [q n o, p n o]
def spreadOut (t : MoulinMajority.Task G) (n : ℕ × ℕ) (c : ℕ → Vals) : Vals × Vals :=
  (cut n fun k => c (k % (t.f + 1)) (k / (t.f + 1)), skip (ceilDiv n.1 (t.f + 1), ceilDiv n.2 (t.f + 1)) (c 0))
def second (t : MoulinMajority.Task G) (n : ℕ × ℕ) (E : RunState G) : Prg (Last (Vals × Vals) × RunState G) := (RunState.oneRound false .other).run E >>= fun z => match z.1 with
  | .last m => pure (.last m, z.2)
  | .done y => (RunState.after true false).run z.2 >>= fun u => (fit G.point t.parties t.f y.2).elim (halt .fail) fun c => pure (.done (spreadOut t n c), u.2)
theorem spread_run (hi : i ∈ t.parties) (keep sv n xv step) : (lateP role keep sv (openBatched t i n xv 0 step)).run D =
    ((RunState.oneRound true step).run D >>= fun z => match z.1 with
      | .last m => pure (.last m, z.2)
      | .done y => (RunState.after true true).run z.2 >>= fun u => (fit G.point t.parties t.f y.2).elim (halt .fail) fun _ => second t n u.2) := by
  show (lateP role keep sv (.send _ _)).run D = _
  simp only [lateP, runState_send, runState_after, StateT.run_bind]
  refine bind_congr fun ⟨z, E⟩ => ?_
  rcases z with ⟨r, l⟩ | _
  swap; · rfl
  simp only [StateT.run_bind]
  refine bind_congr fun u => ?_
  show (lateP role keep sv (PartySteps.bind (fitted t.parties t.f l) _)).run _ = _
  unfold fitted; cases fit G.point t.parties t.f l
  · rfl
  show (lateP role keep sv (.send _ _)).run _ = _
  simp only [lateP, runState_send, runState_after, StateT.run_bind, hi, decide_true, Option.elim, second]
  refine bind_congr fun ⟨z, E⟩ => ?_
  rcases z with ⟨r, l⟩ | _
  swap; · rfl
  simp only [StateT.run_bind]
  refine bind_congr fun u => ?_
  show (lateP role keep sv (PartySteps.bind (fitted t.parties t.f l) _)).run _ = _
  unfold fitted; cases fit G.point t.parties t.f l <;> rfl
end AtRunState'
variable [X : MoulinMajority.Rust.Ext]
theorem held_fitted (S : Sided OpI L h q') (hc : QuorumFits d.quorum.val t) {k : Cargo} (rows : Slice F) (g : Goods L rows.val)
    (er : rows.val.map L.val = rowsOf h t (fun j => MoulinMajority.unpack [(q', count)] (k.entry t 0 j)) count) (few : count < 2 ^ 22) :
    open.fitted OpI Moulin_majority_fullOpenOpener d rows ⦃ r d' => match fit G.point t.parties t.f fun j => MoulinMajority.unpack [(q', count)] (k.entry t 0 j) with
      | some f => d' = d ∧ ∃ v, r = .Ok v ∧ Goods L v.val ∧ v.val.map L.val = halfRow h (f 0) count
      | none => r = .Err (.Failed .OpenedDegree) ∧ d' = { d with found := d'.found } ∧ toldOf d'.found =
          { toldOf d.found with misfit := (columns t (q', count) fun j => MoulinMajority.unpack [(q', count)] (k.entry t 0 j)).misfit } ⦄ :=
  runState_fitted S hc rows g er (fun _ _ => S.other _ _ _) (fun _ _ u => unpack_zero _ _ u) few
theorem AtRunState'.second_meets (S : Sided OpI L h q') {P : RunState G} (eP : RunStateIn tt d P) {n w x} (hn : h.cnt n = count)
    (la : Stage P .other (.echo w P.l.task.partyList P.l.task.partyList [(q', P.l.task.groups count)] [])) (due : P.due = some x) (ox : ∀ n, h.other (x n))
    (zx : ∀ n, count ≤ n → x n = 0) (few : count < 2 ^ 22) (pos : count ≠ 0) (gl : P.l.task.groups count < 2 ^ 22) (sy : open.Symbols F)
    (ec : sy.count.val = count) (g1 : Goods L (alloc.vec.Vec.val sy.values)) (g2 : (alloc.vec.Vec.val sy.values).map L.val = halfRow h x count) {fs dt}
    (fi : ∀ n kept, List.Forall₂ (FieldIs P.l.task n kept) fs.val [.echo w P.l.task.partyList P.l.task.partyList [(q', P.l.task.groups count)] []])
    (ot : ∀ c ∈ fs.val, c.other_entry.val.length ≤ 4) {k} (err : ∀ x d', k (.Err x, d') = ok (.Err x, d'))
    (go : ∀ y d', k (.Ok y, d') = open.Symbols.open_at OpI Moulin_majority_fullOpenOpener sy d' y 0#usize 0#usize) {R}
    (fin : ∀ vals d' y c g, RunStateIn tt d' (passed X.toTables (P.lively .other) false c g) → Goods L vals.val ∧ vals.val.map L.val = halfRow h y.1 count →
      R (.Ok vals) d' (.done y, passed X.toTables (P.lively .other) false c g)) :
    Meets X.toTables (runStateLine tt) endKind (d.exchange_with fs dt >>= k) (second P.l.task n P) (runStateLine tt d) R := by
  have l1 := la.late
  have gs : groupsN count P.l.task.f = P.l.task.groups count := groupsN_eq_per _ _
  refine send_one eP la (.inl ⟨_, _, rfl⟩) fi ot err fun y d₃ c' b bf ld e₃ => ?_
  obtain ⟨en, b1, b2, b3⟩ := echo_cargo (l := (P.lively .other).l) eP.group.batch la.field (bf.trans la.field.symm) ld.brings
  have hc : QuorumFits d₃.quorum.val P.l.task := e₃.group
  set E' := (landed X.toTables (P.lively .other) false c').2 with hE'
  have pts' : E'.shares = fun j => MoulinMajority.unpack [(q', P.l.task.groups count)] (if j ∈ P.l.task.parties then en j else []) := funext b3
  have rw' : rowsOf h P.l.task (fun j => MoulinMajority.unpack [(q', P.l.task.groups count)] (en j)) (P.l.task.groups count) = rowsOf h P.l.task E'.shares (P.l.task.groups count) :=
    List.flatMap_congr fun j u => by rw [pts']; dsimp only; rw [if_pos (olds_mem.1 u)]
  show Meets _ _ _ _ ((RunState.after true false).run E' >>= fun u => (fit G.point P.l.task.parties P.l.task.f E'.shares).elim _ _) _ _
  rw [after_run (E := E') la.plain (show 17 < P.l.n + 1 by omega), show E'.due = some x from due, show E'.l.task = P.l.task from rfl]
  simp only [go, plain, bind_tc_ok, Option.mem_def, Option.some.injEq, exists_eq_left', open.Symbols.open_at,
    Moulin_majority_fullPrepRunning.quorum]
  refine meets_spec (Out.places hc .Old) fun r hr => ?_
  refine meets_spec (echo_rows S hc ld bf b1 b2 gl hr) fun rows ⟨g, er⟩ => ?_
  have z0 : d₃.found.cheaters.val.length = 0 := by simpa [toldOf, Rust.nats] using congrArg (·.blamed.length) e₃.clear.2.1
  obtain ⟨⟨r, d₄⟩, eo, k1, k2, k3⟩ := spec_imp_exists (runState_opened (y := E'.shares) S hc sy rows g g1 (gs ▸ er.trans rw') g2 ec (fun j n => pts' ▸ S.other _ _ _)
    (fun j n u => pts' ▸ unpack_zero _ _ (gs ▸ u)) ox zx few pos (by omega))
  rw [eo]
  rw [e₃.clear.2.1] at k2
  by_cases z : (P.l.task.partyList.filter fun j => E'.shares j ≠ codeword P.l.task.f x (G.point j)) = []
  · rw [if_pos z] at k3; rw [if_neg (not_not.2 z)]
    obtain ⟨cf, vals, ef, rfl, g3, g4⟩ := k3
    rw [z] at k2
    have cl : d₄.channel.left = [] ∧ toldOf d₄.found = {} ∧ d₄.channel.out = none ∧ d₄.channel.stopped = false := by
      rw [k1]; exact ⟨e₃.clear.1, k2, e₃.clear.2.2⟩
    have ln : runStateLine tt d₃ = runStateLine tt d₄ := by rw [line_clear cl, line_clear e₃.clear, k1]
    simp only [ef, Option.elim]
    rw [ln]
    refine meets_computes (computes_pure _) (fin vals d₄ _ c' _ ⟨⟨k1 ▸ e₃.group, k1 ▸ e₃.sid, k1 ▸ e₃.digest, k1 ▸ e₃.logged, k1 ▸ e₃.kept, k1 ▸ e₃.staged, cl⟩, e₃.under, e₃.late⟩
      ⟨g3, g4.trans (List.map_congr_left fun k u => ?_)⟩)
    rw [spreadOut, h.cut_get, if_pos (hn ▸ List.mem_range.1 u)]
  · rw [if_neg z] at k3; rw [if_pos z]; subst k3
    exact meets_found e₃.clear k1 k2 (by simpa using z) ⟨rfl, rfl⟩ rfl
theorem runState_spread_and_list_meets (S : Sided OpI L h q') (e : RunStateIn tt d D) {step sp li} (count : Usize) {n} (hn : h.cnt n = count.val)
    (la : Stage D step (.batched (nameOf sp) (q', count.val))) (next : ∀ c f, Stage (passed X.toTables (D.lively step) true c f) .other
      (.echo (nameOf li) D.l.task.partyList D.l.task.partyList [(q', D.l.task.groups count.val)] [])) (due : D.due = none) (few : count.val < 2 ^ 22) (pos : count.val ≠ 0)
    (hi : i ∈ D.l.task.parties) (names : Array wire.Name 2#usize) (hnames : names.val = [sp, li]) (points : alloc.vec.Vec F) (none' : points.val = []) (keep sv xv) :
    Meets X.toTables (runStateLine tt) endKind (open.spread_and_list OpI Moulin_majority_fullOpenOpener d names points count)
      ((lateP role keep sv (openBatched D.l.task i n xv 0 step)).run D) (runStateLine tt d) fun r d' v => RunStateIn tt d' v.2 ∧ ∃ vals y c f c' g, r = .Ok vals ∧
        v = (.done y, passed X.toTables ((passed X.toTables (D.lively step) true c f).lively .other) false c' g) ∧ Goods L vals.val ∧
        vals.val.map L.val = halfRow h y.1 count.val := by
  have l1 := la.late
  have big := Out.wide e.group.wide
  let t := D.l.task
  rw [spread_run hi]
  unfold open.spread_and_list open.spread
  have i0 : Array.index_usize names 0#usize = ok sp := by
    obtain ⟨x, a, p⟩ := spec_imp_exists (Array.index_usize_spec names 0#usize (by simp)); rw [a, p]; simp [hnames]
  have i1 : Array.index_usize names 1#usize = ok li := by
    obtain ⟨x, a, p⟩ := spec_imp_exists (Array.index_usize_spec names 1#usize (by simp)); rw [a, p]; simp [hnames]
  simp only [i0, i1, secret.Secret.Insts.CoreOpsDerefDeref.deref, Std.lift, bind_tc_ok, Moulin_majority_fullPrepRunning.carry, Std.bind_assoc_eq, LawfulMonad.bind_assoc]
  refine meets_spec (write_any S e.group.wide _ (by simp [none', Goods]) (by simp [none'])) fun w _ => ?_
  refine meets_spec (vector_of S count) fun v vi => ?_
  refine meets_spec (field_is D.l.task la.plain vi (.inr rfl) _) fun f ⟨fi, ot⟩ => ?_
  rw [if_neg nofun] at fi
  refine send_one e la (.inr ⟨_, _, rfl⟩) fi ot (fun _ _ => by simp only [plain, bind_tc_ok, uncurry_apply_pair]) fun y d' c b bf ld e' => ?_
  obtain ⟨a1, a2⟩ := held_cargo (l := (D.lively step).l) e.group.batch la.field (.inl ⟨_, rfl⟩) (bf.trans la.field.symm) ld.brings
  have hc : QuorumFits d'.quorum.val t := e'.group
  have ff : firstForm (D.lively step).l.fields = (q', count.val) := by rw [la.field]; rfl
  set E := (landed X.toTables (D.lively step) true c).2 with hE
  have pts : E.shares = fun j => MoulinMajority.unpack [(q', count.val)] (c.entry t 0 j) := by rw [← ff]; rfl
  show Meets _ _ _ _ ((RunState.after true true).run E >>= fun u =>
    (fit G.point t.parties t.f fun j => codeword t.f (E.shares j) (G.point D.l.party)).elim _ fun _ => second t n u.2) _ _
  rw [after_run (E := E) la.plain (show 17 < D.l.n + 1 by omega), show E.due = none from due]
  simp only [plain, bind_tc_ok, uncurry_apply_pair, Option.not_mem_none, false_and, exists_false, decide_false, List.filter_false, ne_eq, not_true, if_false,
    Moulin_majority_fullOpenOpener.spread_rows, secret.Secret.new, LawfulMonad.bind_assoc]
  have hl : y.held.val.length = 1 := by simpa [a1] using congrArg List.length ld.held
  refine meets_spec (landed_held_spec y 0#usize (by simp [hl])) fun held eh => ?_
  have eh : owned held.val = t.partyList.map (c.entry t 0) := by
    have := congrArg (·[0]?) (ld.held.trans a1); rw [eh]; show _ = (D.lively step).l.task.partyList.map (c.entry (D.lively step).l.task 0); simpa [hl] using this
  refine meets_spec (held_rows S hc held eh a2 few _ rfl) fun rows ⟨g, er⟩ => ?_
  refine meets_spec (held_fitted S hc (alloc.vec.Vec.deref rows) (by simpa using g) (by simpa using er) few) ?_
  rintro ⟨r, d₂⟩ k
  rw [← pts] at k
  rw [show E.l.task = t from rfl]
  cases ft : fit G.point t.parties t.f E.shares <;> simp only [ft, uncurry_apply_pair] at k
  · obtain ⟨rfl, k1, k2⟩ := k
    simp only [plain, bind_tc_ok, uncurry_apply_pair, show E.form = _ from ff]
    exact meets_found e'.clear k1 (by rw [k2, e'.clear.2.1]; rfl) (columns_ne _ _ _) ⟨rfl, rfl⟩ rfl
  rename_i f₀
  obtain ⟨rfl, vv, rfl, g1, g2⟩ := k
  obtain ⟨ox, zx⟩ := fit_zero S hc.ok hc.batch.1 (y := c.entry t 0) ((congrArg _ pts).symm.trans ft)
  obtain ⟨own, eo⟩ := Option.isSome_iff_exists.1 (symbols_fit (show (fit G.point t.parties t.f E.shares).isSome by rw [ft]; rfl) (G.point D.l.party))
  have gs : groupsN count.val t.f = t.groups count.val := groupsN_eq_per _ _
  have gl : t.groups count.val < 2 ^ 22 := by
    by_contra u; have := PointsSym.lt_groupsN.1 (show count.val < groupsN count.val t.f by omega); nlinarith
  simp only [eo, Option.elim, plain, bind_tc_ok, uncurry_apply_pair, Moulin_majority_fullPrepRunning.quorum, open.symbol_form, open.Symbols.entry,
    secret.Secret.Insts.CoreOpsDerefDeref.deref, LawfulMonad.bind_assoc]
  refine meets_spec (points_groups_spec count _ (by have := f_lt_olds hc.batch.1; have := Out.few hc; rw [hc.is.f]; omega)) fun gn eg => ?_
  rw [hc.is.f, gs] at eg
  refine meets_spec (vector_of S gn) fun v vi => ?_
  refine meets_spec (field_is D.l.task la.plain (eg ▸ vi) (.inl rfl) _) fun f ⟨fi, ot⟩ => ?_
  rw [if_pos rfl] at fi
  have vl : (alloc.vec.Vec.val vv).length = count.val := by simpa [halfRow_length] using congrArg List.length g2
  refine meets_spec (write_any S hc.wide _ (by simpa using g1) (by simpa [vl] using few)) fun w _ => ?_
  let P := passed X.toTables (D.lively step) true c (f₀ 0)
  have eP : RunStateIn tt d₂ P := ⟨⟨e'.group, e'.sid, e'.digest, e'.logged, e'.kept, e'.staged, e'.clear⟩, e'.under, e'.late⟩
  exact second_meets S eP hn (next c _) rfl ox zx few pos gl ⟨vv, count⟩ rfl g1 g2 fi ot
    (fun _ _ => by simp only [plain, bind_tc_ok, uncurry_apply_pair]) (fun _ _ => by simp only [plain, bind_tc_ok, uncurry_apply_pair])
    fun _ _ _ c' g a b => ⟨a, _, _, c, _, c', g, rfl, rfl, b⟩
omit X in
theorem last_landing (hb : ByteBlame.Road.Batch D.l.task) {x y fs c} (F' : D.l.fields = [.toCoordinator D.l.task.partyList [x]]) (bf : b.fields = D.l.fields)
    (last : b.last = true) (lg : b.logged = false) (ld : LandedAt D.l.task y fs b c) :
    y.held.val.map (owned ·.val) = [D.l.task.partyList.map (c.entry D.l.task 0)] ∧ (∀ j ∈ D.l.task.partyList, (c.entry D.l.task 0 j).length = Form.size [x]) ∧
    (RunState.landing b false c.got).run D = match fit G.point D.l.task.parties D.l.task.f fun j => MoulinMajority.unpack [x] (c.entry D.l.task 0 j) with
      | some f => pure (.last (MoulinMajority.pack [x] (f 0)), D)
      | none => found (columns D.l.task x fun j => MoulinMajority.unpack [x] (c.entry D.l.task 0 j)) := by
  obtain ⟨a1, a2⟩ := held_cargo hb F' (.inr ⟨rfl, lg⟩) bf ld.brings
  refine ⟨ld.held.trans a1, a2, ?_⟩
  unfold RunState.landing Cargo.got
  simp only [StateT.run_bind, StateT.run_get, pure_bind, unstow_stow]
  rw [if_neg (not_not.2 ld.brings), last, if_pos rfl, F', show firstForm [Field.toCoordinator D.l.task.partyList [x]] = x from rfl]
  cases fit G.point D.l.task.parties D.l.task.f fun j => MoulinMajority.unpack [x] (c.entry D.l.task 0 j) <;> rfl
end Refine.MoulinMajorityFull.Coordinator
