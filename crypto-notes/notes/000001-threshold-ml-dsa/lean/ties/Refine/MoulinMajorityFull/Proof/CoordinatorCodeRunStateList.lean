import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateCargo
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateRun
open MoulinMajority
open MoulinMajority moulin_majority_full.coordinator moulin_majority_full.coordinator.Relay.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t tt : _root_.MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {F : Type} {m : ℕ} [Fact m.Prime] {d : Relay} {D : RunState G} {b : Board G}
variable {OpI : open.Opens F} {L : Laws OpI.fieldScalarInst m} {h : Half m} {q' : Bool} {count : ℕ}
open Refine.MoulinMajorityFull.Coordinator.AtRunState'

structure Stage (D : RunState G) (step : _root_.MoulinMajority.Step) (f : _root_.MoulinMajority.Field G) : Prop where
  (field : (D.lively step).l.fields = [f]) (late : 17 ≤ D.l.n) (start : D.l.start ≤ D.l.n) (few : D.l.n - D.l.start < 31)
  (reply : ¬ (D.l.attempts ≠ 0 ∧ D.l.n - D.l.start = 5)) (small : D.l.attempts ≤ 32 ∧ (D.lively step).l.live ≤ 32 ∧ D.l.taken ≤ 32)
  (plain : D.l.task.slots = 0)
def passed (X : Tables) (D : RunState G) (spread : Bool) (c : Cargo) (f : Vals) : RunState G := let E := (landed X D spread c).2
  { E with l := { E.l with taken := (List.range E.l.live).countP fun n => (f n).1 = 1 }, opened := f, due := if spread then f else none }
namespace AtRunState'
theorem taken_le (X : Tables) (D : RunState G) (s c f) : (passed X D s c f).l.taken ≤ D.l.live := List.countP_le_length.trans (by simp; rfl)
theorem after_run {E : RunState G} (k0 : E.l.task.slots = 0) (late : 17 < E.l.n) (s) {β} (k : Unit × RunState G → Prg β) : ((RunState.after true s).run E >>= k) =
    let names := E.l.task.partyList.filter fun j => ∃ x ∈ E.due, E.shares j ≠ codeword E.l.task.f x (G.point j)
    if names ≠ [] then found { blamed := names.map G.point } else match fit G.point E.l.task.parties E.l.task.f E.shares with
      | some f => k ((), { E with l := { E.l with taken := (List.range E.l.live).countP fun n => (f 0 n).1 = 1 }, opened := f 0
                                  due := if s then f 0 else none })
      | none => found (columns E.l.task E.form E.shares) := by
  unfold RunState.after
  simp only [StateT.run_bind, StateT.run_get, pure_bind, if_neg (show ¬ (E.l.attempts = 0 ∧ E.l.n ≤ if E.l.task.slots = 0 then 17 else 18) by rw [if_pos k0]; omega), if_true]
  split
  · rfl
  · cases fit G.point E.l.task.parties E.l.task.f E.shares <;> rfl
theorem meets_found {X : Tables} {T β} {R} (clear : d.channel.left = [] ∧ toldOf d.found = {} ∧ d.channel.out = none ∧ d.channel.stopped = false) {d'} {y : Told}
    (e : d' = { d with found := d'.found }) (ey : toldOf d'.found = y) (ne : y ≠ {}) (pl : y.disputes = [] ∧ y.silent = [])
    {r : core.result.Result T End} (k : endKind r .fail) : Meets X (runStateLine t) endKind (ok (r, d')) (found y : Prg β) (runStateLine t d) R := fun _ =>
  ⟨r, d', rfl, by rw [e, runStateLine_found ⟨clear.1, clear.2.1, clear.2.2.2⟩ _ (ey ▸ ne) (ey ▸ pl), ey], k⟩
variable [X : Rust.Ext]
theorem vector_of (S : Sided OpI L h q') (n : Usize) : wire.Vector.of OpI.fieldScalarInst n ⦃ v => VecIs v (q', n.val) ⦄ := by
  obtain ⟨bits, hB, eb⟩ := S.bits
  simp only [wire.Vector.of, hB, bind_tc_ok]
  exact spec_bind L.modulus fun md e => (spec_ok _).2 ⟨rfl, eb, e.trans S.modulus⟩
omit X in
theorem single {α} (a : α) (p) : (alloc.slice.Slice.into_vec (Array.make 1#usize [a] p).to_slice).val = [a] := by
  simp [alloc.slice.Slice.into_vec, Array.to_slice, Array.make, alloc.vec.Vec.val]
theorem write_any (S : Sided OpI L h q') (hw : System.Platform.numBits = 64) (s : Slice F) (g : Goods L s.val) (few : s.val.length < 2 ^ 22) :
    wire.write_values OpI.fieldScalarInst s ⦃ _ => True ⦄ := by
  obtain ⟨bits, hB, eb⟩ := S.bits
  have big := Out.wide hw
  have w : width q' ≤ 44 := by unfold width; split_ifs <;> omega
  have : s.val.length * bits.val ≤ 2 ^ 22 * 44 := Nat.mul_le_mul few.le (by omega)
  exact spec_mono (Bits.write_values_spec L hB (by omega) s g (by omega)) fun _ _ => trivial
theorem send_one {T β} (e : RunStateIn tt d D) {step f spread} (la : Stage D step f)
    (kind : (∃ w x, f = .echo w D.l.task.partyList D.l.task.partyList x []) ∨ ∃ w x, f = .batched w x) {fs dt}
    (fi : ∀ n kept, List.Forall₂ (FieldIs D.l.task n kept) fs.val [f]) (ot : ∀ c ∈ fs.val, c.other_entry.val.length ≤ 4)
    {k : core.result.Result link.received.Received End × Relay → Result (core.result.Result T End × Relay)} (err : ∀ x d', k (.Err x, d') = ok (.Err x, d'))
    {g : _ → Prg β} {R} (go : ∀ y d' c (b : Board G), b.fields = [f] → LandedAt D.l.task y fs b c → RunStateIn tt d' (landed X.toTables (D.lively step) spread c).2 →
      Meets X.toTables (runStateLine tt) endKind (k (.Ok y, d')) (g (landed X.toTables (D.lively step) spread c)) (runStateLine tt d') R) :
    Meets X.toTables (runStateLine tt) endKind (d.exchange_with fs dt >>= k) ((RunState.oneRound spread step).run D >>= g) (runStateLine tt d) R := by
  have l1 := la.late
  have hb := boards_one (X := X.toTables) (tt := tt) (d := d) (data := dt) (last := false) (logged := d.logged) e.group e.under e.kept e.late (absurd la.plain) e.staged la.field
    (kind.imp (fun ⟨w, x, u⟩ => ⟨w, _, x, u⟩) .inl) (.inr (by rw [if_pos la.plain]; omega)) (by have := la.few; rw [e.staged]; split_ifs <;> omega) la.start la.small
    (decide_eq_false la.reply).symm ((e.logged (by omega)).trans (decide_eq_decide.2 (by rw [if_pos la.plain]; omega))) (fi _ _) ot (absurd la.plain)
  refine meets_bind (k := fun r d' => k (r, d')) (send_with_meets e (by omega) hb) ?_ fun r d' u q => ?_
  · rintro _ d' _ ⟨y, rfl, fl⟩
    obtain ⟨c, a, e', rfl⟩ := fl.landed rfl (flat_of e hb.1 (.inl la.plain))
    exact go y d' c _ rfl a e'
  · obtain ⟨x, rfl⟩ := endKind_err q
    exact ⟨.Err x, err x d', by cases x <;> first | exact q | (rename_i u; cases u <;> exact q)⟩
omit X in
theorem field_is (t : _root_.MoulinMajority.Task G) (k0 : t.slots = 0) {v nm} {x : Bool × ℕ} (vi : VecIs v x) {r} (hr : r = .Echo nm ∨ r = .Spread nm) (p) :
    wire.Field.of r (alloc.slice.Slice.into_vec (Array.make 1#usize [v] p).to_slice) ⦃ f =>
      let fs := alloc.slice.Slice.into_vec (Array.make 1#usize [f] (by simp)).to_slice
      (∀ n kept, List.Forall₂ (FieldIs t n kept) fs.val [if r = .Echo nm then .echo (nameOf nm) t.partyList t.partyList [x] [] else .batched (nameOf nm) x]) ∧
      ∀ c ∈ fs.val, c.other_entry.val.length ≤ 4 ⦄ := by
  refine spec_mono (field_of_spec _ _) fun f ⟨a1, a2, _, a3, a4, a5, a6, a7⟩ => ?_
  have va : VecsAre f.entry [x] := by rw [VecsAre, a3, single]; exact .cons vi .nil
  replace a4 := a4.trans a3.symm
  simp only [single]
  refine ⟨fun n kept => .cons ?_ .nil, by simp [a4, a3, single]⟩
  rcases hr with rfl | rfl
  · rw [if_pos rfl]; exact ⟨by rw [a5]; rfl, fun _ => by rw [a5, a6]; exact ⟨nofun, nofun⟩, a1, by rw [a2]; rfl, va, a4 ▸ va, by rw [a6, targetParties_zero k0]; rfl, fun _ => a7⟩
  · rw [if_neg nofun]; exact ⟨by rw [a5]; rfl, fun _ => by rw [a5, a6]; exact ⟨nofun, nofun⟩, a1, by rw [a2]; rfl, va, a4, by rw [a6]; rfl, a7, k0⟩
omit X in
theorem columns_ne (t : _root_.MoulinMajority.Task G) (x y) : columns t x y ≠ {} := by simp [columns]
end AtRunState'
variable [X : Rust.Ext]
theorem runState_named_meets (S : Sided OpI L h q') (e : RunStateIn tt d D) {step nm} (more : alloc.vec.Vec U8) (hm : nameOf nm ≠ "gv" → more.val = []) (count : Usize)
    (la : Stage D step (.echo (nameOf nm) D.l.task.partyList D.l.task.partyList [(q', count.val)] [])) (due : D.due = none) (few : count.val < 2 ^ 22)
    (hi : i ∈ D.l.task.parties) (points : alloc.vec.Vec F) (none' : points.val = []) (keep sv xv) :
    Meets X.toTables (runStateLine tt) endKind (open.list_named OpI Moulin_majority_fullOpenOpener d nm more points count)
      ((lateP role keep sv (openChecked D.l.task i xv step)).run D) (runStateLine tt d) fun r d' v => RunStateIn tt d' v.2 ∧ ∃ vals y c, r = .Ok vals ∧
        v = (.done y, passed X.toTables (D.lively step) false c y) ∧ Goods L vals.val ∧ vals.val.map L.val = halfRow h y count.val := by
  have l1 := la.late
  unfold open.list_named
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, Std.lift, bind_tc_ok, core.mem.drop, Moulin_majority_fullPrepRunning.carry]
  refine meets_spec (write_any S e.group.wide _ (by simp [none', Goods]) (by simp [none'])) fun w _ => ?_
  refine meets_spec (vector_of S count) fun v vi => ?_
  refine meets_spec (field_is D.l.task la.plain vi (.inl rfl) _) fun f ⟨fi, ot⟩ => ?_
  rw [if_pos rfl, single] at fi
  rw [single] at ot
  refine meets_spec (field_named_after_spec f more (by cases fi 0 false with | cons a _ => exact a.2.2.1)) fun _ e1 => ?_
  subst e1
  replace fi : ∀ n kept, List.Forall₂ (FieldIs D.l.task n kept) (alloc.slice.Slice.into_vec (Array.make 1#usize [{ f with named := more }] (by simp)).to_slice).val
      [.echo (nameOf nm) D.l.task.partyList D.l.task.partyList [(q', count.val)] []] := fun n kept => by
    rw [single]; cases fi n kept with | cons a _ => exact .cons ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2.1, hm⟩ .nil
  replace ot : ∀ c ∈ (alloc.slice.Slice.into_vec (Array.make 1#usize [{ f with named := more }] (by simp)).to_slice).val, c.other_entry.val.length ≤ 4 := by
    rw [single]; simpa using ot
  have run : (lateP role keep sv (openChecked D.l.task i xv step)).run D = ((RunState.oneRound false step).run D >>= fun z => match z.1 with
      | .last m => pure (.last m, z.2)
      | .done y => (RunState.after true false).run z.2 >>= fun u =>
        (fit G.point D.l.task.parties D.l.task.f y.2).elim (halt .fail) fun f => pure (.done (f 0), u.2)) := by
    show (lateP role keep sv (.send _ _)).run D = _
    simp only [lateP, runState_send, runState_after, StateT.run_bind, hi, decide_true]
    refine bind_congr fun ⟨z, E⟩ => ?_
    rcases z with ⟨r, l⟩ | _
    · simp only [StateT.run_bind]
      refine bind_congr fun u => ?_
      show (lateP role keep sv (PartySteps.bind (fitted D.l.task.parties D.l.task.f l) _)).run _ = _
      unfold fitted; cases fit G.point D.l.task.parties D.l.task.f l <;> rfl
    · rfl
  rw [run]
  refine send_one e la (.inl ⟨_, _, rfl⟩) fi ot (fun _ _ => by simp only [plain, bind_tc_ok, uncurry_apply_pair]) fun y d' c b bf ld e' => ?_
  obtain ⟨en, a1, a2, a3⟩ := echo_cargo (l := (D.lively step).l) e.group.batch la.field (bf.trans la.field.symm) ld.brings
  have hc : QuorumFits d'.quorum.val D.l.task := e'.group
  set E := (landed X.toTables (D.lively step) false c).2 with hE
  have pts : E.shares = fun j => _root_.MoulinMajority.unpack [(q', count.val)] (if j ∈ D.l.task.parties then en j else []) := funext a3
  have fm : E.form = (q', count.val) := by show firstForm (D.lively step).l.fields = _; rw [la.field]; rfl
  have rw' : rowsOf h D.l.task (fun j => _root_.MoulinMajority.unpack [(q', count.val)] (en j)) count.val = rowsOf h D.l.task E.shares count.val :=
    List.flatMap_congr fun j u => by rw [pts]; dsimp only; rw [if_pos (olds_mem.1 u)]
  show Meets _ _ _ _ ((RunState.after true false).run E >>= fun u => (fit G.point D.l.task.parties D.l.task.f E.shares).elim _ _) _ _
  rw [after_run (E := E) la.plain (show 17 < D.l.n + 1 by omega), show E.due = none from due]
  simp only [plain, bind_tc_ok, uncurry_apply_pair, Option.not_mem_none, false_and, exists_false, decide_false, List.filter_false, ne_eq, not_true, if_false]
  unfold open.listed
  simp only [Moulin_majority_fullPrepRunning.quorum, plain, bind_tc_ok]
  refine meets_spec (Out.places hc .Old) fun r hr => ?_
  refine meets_spec (echo_rows S hc ld bf a1 a2 few hr) fun rows ⟨g, er⟩ => ?_
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine meets_spec (runState_fitted (y := E.shares) S hc rows.deref (by simpa using g) (by simpa using er.trans rw') (fun j n => pts ▸ S.other _ _ _)
    (fun j n u => pts ▸ unpack_zero _ _ u) few) ?_
  rintro ⟨r, d₂⟩ k
  rw [show E.l.task = D.l.task from rfl]
  cases ft : fit G.point D.l.task.parties D.l.task.f E.shares <;> simp only [ft, uncurry_apply_pair] at k
  · obtain ⟨rfl, k1, k2⟩ := k
    simp only [plain, bind_tc_ok, uncurry_apply_pair, fm]
    exact meets_found e'.clear k1 (by rw [k2, e'.clear.2.1]; rfl) (columns_ne _ _ _) ⟨rfl, rfl⟩ rfl
  · obtain ⟨rfl, vv, rfl, g1, g2⟩ := k
    simp only [plain, bind_tc_ok, uncurry_apply_pair, secret.Secret.Insts.CoreOpsDerefDeref.deref]
    refine meets_spec (alloc.slice.Slice.to_vec_spec _ _ fun a _ => L.clone a) fun v ev => ?_
    have ev : v.val = alloc.vec.Vec.val vv := by rw [← Plan.deref_val vv, ev]; rfl
    exact meets_computes (computes_pure _) ⟨⟨⟨e'.group, e'.sid, e'.digest, e'.logged, e'.kept, e'.staged, e'.clear⟩, e'.under, e'.late⟩, v, _, c, rfl, rfl, ev ▸ g1, ev ▸ g2⟩
theorem runState_list_meets (S : Sided OpI L h q') (e : RunStateIn tt d D) {step nm} (count : Usize)
    (la : Stage D step (.echo (nameOf nm) D.l.task.partyList D.l.task.partyList [(q', count.val)] [])) (due : D.due = none) (few : count.val < 2 ^ 22)
    (hi : i ∈ D.l.task.parties) (points : alloc.vec.Vec F) (none' : points.val = []) (keep sv xv) :
    Meets X.toTables (runStateLine tt) endKind (open.list OpI Moulin_majority_fullOpenOpener d nm points count)
      ((lateP role keep sv (openChecked D.l.task i xv step)).run D) (runStateLine tt d) fun r d' v => RunStateIn tt d' v.2 ∧ ∃ vals y c, r = .Ok vals ∧
        v = (.done y, passed X.toTables (D.lively step) false c y) ∧ Goods L vals.val ∧ vals.val.map L.val = halfRow h y count.val :=
  runState_named_meets S e (.new _) (fun _ => rfl) count la due few hi points none' keep sv xv
end Refine.MoulinMajorityFull.Coordinator
