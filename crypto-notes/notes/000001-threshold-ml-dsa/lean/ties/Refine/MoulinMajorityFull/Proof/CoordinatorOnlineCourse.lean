import Refine.MoulinMajorityFull.Proof.BatchRels
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateOnline
import Refine.MoulinMajorityFull.Proof.CoordinatorOnlineSigs
import Refine.MoulinMajorityFull.Proof.OnlineCourseSig
import Refine.MoulinMajorityFull.Proof.OnlineRun
open Common _root_.Rust MoulinMajority
open moulin_majority_full.coordinator moulin_majority_full.coordinator.Relay.Insts moulin_majority_full.quorum moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
open Refine.MoulinMajorityFull.Audit (Tab IsQ)
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Coordinator.AtRunState' Refine.MoulinMajorityFull.Online
variable [X : MoulinMajority.Rust.Ext]

def Drawn48 (u : OnlineU) : Prop := ∀ τ, ∀ y ∈ u.1 τ, y.c = sampleInBall (X.H y.ct) ∧ y.ct.length = 48
theorem OnlineLaws.drawn {Self S} {I : open.Opener Self} {line p Rel} {At : ℕ → OnlineU → Self → S → Prop} {keep sv member ts}
    (h : OnlineLaws (G := G) I line p Rel At t i keep sv member ts) :
    OnlineLaws I line p Rel (fun k u x s => At k u x s ∧ Drawn48 u) t i keep sv member ts where
  rel k u x s a := h.rel k u x s a.1
  w1 x s fs dt a e d := meets_weaken (h.w1 x s fs dt a.1 e d) (fun _ _ k => k) fun _ _ _ ⟨y, z, r, v, q⟩ => ⟨y, z, r, v, q, a.2⟩
  spend := h.spend
  spreadList x s n xv step count points a e e' e1 e2 q := meets_weaken (h.spreadList x s n xv step count points a.1 e e' e1 e2 q) (fun _ _ k => k)
    fun _ _ _ r => ⟨⟨r.1, a.2⟩, r.2⟩
  picks x s r A mu wt a := by
    obtain ⟨s', b, c⟩ := h.picks x s r A mu wt a.1
    refine ⟨s', ⟨b, fun τ y m => ?_⟩, c⟩
    dsimp only at m
    split_ifs at m
    · cases e : wt τ <;> rw [e] at m
      · cases m
      · obtain ⟨j, -, ct, cc⟩ := Steer.of_steerOf _ _ _ _ _ m
        exact ⟨cc, by rw [ct, Fips.take_length _ (by decide)]⟩
    · cases m
  gv x s xv pick wt count points more a e0 e1 e2 e3 e4 e5 q := meets_weaken (h.gv x s xv pick wt count points more a.1 e0 e1 e2 e3 e4 e5 q) (fun _ _ k => k)
    fun _ _ _ r => ⟨⟨r.1, a.2⟩, r.2⟩
  acc x s xv gv pick wt count points a e e' q := meets_weaken (h.acc x s xv gv pick wt count points a.1 e e' q) (fun _ _ k => k)
    fun _ _ _ ⟨v, y, r1, r2, r3, r4⟩ => ⟨v, y, r1, r2, ⟨r3, a.2⟩, r4⟩
omit X in
theorem last_field (t : MoulinMajority.Task G) (k : Usize) (few : k.val ≤ 32) : (do let f ← last k; signing.one f) ⦃ v =>
    (∀ n, List.Forall₂ (FieldIs t n false) v.val [.toCoordinator t.partyList [(true, 1280 * k.val)]]) ∧ ∀ c ∈ v.val, c.other_entry.val.length ≤ 4 ⦄ := by
  have big := Code.usize_big
  unfold last wire.Field.new signing.one
  simp only [LawfulMonad.bind_assoc]
  refine online_at (fun x : Usize => x.val = 1280) (by unfold fips.LEN_L fips.L fips.N; step*) fun w ew => ?_
  have : w.val * k.val = 1280 * k.val := by rw [ew]
  step as ⟨n, en⟩
  refine spec_bind (vector_values_q_spec n) fun v hv => ?_
  refine spec_bind (new_loop_spec _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)) fun l hl => ?_
  refine spec_bind (field_of_spec _ _) fun f ⟨a, _, _, e, o, fr, to', _⟩ => ?_
  have el : l.val = [v] := by simpa [alloc.vec.Vec.with_capacity, Array.make] using hl
  refine spec_mono (alloc.vec.Vec.push_spec _ f (by simp [alloc.vec.Vec.with_capacity]; omega)) fun r er => ?_
  have er : r.val = [f] := by simpa [alloc.vec.Vec.with_capacity] using er
  rw [er]
  refine ⟨fun _ => .cons ⟨by rw [fr]; rfl, fun _ => by rw [fr, to']; exact ⟨nofun, nofun⟩, a, ?_, o.trans e.symm⟩ .nil, by simp [o, el]⟩
  rw [VecsAre, e, el]; exact .cons (by rwa [en, this] at hv) .nil
omit X in
theorem taken_count {live : List ℕ} (nd : live.Nodup) (y : Vals) :
    (List.range live.length).countP (fun n => (y n).1 = 1) = (live.filter fun τ => (y (live.idxOf τ)).1 = 1).length := by
  rw [filter_eq_map_idx, List.length_map, List.countP_eq_length_filter]
  refine congrArg _ (List.filter_congr fun n m => ?_)
  have := List.mem_range.1 m
  rw [List.getD_eq_getElem _ _ this, nd.idxOf_getElem]
omit X in
theorem meets_congr {X : Tables} {T L β} {line : L → Line} {kind : T → Halt → Prop} {c c' l R} {p : Prg β} (e : c = c') (h : Meets X line kind c' p l R) :
    Meets X line kind c p l R := e ▸ h
theorem online_course' (c : alloc.sync.Arc quorum.Quorum) (t : MoulinMajority.Task G) (start : Array (Array U8 64#usize) 2#usize)
    (w : Signing) (D : RunState G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) (tape : List Inbound) (hc : QuorumFits c.val t)
    (ht : D.l.task = t) (hj : CoordinatorJob X.toTables start (.Signing w) (.session D p ts m)) :
    Meets X.toTables (runStateLine t) Failed
      (do let d ← Relay.new { past := tape } c start.val[0]! start.val[1]!
          carry_on d w)
      (Job.session D p ts m).run (taped ((cargosOf t tape).map Cargo.got))
      fun y d e => ∃ s, y = .Ok s ∧ e = .signed (owned s.val) ∧ leftOf d = {} := by
  subst ht
  obtain ⟨rid, dg, tries, some', st, n17, -, due, seat, hw, nd, lt, s1, s2, kp, rise, k0⟩ := hj
  have small := And.intro s1 s2
  have few : ts.length ≤ 32 := by simpa using (nd.subperm (l₂ := List.range 32) fun τ u => List.mem_range.2 (lt τ u)).length_le
  have old : D.l.party ∈ D.l.task.parties := (Finset.mem_sort _).1 (List.mem_of_mem_head? seat)
  refine meets_weaken (kind := endKind) ?_ (fun _ _ k => endKind_err k) fun _ _ _ r => r
  simp only [Relay.new, nothing, bind_tc_ok]
  generalize ed : ({ channel := { past := tape }, quorum := c, rid := start.val[0]!, digest := start.val[1]!, logged := false, kept := false
                     found := ⟨.new _, .new _, .new _, none⟩ } : coordinator.Relay) = d
  have e : RunStateIn D.l.task d D := ed ▸ ⟨⟨hc, fun _ => rid, fun _ => dg, fun _ => (decide_eq_false (by rw [if_pos k0]; omega)).symm, kp.symm, by simp [st, kp],
    rfl, rfl, rfl, rfl⟩, by simp [kp], by simp [kp]⟩
  rw [show taped ((cargosOf D.l.task tape).map Cargo.got) = runStateLine D.l.task d by rw [line_clear e.clear, ← ed]; simp [Line.start, cargosOf]]
  have run := run_meets Moulin_majority_fullOpenOpener _ _ _ _ _ _ _ _ (fun _ _ _ => True) (runState_running D.l.task D.l.task).core (OnlineLaws.drawn (runState_online_laws D.l.task D some' few old 0)) (x := d) (s := D)
    ⟨⟨e, rfl, by omega, by omega, tries, due, small, rfl, rfl, .inl rfl, nofun, nofun, k0⟩, nofun⟩ rfl (by omega) lt rise (by cases G.params D.l.task.committee <;> rfl) hw
  unfold carry_on
  simp only [plain, bind_tc_ok, Job.run, onlineRun, StateT.run_bind, StateT.run_get, pure_bind, signingHere_eq, lateP_bind, LawfulMonad.bind_assoc]
  refine meets_bind_fun run ?_ fun r d' h k => ?_
  swap
  · obtain ⟨x, rfl⟩ := endKind_err k
    exact ⟨.Err x, by simp only [plain, bind_tc_ok, uncurry_apply_pair], by cases x <;> first | exact k | (rename_i u; cases u <;> exact k)⟩
  rintro r d' ⟨(_ | ⟨taken, pick, wt⟩) | _, E⟩ k
  · obtain ⟨⟨u, a⟩, acc, rfl, em⟩ := k
    have e' : RunStateIn D.l.task d' E := a.elim (·.1.is) (·.1.is)
    simp only [plain, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.is_empty, em, List.isEmpty_nil, if_true]
    exact meets_computes (computes_pure _) ⟨_, rfl, rfl, leftOf_clear e'.clear.1 e'.clear.2.1⟩
  swap; · exact k.elim
  obtain ⟨⟨y, ⟨a, good⟩, ne, tk⟩, acc, rfl, al, each⟩ := k
  dsimp only at a good tk
  have et := a.t
  obtain ⟨pk, wt'⟩ : E.picks = pick ∧ E.wt = wt := a.picks.resolve_left fun z => ne (by
    have z : pick = fun _ => none := z
    rw [tk, z]; simp)
  obtain ⟨op, cnt⟩ := a.opened rfl
  have lv : (ts.filter fun τ => (pick τ).map (·.c) ≠ none) = ts.filter (E.picks · ≠ none) := by rw [pk]; simp
  rw [a.live (by omega), taken_count (nd.filter _), ← tk] at cnt
  have tl : taken.length ≤ 32 := by rw [tk]; exact ((List.length_filter_le ..).trans (List.length_filter_le ..)).trans few
  have pos : taken.length ≠ 0 := mt List.length_eq_zero_iff.1 ne
  have z : E.l.attempts ≠ 0 := by rw [a.attempts]; exact mt List.length_eq_zero_iff.1 some'
  have n5 : E.l.n - E.l.start = 5 := by have := a.n; omega
  have F : E.l.fields = [.toCoordinator E.l.task.partyList [(true, 1280 * taken.length)]] := by
    show (if E.l.attempts = 0 then _ else (onlineRounds E.l.task E.l.attempts _ E.l.taken).getD (E.l.n - E.l.start) []) = _
    rw [if_neg z, n5, cnt]; rfl
  have em : acc.val.isEmpty = false := by cases q : acc.val <;> simp_all
  simp only [plain, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.is_empty, em, Bool.false_eq_true, if_false]
  rw [← LawfulMonad.bind_assoc]
  refine meets_spec (last_field E.l.task acc.len (by simp [al, tl])) fun fs ⟨fi, ot⟩ => ?_
  have lg : d'.logged = false := by rw [a.is.logged (by have := a.late; have := a.n; omega)]; simp [z]
  have hb : Boards X.toTables D.l.task d' fs (.new _) true d'.logged E .other
      { fields := [.toCoordinator E.l.task.partyList [(true, 1280 * taken.length)]], n := d'.channel.taken, word := [], last := true, logged := d'.logged, kept := E.kept } :=
    boards_one a.is.group a.is.under a.is.kept a.is.late (absurd a.plain) a.is.staged F (.inr (.inr ⟨_, rfl⟩)) (.inl ⟨z, a.plain⟩) (by rw [a.is.staged]; split_ifs <;> omega) (by have := a.n; omega) ⟨a.attempts ▸ few, a.small⟩
      (by simp [z, n5]) (by simp [lg, z]) (by simpa [lg, al] using fi _) ot (absurd a.plain)
  set n := taken.length with hn
  let k₁ : core.result.Result link.received.Received End × coordinator.Relay → Result (core.result.Result (secret.Secret (alloc.vec.Vec field.Fq)) End × coordinator.Relay) :=
    fun x => match x.1 with
      | .Ok y => do
        let held ← link.received.Received.impl.held y 0#usize
        let rows ← carry_on_loop0 ⟨0#usize, held.len⟩ held (.new _)
        open.fitted field.Fq.Insts.Moulin_majority_fullOpenOpens Moulin_majority_fullOpenOpener x.2 rows.deref
      | .Err e => ok (.Err e, x.2)
  let k₂ : core.result.Result (secret.Secret (alloc.vec.Vec field.Fq)) End × coordinator.Relay → Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec U8)) End × coordinator.Relay) :=
    fun x => match x.1 with
      | .Ok z => do let s ← carry_on_loop1 ⟨0#usize, acc.len⟩ w.entered w.mu acc z (.new _); ok (.Ok s, x.2)
      | .Err e => ok (.Err e, x.2)
  refine meets_congr (c' := (d'.last fs >>= k₁) >>= k₂) ?_ ?_
  · rw [LawfulMonad.bind_assoc]
    refine bind_congr ?_
    rintro ⟨_ | _, _⟩ <;> simp only [k₁, k₂, plain, bind_tc_ok, uncurry_apply_pair, LawfulMonad.bind_assoc]
    refine bind_congr fun _ => bind_congr fun _ => bind_congr ?_
    rintro ⟨_ | _, _⟩ <;> simp only [plain, bind_tc_ok, uncurry_apply_pair]
  generalize ec : d'.last fs >>= k₁ = c₁
  simp only [w6, lateP, runState_send, StateT.run_bind, LawfulMonad.bind_assoc]
  subst ec
  have few' : 1280 * n < 2 ^ 22 := by omega
  refine meets_bind_fun (last_meets (R := fun r d₂ v => ∃ (z : alloc.vec.Vec field.Fq) (f : Vals), r = .Ok z ∧ v = (.last (MoulinMajority.pack [(true, 1280 * n)] f), E) ∧
    Audit.Tab IsQ z.val (1280 * n) (fun k => (f k).2) ∧ leftOf d₂ = {}) a.is a.plain hb (fun _ _ => rfl) fun y d₂ cg la cr fd l1 l2 l3 => ?_) ?_ fun r d₂ h k => ?_
  · obtain ⟨a1, a2, a3⟩ := last_landing (D := E) a.is.group.batch F F.symm rfl lg la
    have hc₂ : QuorumFits d₂.quorum.val E.l.task := cr ▸ a.is.group
    have clear : d₂.channel.left = [] ∧ toldOf d₂.found = {} ∧ d₂.channel.out = none ∧ d₂.channel.stopped = false := ⟨l1, fd ▸ a.is.clear.2.1, l2, l3⟩
    rw [show E.lively .other = E from rfl, a3]
    have hl : y.held.val.length = 1 := by simpa using congrArg List.length a1
    refine meets_spec (landed_held_spec y 0#usize (by simp [hl])) fun held eh => ?_
    have eh : owned held.val = E.l.task.partyList.map (cg.entry E.l.task 0) := by
      have := congrArg (·[0]?) a1; rw [eh]; simpa [hl] using this
    refine meets_spec (last_rows hc₂ held eh a2 few') fun rows ⟨g, er⟩ => ?_
    obtain ⟨⟨r, d₃⟩, ex, q⟩ := spec_imp_exists (held_fitted sided_q hc₂ (k := cg) rows.deref (by simpa using g) (by simpa using er) few')
    rw [ex]
    cases ft : fit G.point E.l.task.parties E.l.task.f fun j => MoulinMajority.unpack [(true, 1280 * n)] (cg.entry E.l.task 0 j) <;> simp only [ft, uncurry_apply_pair] at q ⊢
    · obtain ⟨rfl, k1, k2⟩ := q
      exact meets_found clear k1 (by rw [k2, clear.2.1]; rfl) (columns_ne _ _ _) ⟨rfl, rfl⟩ rfl
    · obtain ⟨rfl, v, rfl, g1, g2⟩ := q
      have vl : (alloc.vec.Vec.val v).length = 1280 * n := by simpa [halfRow_length] using congrArg List.length g2
      refine meets_computes (computes_pure _) ⟨v, _, rfl, rfl, ⟨vl, fun k hk => ⟨g1 _ (List.getElem_mem hk), ?_⟩⟩, leftOf_clear clear.1 clear.2.1⟩
      have := congrArg (·[k]?) g2
      simp only [halfRow, List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_range (vl ▸ hk), Option.map_some, Option.some_inj] at this
      exact this
  · rintro _ d₂ _ ⟨z, f, rfl, rfl, hz, lf⟩
    simp only [k₂, StateT.run_pure, pure_bind, cnt]
    set zv := MoulinMajority.unpack [(true, 1280 * n)] (MoulinMajority.pack [(true, 1280 * n)] f) with ezv
    obtain ⟨cs, -⟩ := Sigs.signatures_at (X := X.toTables) E p ts m zv fun τ y u => (good τ y (pk ▸ u)).1
    have tk' : ((ts.filter (E.picks · ≠ none)).filter fun τ => (E.opened ((ts.filter (E.picks · ≠ none)).idxOf τ)).1 = 1) = taken := by
      rw [tk, lv, op]
    simp only [tk'] at cs
    intro _
    rw [map_eq_pure_bind]
    rw [cs.bind (f := fun a => pure (Ended.signed a)) (computes_pure _)]
    have one (k) (hk : k < acc.val.length) (sl : Slice field.Fq) (hs : Audit.Tab IsQ sl.val 1280 fun j => (zv (1280 * k + j)).2) :
        signature w.entered.val.key w.mu acc.val[k].1 acc.val[k].2.z.deref sl ⦃ r => r.map (bytes ·.val) = Sigs.one X.toTables E p m zv (taken.getD k 0, k) ⦄ := by
      have hk' : k < taken.length := hk.trans_eq al
      obtain ⟨q, tr, img, y', P, ea, -, ti, py, pw, pi, -, full⟩ := each k hk'
      rw [List.getElem?_eq_getElem hk, Option.some_inj] at ea
      rw [ea]
      refine spec_mono (signature_spec' hw.entered.key w.mu pi full ti.z.deref hs) fun r er => ?_
      rw [er, hw.mu, Sigs.one, List.getD_eq_getElem _ _ hk']
      have nz (v : Vec 5 Fq) (k : Fin (5 * 256)) : nth v k = v k := dif_pos k.isLt
      simp only [pk, wt', py, pw, a.zs, Sigs.kept, nz, KeyInfo.pk]
    obtain ⟨s, es, q⟩ := spec_imp_exists (sign_loop w.entered w.mu acc z (zv := fun k => (zv k).2) (by omega) (al ▸ hz.congr fun k u => by
      rw [ezv, Byte.unpack_pack]; simp [cut, Form.span, span, u]) (g := fun k => Sigs.one X.toTables E p m zv (taken.getD k 0, k)) one)
    refine ⟨_, d₂, by rw [es, bind_tc_ok], rfl, s, rfl, ?_, lf⟩
    rw [q, al, show taken.zipIdx = (List.range n).map fun k => (taken.getD k 0, k) from
        List.ext_getElem (by simp [hn]) fun k h1 _ => by simp [List.getElem?_eq_getElem (show k < taken.length by simpa using h1)], List.filterMap_map]
    rfl
  · obtain ⟨x, rfl⟩ := endKind_err k
    exact ⟨.Err x, rfl, by cases x <;> first | exact k | (rename_i u; cases u <;> exact k)⟩
end Refine.MoulinMajorityFull.Coordinator
