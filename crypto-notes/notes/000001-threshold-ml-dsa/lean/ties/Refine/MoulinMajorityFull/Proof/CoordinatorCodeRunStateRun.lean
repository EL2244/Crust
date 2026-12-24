import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunState
open MoulinMajority
open moulin_majority_full.coordinator.Relay.Insts moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t tt : MoulinMajority.Task G} {c : quorum.Quorum}
open Refine.MoulinMajorityFull.Coordinator.AtRunState'

def RunStateAt (tt t : MoulinMajority.Task G) (d : coordinator.Relay) (D : RunState G) : Prop := RunStateIn tt d D ∧ D.l.task = t ∧ D.l.n ≠ 0 ∧ D.l.start ≤ D.l.n
def RunStateRound (X : Tables) (tt : MoulinMajority.Task G) (fs : alloc.vec.Vec wire.Field) (dt : alloc.vec.Vec (alloc.vec.Vec U8)) (D : RunState G) (_ : Message G)
    (_ : Finset (Party G)) (_ _ : Bool) (step : MoulinMajority.Step) : Prop := ∃ b, Computes X (D.lively step).boarding b ∧ b.Sound D.l.task ∧
  BoardIs tt b.n ⟨fs, dt, false, decide (D.l.attempts = 0 ∧ D.l.n ≤ if D.l.task.slots = 0 then 16 else 17), D.kept⟩ b ∧
  (∀ c ∈ fs.val, c.other_entry.val.length ≤ 4) ∧ (∀ c ∈ fs.val, c.entry.val.length ≤ 5) ∧ (D.l.task.slots = 0 ∨ D.l.start = 0 ∧ (D.l.n < 2 ∨ 10 < D.l.n))
def RunStateOut (X : Tables) (t : MoulinMajority.Task G) (fs : alloc.vec.Vec wire.Field) (ld : Received) (D' : RunState G) (y : Landing G) : Prop :=
  ∃ (D : RunState G) (b : Board G) (c : Cargo) (spread : Bool), D.l.task = t ∧ Computes X D.boarding b ∧ b.Sound t ∧ LandedAt t ld fs b c ∧ y.n = D.l.n ∧
    y.x = cutCommon D.l c.common ∧ (.done (y.r, y.lst), D') = landed X D spread c
variable [X : MoulinMajority.Rust.Ext]
theorem Flew.landed {D : RunState G} {spread step fields b y d' v} (last : b.last = false) (h : Flew X.toTables tt D spread step fields b y d' v)
    (f : Flat tt b) : ∃ c, LandedAt D.l.task y fields b c ∧ RunStateIn tt d' v.2 ∧ v = AtRunState'.landed X.toTables (D.lively step) spread c := by
  obtain ⟨c, r, la, e, -, cp⟩ := h
  exact ⟨c, la.plain f, e, computes_eq cp (computes_landed (D := D.lively step) last la.brings spread)⟩
omit X in
theorem RunStateRound.boards {X : Tables} {d D fs dt y e li sp step} (a : RunStateAt tt t d D) (h : RunStateRound X tt fs dt D y e li sp step) :
    ∃ b, Boards X tt d fs dt false d.logged D step b ∧ Flat tt b := by
  obtain ⟨e, -, n, st⟩ := a; obtain ⟨b, cb, sd, bi, ot, en, fl⟩ := h
  refine ⟨b, ⟨cb, sd, ?_, st, ot, en⟩, flat_of e cb fl⟩
  obtain ⟨w, -, eb⟩ := boarding_eq cb
  rw [e.logged n, e.kept, show d.channel.taken = b.n by rw [eb]; exact e.staged]; exact bi
theorem runState_running (tt t : MoulinMajority.Task G) : RunningIs X.toTables Moulin_majority_fullPrepRunning (runStateLine tt) role (RunStateAt tt t) (·.l.sid) (·.l.task) false
    (RunStateRound X.toTables tt) (RunStateOut X.toTables t) fun _ _ y => y = [] where
  carry d D fs dt _ _ _ spread step := by
    rintro a h
    obtain ⟨b, hb, ft⟩ := h.boards a
    obtain ⟨e, rfl, n, st⟩ := a
    obtain ⟨cb, sd, bi, -⟩ := id hb
    have m := send_with_meets e n (spread := spread) hb
    show Meets _ _ _ (d.exchange_with fs dt) ((RunState.head spread step).run D) _ _
    rw [RunState.head, StateT.run_bind, show d.exchange_with fs dt = d.exchange_with fs dt >>= fun x => ok (x.1, x.2) from (bind_pure _).symm]
    refine meets_bind m ?_ fun r d' h q => ⟨r, rfl, q⟩
    rintro _ d' _ ⟨y, rfl, fl⟩
    obtain ⟨c, la, e', rfl⟩ := fl.landed bi.last.symm ft
    exact meets_computes (computes_pure _) ⟨⟨e', rfl, Nat.succ_ne_zero _, Nat.le_succ_of_le st⟩, y, _, rfl, rfl,
      D.lively step, b, c, spread, rfl, cb, sd, la, rfl, by simp only [landed, List.getLastD_concat]; rfl, rfl⟩
  noted d _ _ _ h _ := ⟨d, rfl, h, rfl⟩
  sid d _ h := ⟨d.rid, rfl, h.1.sid h.2.2.1⟩
  group d _ h := ⟨d.quorum, rfl, h.1.group.is⟩
  link _ _ _ := ⟨none, rfl, rfl⟩
  shown _ _ _ _ _ _ _ := ⟨.new _, rfl, rfl⟩
def RunStateFrom (X : Tables) (D : RunState G) (fs : alloc.vec.Vec wire.Field) (ld : Received) (D' : RunState G) (y : Landing G) : Prop :=
  ∃ (b : Board G) (c : Cargo), Computes X D.boarding b ∧ b.Sound D.l.task ∧ LandedAt D.l.task ld fs b c ∧ y.n = D.l.n ∧
    y.x = cutCommon D.l c.common ∧ (.done (y.r, y.lst), D') = landed X D false c
omit X in
theorem RunStateFrom.out {X : Tables} {D : RunState G} {fs ld D' y} (h : RunStateFrom X D fs ld D' y) : RunStateOut X D.l.task fs ld D' y :=
  let ⟨b, c, a⟩ := h; ⟨D, b, c, false, rfl, a⟩
theorem runState_running_from (tt : MoulinMajority.Task G) (D₀ : RunState G) : RunningIs X.toTables Moulin_majority_fullPrepRunning (runStateLine tt) role (RunStateAt tt D₀.l.task) (·.l.sid) (·.l.task) false
    (fun fs dt D b e li sp st => RunStateRound X.toTables tt fs dt D b e li sp st ∧ D = D₀ ∧ sp = false ∧ st = .other) (RunStateFrom X.toTables D₀)
    fun _ _ y => y = [] :=
  { runState_running tt D₀.l.task with
    carry := by
      rintro d _ fs dt _ _ _ _ _ a ⟨h, rfl, rfl, rfl⟩
      obtain ⟨b, hb, ft⟩ := h.boards a
      obtain ⟨e, -, n, st⟩ := a
      obtain ⟨cb, sd, bi, -⟩ := id hb
      have m := send_with_meets e n (spread := false) hb
      show Meets _ _ _ (d.exchange_with fs dt) ((RunState.head false .other).run _) _ _
      rw [RunState.head, StateT.run_bind, show d.exchange_with fs dt = d.exchange_with fs dt >>= fun x => ok (x.1, x.2) from (bind_pure _).symm]
      refine meets_bind m ?_ fun r d' h q => ⟨r, rfl, q⟩
      rintro _ d' _ ⟨y, rfl, fl⟩
      obtain ⟨c, la, e', rfl⟩ := fl.landed bi.last.symm ft
      exact meets_computes (computes_pure _) ⟨⟨e', rfl, Nat.succ_ne_zero _, Nat.le_succ_of_le st⟩, y, _, rfl, rfl,
        b, c, cb, sd, la, rfl, by simp only [landed, List.getLastD_concat]; rfl, rfl⟩ }
end Refine.MoulinMajorityFull.Coordinator
