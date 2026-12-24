-- Counterpart under static corruption: `MoulinMajority.Proof.Redraw.After`.
import MoulinMajority.Adaptive.Static.Proof.Redraw.AfterLost
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open scoped ENNReal
namespace Later
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {w w' : World G} {a b : PrepRun G} {c k n n' : ℕ} {κ : PrepResult G}
  {I : SessionId G} {v v' : Party G → OutputShares} {ω ω' : Draw G} {d : Transcript G} {j : Party G} {r : Broadcast G} {p : Private G}

theorem own_put (nd : (w.tables.map (·.1)).Nodup) (i : w.index b.transcript = some k) : (w.put k ω).own (w.putRun k ω b) =
    ⟨fun j => (b.own.1.named j).getD (if j ∈ G.corrupt then 0 else (ω.1 b.party j, ω.1 j b.party)), b.own.1.received,
      if w.Drew k b then ω.dith b.party else b.own.2⟩ := by
  simp only [World.own, putRun_dg, put_lookup w k ω nd, i, if_true, Option.getD_some, putRun_own1, putRun_seat, putRun_own2]
theorem holds_mate (e : w.peerRun d j = some b) : w.holds d j = w.own b := by rw [World.holds, e]; rfl
theorem holds_put_mate (e : w.peerRun d j = some b) : (w.put k ω).holds d j = (w.put k ω).own (w.putRun k ω b) :=
  holds_mate (by rw [put_mate, e]; rfl)
theorem holds_grow (g : w.Grows w') (h : w.Tidy ρ) (h' : w'.Tidy ρ) (i : w.index d = some k) (e : w.peerRun d j = some b)
    (set : Settled b) : w'.holds d j = w.holds d j ∧ (w'.put k ω).holds d j = (w.put k ω).holds d j := by
  have two := set.two
  obtain ⟨b', e', own, seat, rid, task, two'⟩ := mate_grow g h' e set
  have ib : w.index b.transcript = some k := by rwa [index_rid (mate_rid e)]
  have ib' : w'.index b'.transcript = some k := by rw [index_rid rid]; exact index_grow g ib
  refine ⟨?_, ?_⟩
  · obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 (rid_of_index ib)
    rw [holds_mate e, holds_mate e']
    simp only [World.own, rid, hJ, Option.bind_some, lookup_suffix g.tables h'.tables (lookup_of_index hJ (by simp [ib])),
      own.1, own.2.1, own.2.2, seat]
  · rw [holds_put_mate e, holds_put_mate e', own_put h.tables ib, own_put h'.tables ib']
    simp only [World.Drew, ib, ib', two, two', own.1, own.2.1, own.2.2, seat, task]
theorem Settled.put (h : Settled a) : Settled (w.putRun k ω a) := by simpa only [Settled, putRun_dg] using h
theorem own_closed (set : Settled a) : (shut w c a r p κ).own (closed a r p κ) = w.own a := by
  have two := set.two
  have hp : a.transcript.past ≠ [] := by rintro e; rw [e] at two; simp at two
  have e := closed_rid (r := r) (p := p) (κ := κ) hp
  simp only [World.own, e]
  simp only [closed, heard, if_neg (by omega : ¬ a.transcript.past.length = 0), set.hands]
  rfl
theorem putRun_closed (two : 2 ≤ a.transcript.past.length) : w.putRun k ω (closed a r p κ) = closed (w.putRun k ω a) r p κ := by
  have hp : a.transcript.past ≠ [] := by rintro e; rw [e] at two; simp at two
  have e : w.Drew k (closed a r p κ) ↔ w.Drew k a := by
    simp only [World.Drew, index_rid (closed_rid (r := r) (p := p) (κ := κ) hp), two]
    simp only [closed, heard, List.length_cons, (by omega : 2 ≤ a.transcript.past.length + 1)]
  unfold World.putRun
  by_cases h : w.Drew k a
  · rw [if_pos h, if_pos (e.2 h)]; rfl
  · rw [if_neg h, if_neg (mt e.1 h)]
theorem putRun_heard (two : 2 ≤ a.transcript.past.length) :
    w.putRun k ω (heard a r p a.own.2) = heard (w.putRun k ω a) r p (w.putRun k ω a).own.2 := by
  have hp : a.transcript.past ≠ [] := by rintro e; rw [e] at two; simp at two
  have e : w.Drew k (heard a r p a.own.2) ↔ w.Drew k a := by
    simp only [World.Drew, index_rid (show (heard a r p a.own.2).transcript.sid = a.transcript.sid from rid_cons r hp), two]
    simp only [heard, List.length_cons, (by omega : 2 ≤ a.transcript.past.length + 1)]
  unfold World.putRun
  by_cases h : w.Drew k a
  · rw [if_pos h, if_pos (e.2 h)]; rfl
  · rw [if_neg h, if_neg (mt e.1 h)]
theorem kin_after (d : Transcript G) (j : Party G) (o o' : OutputShares) : Kin d.afterCommit.task j o o' ↔ Kin d.task j o o' := by
  by_cases hk : d.task.slots = 0
  · rw [Transcript.after_plain hk]
  · simp only [Kin, Transcript.after_t, Task.after_new, Task.new_packed hk, if_true]
theorem hears_put (z : World G) (e : z.runs = (w.put k ω).runs) (e' : z.tags = w.tags) : z.hears c r p = w.hears c r p := by
  have apart (a : PrepRun G) (j) : z.KeysDiffer a j ↔ w.KeysDiffer a j := by
    rw [← put_apart w k ω]; simp only [World.KeysDiffer, World.peerRun, e]
  simp only [World.hears, e, e', post_put_get, put_length, apart]
  cases w.runs[c]? with
  | none => rfl
  | some a => rw [Option.map_some, putRun_eq]; rfl

variable (ρ k I v v' ω' a κ) in
structure Past (z : World G) : Prop where
  sane : z.Sane ρ
  mem : a ∈ z.runs
  index : z.index a.transcript = some k
  look : z.committed.lookup I = some v
  kin : ∀ j ∈ a.transcript.task.enters, Kin a.transcript.task j (carried a.transcript.task κ j (z.holds a.transcript j) (v j))
    (carried a.transcript.task κ j ((z.put k ω').holds a.transcript j) (v' j))
variable (passed : AllCommitted) (hG : G.Ok) (hρ : Fitting ρ) (kept : a.result = some κ) (rid : a.transcript.sid = some I)
include passed hG hρ kept
theorem Past.grow (h : Past ρ a k κ I v v' ω' w) (h' : w'.Sane ρ) (g : w.Grows w') : Past ρ a k κ I v v' ω' w' := by
  obtain ⟨c, hc, f⟩ := fine_of_mem h.sane.toTidy h.mem
  obtain ⟨b, hb, -, -, -, -, -, -, -, idle⟩ := g.runs c a hc
  cases idle (idle_of_kept f (by simp [kept]))
  refine ⟨h', List.mem_of_getElem? hb, index_grow g h.index, passed_grow g h.look, fun j hj => ?_⟩
  obtain ⟨b, m⟩ := mate_of_passed passed hG hρ h.sane h.mem kept (a.transcript.task.enters_subset hj)
  obtain ⟨e, e'⟩ := holds_grow (ω := ω') g h.sane.toTidy h'.toTidy h.index m.mate m.settled
  rw [e, e']; exact h.kin j hj
theorem ends_under (h : w.Sane ρ) (ha : a ∈ w.runs) (hb : w.runs[c]? = some b) (s : b.transcript.sid.isSome) (e : b.transcript.sid = a.transcript.sid) {F}
    (hears : w.hears c r p = some (.inr F)) : F = if b.party ∈ a.transcript.task.signers ∪ a.transcript.task.receivers then .done κ else .fail := by
  obtain ⟨-, m⟩ := mate_under passed hG hρ h ha kept (List.mem_of_getElem? hb) s e
  obtain ⟨f, l, hf, rfl⟩ := hears_wait hb hears
  have fine := h.runs c b hb
  obtain ⟨x, hx⟩ := fine.wait f hf
  have len := PartySteps.length_sent_of_fly hx
  rw [← fine.sent, List.length_map, List.length_reverse, m.log, gots_length] at len
  refine m.ends r l f x ?_
  rwa [gots_upto, List.take_of_length_le (by rw [gots_length]; omega)]
include rid
theorem stays_off (h : w.Sane ρ) (ha : a ∈ w.runs) (hb : w.runs[c]? = some b) (off : b.transcript.sid ≠ some I) {F}
    (hears : w.hears c r p = some (.inr F)) : (⟨b.transcript.task, r :: b.transcript.past⟩ : Transcript G).sid ≠ some I := fun e => by
  by_cases hp : b.transcript.past = []
  swap
  · exact off ((rid_cons r hp).symm.trans e)
  obtain ⟨b', hb', -, nonce⟩ := hears_inr.1 hears
  cases hb.symm.trans hb'
  have task : b.transcript.task = a.transcript.task := task_of_rid (d := ⟨b.transcript.task, r :: b.transcript.past⟩) (e.trans rid.symm) (by simp [e])
  have seat := (h.runs c b hb).task.2
  obtain ⟨x, m⟩ := mate_of_passed passed hG hρ h ha kept (j := b.party) (task ▸ seat)
  obtain ⟨mem, sx, some, rx⟩ := mate_spec m.mate
  obtain ⟨c', hc', fx⟩ := fine_of_mem h.toTidy mem
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 (past_of_rid some))
  have n := Transcript.nonce_of_rid (d := ⟨b.transcript.task, r :: b.transcript.past⟩) (r := r) (by simp [hp]) hr' (e.trans (rx.trans rid).symm)
    (mem_sdiff.1 seat).1
  rw [(nonce (by simp [hp])).1, ← sx, (fx.nonce r' hr').1] at n
  cases n
  cases hb.symm.trans hc'
  exact past_of_rid some hp
theorem answer_turn {α : Type} {pay : Pay U α} (hU : U.Ok pay) (hn : n ∈ ({k, k + 1} : Set ℕ)) (hn' : n' ∈ ({k, k + 1} : Set ℕ))
    (h : Past ρ a k κ I v v' ω' w) (x : Move G) :
    answer ρ (on ρ U n' k ω') x (turn k I v' ω' w) = moved k I v' ω' <$> answer ρ (on ρ U n k ω) x w := by
  have nd := h.sane.tables
  have under {b : PrepRun G} : w.index b.transcript = some k ↔ b.transcript.sid = some I :=
    ⟨fun i => (rid_eq_of_index i h.index).trans rid, fun e => by rw [index_rid (e.trans rid.symm)]; exact h.index⟩
  cases x
  case online y => rw [answer_after, answer_after, Functor.map_map]; rfl
  case look => rw [answer_look, answer_look, map_pure]; exact congrArg (fun m => pure ((w.tags, m), _)) (put_length w k ω')
  case start j t =>
    rw [answer_start, answer_start, map_bind]
    refine bind_congr fun y => ?_
    have e : (turn k I v' ω' w).Starts j t y ↔ w.Starts j t y := by
      simp only [World.Starts, turn, put_runs, List.length_map, List.countP_map, Function.comp_def, putRun_dg, putRun_seat]
    rw [map_pure]
    by_cases t : w.Starts j t y
    · rw [if_pos t, if_pos (e.2 t)]
      refine congrArg (fun z => pure (_, z)) (Eq.symm ?_)
      rw [World.begun, World.begun, turn_with, List.map_append, ← put_runs, List.map_singleton, putRun_off (by simp [World.index, Transcript.sid])]
      rfl
    · rw [if_neg t, if_neg (mt e.1 t)]; rfl
  case abort c =>
    rw [answer_stop, answer_stop, map_pure, turn_get]
    rcases hb : w.runs[c]? with _ | b
    · rfl
    refine congrArg pure (Prod.ext ?_ ?_)
    · simp only [moved, Option.map_some, putRun_wait, putRun_dg, putRun_log]
      by_cases i : w.index b.transcript = some k
      · obtain ⟨-, m⟩ := mate_under passed hG hρ h.sane h.mem kept (List.mem_of_getElem? hb) (rid_of_index i)
          (rid_eq_of_index i h.index)
        obtain ⟨y, hy, lock⟩ := locked_head h.sane.toTidy hb m.locked
        rw [if_neg fun t => t.2.2.2 y hy lock, if_neg fun t => t.2.2.2 y hy lock]
      · rw [putRun_off i, turn_own nd i]
    · refine Eq.symm ((turn_set (b := { b with wait := none }) w.tags).trans ?_)
      rw [Option.map_some]
      unfold World.putRun
      by_cases t : w.Drew k b
      · rw [if_pos t, if_pos (show w.Drew k { b with wait := none } from t)]; rfl
      · rw [if_neg t, if_neg (show ¬ w.Drew k { b with wait := none } from t)]; rfl
  case reply c r p =>
    have same : (turn k I v' ω' w).hears c r p = w.hears c r p := hears_put _ rfl rfl
    rcases hh : w.hears c r p with _ | y | F
    · rw [answer_reply_none _ _ _ hh, answer_reply_none _ _ _ (same.trans hh), map_pure]; rfl
    · obtain ⟨b, hb⟩ := hears_inl hh
      rw [answer_reply_word _ _ _ hb hh, answer_reply_word _ _ _ (by rw [turn_get, hb]; rfl) (same.trans hh), map_pure]
      refine congrArg (fun z => pure (_, z)) (Eq.symm ((turn_set (b := { b with wait := none }) w.tags).trans ?_))
      unfold World.putRun
      by_cases t : w.Drew k b
      · rw [if_pos t, if_pos (show w.Drew k { b with wait := none } from t)]; rfl
      · rw [if_neg t, if_neg (show ¬ w.Drew k { b with wait := none } from t)]; rfl
    obtain ⟨b, hb, -⟩ := hears_inr.1 hh
    by_cases i : w.index b.transcript = some k
    swap
    · have off := stays_off passed hG hρ kept rid h.sane h.mem hb (mt under.2 i) hh
      rw [answer_reply _ _ _ hb hh, answer_reply _ _ _ (by rw [turn_get, hb, Option.map_some, putRun_off i]) (same.trans hh)]
      exact rest_turn hn hn' nd F (index_lt h.index) (fun t => off ((rid_eq_of_index t h.index).trans rid)) off
    have rb := rid_eq_of_index i h.index
    obtain ⟨hj, m⟩ := mate_under passed hG hρ h.sane h.mem kept (List.mem_of_getElem? hb) (rid_of_index i) rb
    have ends := ends_under passed hG hρ kept h.sane h.mem hb (rid_of_index i) rb hh
    have hb' : (turn k I v' ω' w).runs[c]? = some (w.putRun k ω' b) := by rw [turn_get, hb]; rfl
    by_cases keeper : b.party ∈ a.transcript.task.signers ∪ a.transcript.task.receivers
    swap
    · rw [if_neg keeper] at ends
      subst ends
      rw [reply_late _ hb (by simp [i]) m.two hh, reply_late _ hb' (by rw [putRun_dg]; exact (put_index w k ω' _).symm ▸ by simp [i])
        (by simpa using m.two) (same.trans hh), settle_fail, settle_fail, map_pure]
      refine congrArg (fun z => pure (_, z)) (Eq.symm ((turn_set (b := heard b r p b.own.2) w.tags).trans ?_))
      rw [putRun_heard m.two]; rfl
    rw [if_pos keeper] at ends
    subst ends
    have look' : (reset w.committed I v').lookup I = some v' := by rw [lookup_reset, if_pos rfl, h.look]; rfl
    rw [reply_pass _ hb (by simp [i]) m.two (under.1 i) hh,
      reply_pass _ hb' (by rw [putRun_dg]; exact (put_index w k ω' _).symm ▸ by simp [i]) (by simpa using m.two)
        (by simpa using under.1 i) (same.trans hh), World.firstAt, World.firstAt,
      if_pos (show ((shut w c b r p κ).committed.lookup I).isSome from by rw [show (shut w c b r p κ).committed = w.committed from rfl, h.look]; rfl),
      if_pos (show ((shut (turn k I v' ω' w) c _ r p κ).committed.lookup I).isSome from
        (congrArg Option.isSome look').trans rfl), pure_bind, pure_bind, Functor.map_map]
    have world : shut (turn k I v' ω' w) c (w.putRun k ω' b) r p κ = turn k I v' ω' (shut w c b r p κ) := by
      rw [shut, shut, turn_set, putRun_closed m.two]; rfl
    refine congrArg₂ (· <$> ·) (funext fun y => congrArg (y, ·) world) (funext fun s => ?_)
    have kin := h.kin b.party (mem_sdiff.2 ⟨keeper, (mem_sdiff.1 hj).2⟩)
    rw [holds_mate m.mate, holds_put_mate m.mate, ← m.task] at kin
    refine Eq.symm ((hU.kin _ (carried b.transcript.task κ b.party ((w.put k ω').own (w.putRun k ω' b)) (v' b.party)) s ?_).trans ?_)
    · simp only [World.entryAt, own_closed m.settled]
      rw [show (shut w c b r p κ).committed = w.committed from rfl, h.look]
      exact (kin_after ..).2 kin
    · refine congrArg (U.enter · s) ?_
      have own : (shut (turn k I v' ω' w) c (w.putRun k ω' b) r p κ).own (closed (w.putRun k ω' b) r p κ) =
          (w.put k ω').own (w.putRun k ω' b) := own_closed m.settled.put
      simp only [World.entryAt, own]
      rw [show (shut (turn k I v' ω' w) c (w.putRun k ω' b) r p κ).committed = reset w.committed I v' from rfl,
        show (shut w c b r p κ).committed = w.committed from rfl, look', reset_keys, putRun_eq]
      congr 1
      exact (countP_reset w.committed _ (·.1 matches .keygen _)).symm
end Later
open MoulinMajority.Adaptive.Later in
theorem afters (keeps : Keeps) (passed : AllCommitted) : Afters := by
  intro G α ρ U pay k hG hρ hU
  obtain ⟨-, sane, moves⟩ := keeps G ρ hG hρ
  refine ⟨fun w s A ω h dead => ?_, fun w s A ω n h => valOn_lost hU A w s h,
    fun w s A ω ω' a κ I v v' n n' ha index kept rid new explains hn hn' kin => ?_⟩
  · refine Eq.symm (val_map id (fun z : World G × U.σ => z.1.Sane ρ ∧ z.1.Dead k) (fun _ _ => rfl) (fun x z e y hy => ?_)
      (fun x z e => ?_) A (w, s) ⟨h, dead⟩)
    · have mv := moves U _ x z y hy
      exact ⟨sane x _ _ e.1 mv, dead_grow (grows_move hG hρ e.1 mv) e.2⟩
    · simp only [step, id]
      rw [answer_same e.1.toTidy (firstOf_agree (.inr rfl) (.inl rfl)) ω x (not_atPass keeps passed hG hρ e.1 e.2 x)]
      exact (PMF.map_id _).symm
  · have start : turn k I v' ω' ((w.put k ω).add I v) = (w.put k ω').add I v' := by
      have e := reset_append (I := I) (J := I) (v := v') w.committed v
      rw [if_pos rfl, reset_none new] at e
      have e' := put_put (w.add I v) k ω ω'
      have e'' := congrArg₂ (fun (z : World G) l => World.mk z.runs z.tags z.tables l) e' e
      exact e''
    rw [← start]
    have kept' : (w.putRun k ω a).result = some κ := by simpa using kept
    have rid' : (w.putRun k ω a).transcript.sid = some I := by simpa using rid
    refine Eq.symm (val_map (fun z : World G × U.σ => (turn k I v' ω' z.1, z.2))
      (fun z => Past ρ (w.putRun k ω a) k κ I v v' ω' z.1) (fun _ _ => rfl) (fun x z e y hy => ?_) (fun x z e => ?_) A
      ((w.put k ω).add I v, s) ⟨explains, ?_, ?_, ?_, ?_⟩)
    · have mv := moves U _ x z y hy
      exact e.grow passed hG hρ kept' (sane x _ _ e.sane mv) (grows_move hG hρ e.sane mv)
    · simp only [step]
      rw [answer_turn passed hG hρ kept' rid' hU hn hn' e x, StateT.run_map, PMF.map_comp, PMF.monad_map_eq_map, PMF.map_comp]
      rfl
    · exact put_runs w k ω ▸ List.mem_map_of_mem ha
    · rw [putRun_dg]; exact (put_index w k ω _).trans index
    · show (w.committed ++ [(I, v)]).lookup I = some v
      rw [List.lookup_append, new]; simp
    · have e : ((w.put k ω).add I v).put k ω' = (w.add I v).put k ω' := put_put (w.add I v) k ω ω'
      rw [putRun_dg, e]; exact kin
end MoulinMajority.Adaptive
