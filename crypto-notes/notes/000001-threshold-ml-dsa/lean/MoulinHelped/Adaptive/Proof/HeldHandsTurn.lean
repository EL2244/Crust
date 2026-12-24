import MoulinHelped.Adaptive.Static.Proof.Redraw.After
/-! # After the pass in session k, for any two rules of the first commit

If two rules of the first commit agree outside session k and do not read its draws, then after the pass in session k the value
depends on the outputs of that session alone. -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Back
open Classical Finset Shared.Games Moulin.Proof MoulinHelped.Adaptive.Later
open MoulinMajority.Check (back back_cons back_lt back_none setBack_cons lookup_setBack)
open scoped ENNReal
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {w : World G} {a b : PrepRun G} {c k : ℕ} {κ : PrepResult G}
  {I J : SessionId G} {v v' : Party G → OutputShares} {ω ω' : Draw G} {f f' : First U} {r : Broadcast G} {p : Private G}

variable (ρ) in
/-- The steps with the rule f, where the draws of session k are given. -/
abbrev onF (f : First U) (k : ℕ) (ω : Draw G) : Mode G (Laws U) := (withFirst ρ f).given k ω
/-- Outside session k the rule f' gives what f gives, whatever the draws and additions of session k are. -/
def Turns (k : ℕ) (f f' : First U) : Prop := ∀ (w : World G) b κ I v ω, (w.tables.map (·.1)).Nodup →
  w.index b.transcript ≠ some k → f' (turn k I v ω w) b κ = f w b κ
section
variable (hf : Turns k f f') (nd : (w.tables.map (·.1)).Nodup)
include hf nd
theorem pass_turn (hd : w.index b.transcript ≠ some k) (off : b.transcript.sid ≠ some I) :
    (turn k I v ω' w).commit (onF ρ f' k ω') b κ = moved k I v ω' <$> w.commit (onF ρ f k ω) b κ := by
  rcases hJ : b.transcript.sid with _ | J
  · rw [pass_none _ _ hJ, pass_none _ _ hJ, map_pure]; rfl
  have ne : J ≠ I := fun e => off (e ▸ hJ)
  have entry (z : World G) (nd : (z.tables.map (·.1)).Nodup) (hd : z.index b.transcript ≠ some k) :
      (turn k I v ω' z).entryAt J b κ = z.entryAt J b κ := by
    simp only [World.entryAt, turn_own nd hd]
    simp only [turn, reset_keys, lookup_reset, if_neg ne]
    congr 1
    exact countP_reset z.committed _ (·.1 matches .keygen _)
  have first : (onF ρ f' k ω').firstCommit (turn k I v ω' w) b κ = (onF ρ f k ω).firstCommit w b κ :=
    hf w b κ I v ω' nd hd
  rw [pass_eq _ _ hJ, pass_eq _ _ hJ, map_bind, World.firstAt, World.firstAt, first]
  have look : ((turn k I v ω' w).committed.lookup J).isSome = (w.committed.lookup J).isSome := by
    simp only [turn, lookup_reset, if_neg ne]
  rw [look]
  split_ifs
  · rw [pure_bind, pure_bind, entry w nd hd, Functor.map_map]; rfl
  · rw [bind_map_left, bind_map_left]
    refine bind_congr fun u => ?_
    have e := entry (w.add J u) nd hd
    rw [turn_add ne] at e
    rw [Functor.map_map]
    exact congrArg₂ (· <$> ·) (funext fun y => congrArg (y, ·) (turn_add ne u).symm) (congrArg _ e)
theorem settle_turn (hd : w.index b.transcript ≠ some k) (off : b.transcript.sid ≠ some I) (F : PreCommit G (PrepResult G)) :
    (turn k I v ω' w).settle (onF ρ f' k ω') c b F = moved k I v ω' <$> w.settle (onF ρ f k ω) c b F := by
  have set (b' : PrepRun G) (e : b'.transcript = b.transcript) (τ) : turn k I v ω' { w with runs := w.runs.set c b', tags := τ } =
      { turn k I v ω' w with runs := (turn k I v ω' w).runs.set c b', tags := τ } := by
    rw [turn_set, putRun_off (e ▸ hd)]
  cases F with
  | send s f =>
    rw [settle_fly, settle_fly, map_pure, World.flown, World.flown, turn_own nd hd]
    exact congrArg (fun z => pure (_, z)) (set { b with wait := some f, log := (s, s.body (w.own b)) :: b.log } rfl _).symm
  | fail => rw [settle_fail, settle_fail, map_pure]; exact congrArg (fun z => pure (_, z)) (set _ rfl _).symm
  | ask x _ => exact x.elim
  | done κ =>
    rw [settle_done, settle_done, ← pass_turn (w := { w with runs := w.runs.set c { b with result := some κ } })
      (b := { b with result := some κ }) hf nd hd off]
    exact congrArg (World.commit · _ _ _) (set { b with result := some κ } rfl _).symm
theorem rest_turn {r p} (F : PreCommit G (PrepResult G)) (lt : k < w.tables.length)
    (hd : w.index ⟨a.transcript.task, r :: a.transcript.past⟩ ≠ some k) (off : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid ≠ some I) :
    ((turn k I v ω' w).drawn (onF ρ f' k ω') ⟨a.transcript.task, r :: a.transcript.past⟩ >>= fun w₁ =>
      (if Draws a then (onF ρ f' k ω').dither w₁ (took a r) else pure a.own.2) >>= fun x =>
        w₁.settle (onF ρ f' k ω') c (heard a r p x) F) =
    moved k I v ω' <$> (w.drawn (onF ρ f k ω) ⟨a.transcript.task, r :: a.transcript.past⟩ >>= fun w₁ =>
      (if Draws a then (onF ρ f k ω).dither w₁ (took a r) else pure a.own.2) >>= fun x =>
        w₁.settle (onF ρ f k ω) c (heard a r p x) F) := by
  have tail (z : World G) (nd : (z.tables.map (·.1)).Nodup) (hd : z.index ⟨a.transcript.task, r :: a.transcript.past⟩ ≠ some k) :
      ((if Draws a then (onF ρ f' k ω').dither (turn k I v ω' z) (took a r) else pure a.own.2) >>= fun x =>
        (turn k I v ω' z).settle (onF ρ f' k ω') c (heard a r p x) F) = moved k I v ω' <$>
      ((if Draws a then (onF ρ f k ω).dither z (took a r) else pure a.own.2) >>= fun x =>
        z.settle (onF ρ f k ω) c (heard a r p x) F) := by
    have e : (onF ρ f' k ω').dither (turn k I v ω' z) (took a r) = (onF ρ f k ω).dither z (took a r) := by
      have i : (turn k I v ω' z).index (took a r).transcript = z.index (took a r).transcript := put_index z k ω' _
      have hd' : z.index (took a r).transcript ≠ some k := hd
      simp only [Mode.given, i, hd', if_false]; rfl
    rw [e, map_bind]
    exact bind_congr fun x => settle_turn hf nd (b := heard a r p x) hd off F
  unfold World.drawn
  rcases e : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | R
  · simp only [pure_bind]; exact tail w nd hd
  have look : (turn k I v ω' w).tables.lookup R = w.tables.lookup R := by
    show (w.put k ω').tables.lookup R = _
    rw [put_tables, lookup_setBack _ nd, if_neg (by rwa [index_eq, e] at hd)]
  simp only [look]
  by_cases h : (w.tables.lookup R).isSome
  · simp only [if_pos h, pure_bind]; exact tail w nd hd
  rw [if_neg h, if_neg h]
  have t : (onF ρ f' k ω').table (turn k I v ω' w) = (onF ρ f k ω).table w := by
    have : (turn k I v ω' w).tables.length = w.tables.length := put_tables_length w k ω'
    simp only [Mode.given, this, lt.ne', if_false]; rfl
  rw [t, bind_map_left, bind_map_left, map_bind]
  refine bind_congr fun T => ?_
  rw [← turn_cons lt]
  refine tail _ (List.nodup_cons.2 ⟨fun m => ?_, nd⟩) (mt (index_cons lt _ _).1 hd)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
  simpa using List.lookup_eq_none_iff.1 (Option.not_isSome_iff_eq_none.1 h) y hy
end
section
variable (passed : AllCommitted) (hG : G.Ok) (hρ : Fitting ρ) (kept : a.result = some κ) (rid : a.transcript.sid = some I)
include passed hG hρ kept rid
theorem answer_turn {α : Type} {pay : Pay U α} (hU : U.Ok pay) (hf : Turns k f f')
    (h : Past ρ a k κ I v v' ω' w) (x : Move G) :
    answer ρ (onF ρ f' k ω') x (turn k I v' ω' w) = moved k I v' ω' <$> answer ρ (onF ρ f k ω) x w := by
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
    · simp only [Later.moved, Option.map_some, putRun_wait, putRun_dg, putRun_log]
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
      exact rest_turn hf nd F (index_lt h.index) (fun t => off ((rid_eq_of_index t h.index).trans rid)) off
    have rb := rid_eq_of_index i h.index
    obtain ⟨hj, m⟩ := mate_under passed hG hρ h.sane h.mem kept (List.mem_of_getElem? hb) (rid_of_index i) rb
    have ends := ends_under passed hG hρ kept h.sane h.mem hb (rid_of_index i) rb hh
    have hb' : (turn k I v' ω' w).runs[c]? = some (w.putRun k ω' b) := by rw [turn_get, hb]; rfl
    by_cases keeper : b.party ∈ a.transcript.task.holders ∪ a.transcript.task.receivers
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
end
variable {α : Type} {pay : Pay U α} (keeps : Keeps) (passed : AllCommitted) (hG : G.Ok) (hρ : Fitting ρ)
include keeps passed hG hρ
theorem dead_eq (agree : ∀ w a κ, w.index a.transcript ≠ some k → f w a κ = f' w a κ) (s A) (h : w.Sane ρ) (dead : w.Dead k) :
    valOn ρ k pay f ω A (w, s) = valOn ρ k pay f' ω A (w, s) := by
  obtain ⟨-, sane, moves⟩ := keeps G ρ hG hρ
  refine Eq.symm (val_map id (fun z : World G × U.σ => z.1.Sane ρ ∧ z.1.Dead k) (fun _ _ => rfl) (fun x z e y hy => ?_)
    (fun x z e => ?_) A (w, s) ⟨h, dead⟩)
  · have mv := moves U _ x z y hy
    exact ⟨sane x _ _ e.1 mv, dead_grow (grows_move hG hρ e.1 mv) e.2⟩
  · simp only [step, id]
    rw [answer_same e.1.toTidy (fun w a κ i => (agree w a κ i).symm) ω x (not_atPass keeps passed hG hρ e.1 e.2 x)]
    exact (PMF.map_id _).symm
theorem past_eq (hU : U.Ok pay) (hf : Turns k f f') (s A) (ha : a ∈ w.runs) (index : w.index a.transcript = some k)
    (kept : a.result = some κ) (rid : a.transcript.sid = some I) (new : w.committed.lookup I = none) (explains : (w.add I v).Explains ρ k ω)
    (kin : ∀ j ∈ a.transcript.task.enters, Kin a.transcript.task j (carried a.transcript.task κ j ((w.put k ω).holds a.transcript j) (v j))
      (carried a.transcript.task κ j ((w.put k ω').holds a.transcript j) (v' j))) :
    valOn ρ k pay f ω A ((w.put k ω).add I v, s) = valOn ρ k pay f' ω' A ((w.put k ω').add I v', s) := by
  obtain ⟨-, sane, moves⟩ := keeps G ρ hG hρ
  have start : turn k I v' ω' ((w.put k ω).add I v) = (w.put k ω').add I v' := by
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
    rw [answer_turn passed hG hρ kept' rid' hU hf e x, StateT.run_map, PMF.map_comp, PMF.monad_map_eq_map, PMF.map_comp]
    rfl
  · exact put_runs w k ω ▸ List.mem_map_of_mem ha
  · rw [putRun_dg]; exact (put_index w k ω _).trans index
  · show (w.committed ++ [(I, v)]).lookup I = some v
    rw [List.lookup_append, new]; simp
  · have e : ((w.put k ω).add I v).put k ω' = (w.add I v).put k ω' := put_put (w.add I v) k ω ω'
    rw [putRun_dg, e]; exact kin
end MoulinHelped.Adaptive.Back
