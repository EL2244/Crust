import RobustTables.Proof.PassesJoined.KeepsTurnRuns
import RobustTables.Proof.PassesJoined.KeepsRuns
import RobustTables.Proof.PassesJoined.SmallMoves
import RobustTables.Proof.Blame.SmallTold

/-! # A step of a run keeps the invariant -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
open RobustTables.Knitting (recordOf)
open RobustTables.Knitting.Keeping (Grew)
set_option linter.unusedSectionVars false
namespace Turning
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {c : Links J C} {g : Fns J C} {s : Low J C} {K : Records J}

/-- All steps, before the pass. -/
theorem runs_turn (k : Runs U w key c s K) (first : ∀ j b, s.1.1.1.1.stage j b = .ready → s.1.1.1.1.names none ≠ none) (x : J.R.Turn C) {r} (hr : Takes U w c s x r) :
    Runs U w key c (onto s r.1.2.1 r.2.1 r.2.2) (recordOf c K x r.1.1) ∧ Trod s.2 r.2.2 ∧ Grew s.1 (onto s r.1.2.1 r.2.1 r.2.2).1 ∧
      ∀ z, Tracks z s.1 → Tracks (followed z (.inr x) r.1.1) (onto s r.1.2.1 r.2.1 r.2.2).1 := by
  have same {K'} (h : Left U w key c s K' r.1.2.1 r.2) : Runs U w key c (onto s r.1.2.1 r.2.1 r.2.2) K' ∧ Trod s.2 r.2.2 ∧ Grew s.1 (onto s r.1.2.1 r.2.1 r.2.2).1 ∧
      ∀ z, Tracks z s.1 → Tracks z (onto s r.1.2.1 r.2.1 r.2.2).1 :=
    ⟨h.1, h.2.1, ⟨fun _ _ => id, fun _ _ => rfl, fun _ => h.2.2.1, fun n _ => congrFun h.2.2.2 n⟩,
      fun z e => ⟨e.1, e.2.1.trans h.2.2.1.symm, e.2.2.trans (by dsimp only; rw [h.2.2.2])⟩⟩
  cases x with
  | ask z =>
    refine same ?_
    simp only [Takes, Course.running] at hr
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    split_ifs at hy
    · rw [mem_lawWith_pure.1 hy]; exact left_same k
    · rw [← bind_pure_comp, extra_seq] at hy
      rw [mem_lawWith_pure.1 hy]
      exact ⟨runs_seats k (.refl _ _) (trod_grows z) (trod_held k.trail z), trod_grows z, rfl, rfl⟩
  | fix n =>
    rw [mem_lawWith_pure.1 hr]
    have e : Grew s.1 (onto s { s.1.1.2.1 with known := some (s.1.1.2.1.known.getD n) } s.1.2 s.2).1 := ⟨fun _ _ => id, fun _ _ => rfl, fun e => by
      obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 e
      show some (s.1.1.2.1.known.getD n) = _
      rw [e]; rfl, fun _ _ => rfl⟩
    exact ⟨Staying.runs_of k e k.run k.slots (fun _ => .inl) rfl rfl k.trail fun _ _ => id, fun _ _ => id, e,
      fun z e => ⟨e.1, congrArg (fun m : Option J.R.Known => some (m.getD n)) e.2.1, e.2.2⟩⟩
  | offer n o =>
    have iff (z) (e : Tracks z s.1) : (z.1.known ≠ none ∧ z.1.offers n = none ∧ ∀ i ∈ X.attempts n, z.1.front.names (some (.attempt i)) ≠ none) ↔
        s.1.1.2.1.known ≠ none ∧ s.1.1.2.1.offers n = none ∧ ∀ i ∈ X.attempts n, s.1.1.1.1.names (some (.attempt i)) ≠ none := by
      rw [e.2.1, e.2.2, show z.1.front.names = _ from e.1.1]
      simp only [Option.map_eq_none_iff]
    simp only [Takes, Course.running] at hr
    split_ifs at hr with d
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      rw [lawWith_sample] at hy
      obtain ⟨μ, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      have e : Grew s.1 (onto s { s.1.1.2.1 with offers := update s.1.1.2.1.offers n (some (o, μ)) } s.1.2 s.2).1 :=
        ⟨fun _ _ => id, fun _ _ => rfl, fun _ => rfl, fun i e => update_of_ne (by rintro rfl; exact e d.2.1) ..⟩
      refine ⟨Staying.runs_of k e k.run k.slots (fun i e => ?_) rfl rfl k.trail fun _ _ => id, fun _ _ => id, e, fun z e => ?_⟩
      · by_cases d' : i = n
        · subst d'; exact .inr ⟨d.1, d.2.2⟩
        · exact .inl ((update_of_ne d' ..).symm.trans_ne e)
      · simp only [followed, if_pos ((iff z e).2 d)]
        refine ⟨e.1, e.2.1, funext fun i => ?_⟩
        dsimp only
        by_cases d' : i = n
        · subst d'; rw [update_self, update_self]; rfl
        · rw [update_of_ne d', update_of_ne d', e.2.2]
    · rw [mem_lawWith_pure.1 hr]
      refine ⟨k, fun _ _ => id, ⟨fun _ _ => id, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩, fun z e => ?_⟩
      simp only [followed, if_neg fun d' => d ((iff z e).1 d')]
      exact e
  | start j b y => exact same (runs_start k (first j b) y hr).1
  | reply j b y => exact same (runs_reply k y hr)
  | root j b ρ => exact same (runs_root k ρ hr)
  | list j b E => exact same (runs_list k E hr)
/-- The records after a step. A call on the chain joins the record of such calls. -/
theorem law_recorded (B : J.Board) (x : J.R.Turn C) (r : x.Reply) (N : Note J C) (s : Low J C)
    (name : ∀ j b y, x = .start j b y → ¬ HEq r (none : Option J.R.Msg) → s.1.1.2.1.offers b ≠ none) :
    ∃ T : Trail J, (T = s.2 ∨ ∃ z, T = trod (mid g).links z s.2) ∧ lawWith (inner U w Q key g) (Knit.recorded (falsePorts B) B x r) (N, s, ()) =
      .pure (recordOf (mid g).links B.records x r, N, (s.1, T), ()) := by
  cases x with
  | start j b y =>
    cases r with
    | none => exact ⟨s.2, .inl rfl, rfl⟩
    | some m =>
      refine ⟨_, .inr ⟨.inl (.name (b, y)), rfl⟩, ?_⟩
      simp only [Knit.recorded, recordOf]
      rw [lawWith_map, false_chain U w Q key g N s B (by rintro _ _ ⟨⟩; exact name j b y rfl (by simp)), PMF.pure_map]; rfl
  | reply j b y =>
    cases r with
    | none => exact ⟨s.2, .inl rfl, rfl⟩
    | some m =>
      simp only [Knit.recorded, recordOf]
      cases B.records j b with
      | none => exact ⟨s.2, .inl rfl, rfl⟩
      | some t =>
        refine ⟨_, .inr ⟨.inl (.step (t.now.said.length + 1) t.now.last y), rfl⟩, ?_⟩
        simp only [Option.elim_some]
        rw [lawWith_map, false_chain U w Q key g N s B (fun _ _ e => by cases e), PMF.pure_map]; rfl
  | root j b y => cases r <;> exact ⟨s.2, .inl rfl, rfl⟩
  | _ => exact ⟨s.2, .inl rfl, rfl⟩
/-- A step of a run in the simulated run, written out. -/
theorem turn_step {u u' : Sim J C} (m : Small.Lowers U w Q key g) (k : Runs U w key (mid g).links u.low u.board.records)
    (first : ∀ j b, u.state.1.stage j b = .ready → u.state.1.names none ≠ none) {x : J.R.Turn C} {r} (h : Step U w Q key g (.inr (.move (.inr x))) u r u') :
    ∃ y T, Takes U w (mid g).links u.low x y ∧ (T = y.2.2 ∨ ∃ z, T = trod (mid g).links z y.2.2) ∧ let t := followed u.up.1.1 (.inr x) y.1.1
      u'.up = ((({ t.1 with records := recordOf (mid g).links u.board.records x y.1.1 }, t.2), u.oath), u.log, u.book, u.note,
        (Knitting.passed u.inside y.1.2.1 y.1.2.2, y.2.1), T) := by
  have this := Small.lower m h
  rw [show u.up.1 = (u.up.1.1, u.oath) from rfl, Small.right_move, Small.code, Knit.moving, lawWith_seq, lawWith_map, inner_play, below_turn, trailed_eq] at this
  simp only [PMF.map_comp, PMF.bind_map, PMF.map_bind, PMF.mem_support_bind_iff, comp_apply] at this
  obtain ⟨y, hy, this⟩ := this
  obtain ⟨T, grow, e⟩ := law_recorded (U := U) (w := w) (Q := Q) (key := key) (g := g) u.board x y.1.1 u.note ((Knitting.passed u.inside y.1.2.1 y.1.2.2, y.2.1), y.2.2) (by
    rintro j b z rfl ne
    obtain ⟨l, o⟩ := runs_start k (first j b) z hy
    have : y.1.2.1.offers b ≠ none := (congrFun l.2.2.2 b).trans_ne (o fun c => ne (heq_of_eq c))
    rcases y with ⟨⟨_, _, _ | _⟩, _⟩ <;> exact this)
  erw [lawWith_seq, e, PMF.pure_bind, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at this
  obtain ⟨n, R', _, t', L', b', N', s'⟩ := u'
  cases this
  exact ⟨y, _, hy, grow, rfl⟩
end Turning
open Turning

theorem keepsTurn_of (marginal : Marginal) (recorded : Recorded) : KeepsTurn := by
  rintro p X J _ _ _ C U w Q ε key g fine ok _ u r u' ⟨x, rfl⟩ up - h
  obtain ⟨n, -, tb, vs, ch⟩ := recorded p X J C U w Q ε key g fine ok _ u r u' h
  have first (j b) (e : u.state.1.stage j b = .ready) : u.state.1.names none ≠ none :=
    ((up.kept.first j b).resolve_left (by rw [e]; nofun)).resolve_left (by rw [e]; nofun)
  obtain ⟨⟨⟨a, T, o⟩, S, L⟩, L', hy, grow, e⟩ := turn_step (marginal p X J C U w Q ε key g fine ok) up.runs first h
  obtain ⟨k, t, gw, tr⟩ := runs_turn up.runs first x hy
  dsimp only at k t gw tr grow e
  have t' : Trod L L' ∧ Held (mid g).links L' := by
    rcases grow with rfl | ⟨z, rfl⟩
    exacts [⟨fun _ _ => id, k.trail⟩, ⟨trod_grows z, trod_held k.trail z⟩]
  have k' : Runs U w key (mid g).links (onto u.low T S L') (recordOf (mid g).links u.board.records x a) := runs_seats k (.refl _ _) t'.1 t'.2
  have tr' := tr _ up.tracks
  obtain ⟨n', R', f, up'⟩ := u'
  cases e
  have known (y) (e : u.track.known = some y) : T.known = some y := (gw.known (e.trans_ne nofun)).trans e
  have offers (b y) (e : u.track.offers b = some y) : T.offers b = some y := (gw.offers b (e.trans_ne nofun)).trans e
  have named (e : (followed u.up.1.1 (.inr x) a).1.front.names none ≠ none) : u.oath.fixed ≠ none ∧ (followed u.up.1.1 (.inr x) a).1.known ≠ none := by
    have e₁ : (followed u.up.1.1 (.inr x) a).1.front.names = u.state.1.names := tr'.1.1
    have e₂ : u.front.names = u.state.1.names := up.tracks.1.1
    obtain ⟨c₁, c₂⟩ := up.first (by rw [e₂, ← e₁]; exact e)
    obtain ⟨y, c₃⟩ := Option.ne_none_iff_exists'.1 (up.tracks.2.1.symm.trans_ne c₂)
    exact ⟨c₁, (tr'.2.1.trans (known y c₃)).trans_ne nofun⟩
  rcases o with _ | y
  · refine (fun gr => ⟨gr, .inr (Staying.upheld_of fine ok up gr up.kept up.sane k' tr' named (ch ▸ up.table) (fun _ _ e => .inl (ch ▸ e)) rfl rfl)⟩) ?_
    exact ⟨n ▸ le_self_add, later_refl _, fun _ _ => id, List.Subset.refl _, tb, vs, rfl, List.Subset.refl _, subset_rfl, fun _ => id,
      fun _ _ _ _ => id, known, offers, fun z v e => t'.1 z v (t z v e)⟩
  have mv : ((), u.state.1.note ∅ (.pass y.1 y.2.1 y.2.2.first.2), u.state.2) ∈
      (fixed (low g) (Firm.move C U.1 Q key (.pass y.1 y.2.1 y.2.2.first.2) u.state)).support := Pairs.mem_pure.2 rfl
  obtain ⟨a₁, -⟩ := (Sworn.keeps p X C U.1 Q ε key (low g) fine).2 (.pass y.1 y.2.1 y.2.2.first.2) _ up.kept nofun _ mv
  obtain ⟨b₁, b₂⟩ := (Sound.keeps p X C U.1 Q ε key (low g) fine).2 (.inr (.pass y.1 y.2.1 y.2.2.first.2)) u.state () _ mv up.sane
  have c₁ := Staying.runs_move (Q := Q) (x := .pass y.1 y.2.1 y.2.2.first.2) k' nofun mv
  obtain ⟨n₁, n₂⟩ := Sworn.Following.note_names u.state.1 ∅ (.pass y.1 y.2.1 y.2.2.first.2) nofun
  refine (fun gr => ⟨gr, .inr (Staying.upheld_of fine ok up gr a₁ b₁ ⟨c₁.run, c₁.slots, c₁.offers, c₁.trail, c₁.leads, c₁.seats, c₁.seated, c₁.records⟩
    ⟨⟨tr'.1.1.trans n₁.symm, tr'.1.2.1.trans n₂.symm, tr'.1.2.2⟩, tr'.2⟩ named (ch ▸ up.table) (fun _ _ e => .inl (ch ▸ e)) rfl rfl)⟩) ?_
  exact ⟨n ▸ le_self_add, b₂, Blame.Small.told_stays mv, List.Subset.refl _, tb, vs, rfl, List.Subset.refl _, subset_rfl, fun _ => id,
    fun _ _ _ _ => id, known, offers, fun z v e => t'.1 z v (t z v e)⟩

end RobustTables.Passes.Onward
