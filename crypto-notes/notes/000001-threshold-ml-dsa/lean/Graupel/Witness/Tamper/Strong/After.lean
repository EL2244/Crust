import Graupel.Witness.IdealKeygen.Game
import Graupel.Witness.Strong.Release.Honest
import Graupel.Witness.Tamper.Strong.Spec
/-! # Graupel: the game by points from the state after the change -/
noncomputable section
namespace Graupel.Tamper.Strong.Steered
open Classical Finset Function Common Common.Threshold Graupel.Control
open Graupel.Control.Trace (Whole host onto goal_le either sure_valid sure_point sure_value least_pick noted_up fine_of high_moved twin_of)
open Graupel.IdealKeygen.Control (noting plays_noting noted_noting entries_eq)
open Graupel.OneMore.Up (Fine)
open Graupel.Release (Entry Released nearest)
open Graupel.Release.Marks (Mark ReleasedOn pointGoal)
open Graupel.Release.Marks.Up (Off pointsVal pickedVal eventPoints fixed_picked spot)
open Graupel.Tamper.Control (pr_first opening_eq config_start)
open Graupel.Tamper.Release (Test)
open Graupel.Tamper.Strong.Control (excusing)
attribute [local irreducible] Short Proof.Signer.least offsetPoint firstGood
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α : Type} {g : (z : Oracle) → z.Ans}
  {w : Log (scheme F T N)} {msg : Bytes} {h : Threshold.Holding types}

/-! ## The record with blank hashes -/
theorem blank_fst (l : List Entry) : (blank l).map (·.1) = l := by simp [blank, comp_def]
theorem released_blank (k : List Mark) : ReleasedOn F T N (blank (k.map (·.1))) = ReleasedOn F T N k := by
  funext w r o a; unfold ReleasedOn; rw [blank_fst]
theorem point_blank (k : List Mark) : pointGoal F T N (blank (k.map (·.1))) = pointGoal F T N k := by
  unfold pointGoal Graupel.Release.Marks.picked; rw [released_blank]
theorem value_blank (k : List Mark) : pickedVal F T N g w msg (blank (k.map (·.1))) h = pickedVal F T N g w msg k h := by
  unfold pickedVal; rw [released_blank]
theorem of_points {y P} (m : y ∈ pointsVal F T N g w msg P) : ∃ c r o a, P c r o a := by
  obtain ⟨_, m', u⟩ := List.mem_flatten.1 m
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 m'
  unfold eventPoints at u
  split at u
  swap; · cases u
  next c run o _ _ =>
  revert u
  rcases requestOf F T N w c run with _ | ⟨r, rid⟩
  · exact nofun
  dsimp only [Option.elim]
  cases bodiesOf F T N w c rid
  · exact nofun
  intro u
  obtain ⟨a, -, u⟩ := List.mem_filterMap.1 u
  split_ifs at u with p
  exact ⟨c, r, o, a, p⟩
/-- A picked point stands for an entry of the record, in a run that the log shows. -/
theorem entry_of {l : List Entry} {y} (m : y ∈ pickedVal F T N g w msg (blank l) h) :
    ∃ c run r z, w.Started c run (.sign r) ∧ (c, run, z) ∈ l := by
  obtain ⟨c, r, _, _, rfl, -, ⟨_, _, z, -, -, all⟩, least⟩ := of_points m
  obtain ⟨-, run, began, e⟩ := all c least.1.1 least.1.2
  exact ⟨c, run, r, z, began, blank_fst l ▸ e⟩
/-- On a new message no point is picked. -/
theorem off_of_new {c : Conf F T N} (named : Graupel.Control.Named c) {l : List Entry} {f : Forgery types}
    (u : (Fine (fun y => g (.H y)) f.origin.key f.msg f.sig ∧ (model F T N).Protects c.log true f.origin) ∧
      ∀ y z, (model F T N).New c.log (Released F T N l c.log y z) true 4 f) :
    Off F T N g (blank l) (f.origin, f.msg, [f.sig]) c.log := by
  refine ⟨u.1.2, .inl ⟨_, List.mem_singleton_self _, u.1.1, fun m => ?_⟩⟩
  obtain ⟨_, r, o, _, a, b, ⟨view, v', z, -, enough, all⟩, -⟩ := of_points m
  rw [blank_fst, show r.share = f.origin from a] at enough all
  refine u.2 _ z _ .first ⟨r, ⟨a, b⟩, enough, all, fun _ _ _ ⟨_, _, e, run, s, n⟩ => ?_⟩
  obtain ⟨_, s', m⟩ := named.noted _ _ _ n
  cases named.once _ _ _ _ s s'
  exact ⟨e ▸ m, nofun⟩

/-! ## Each adversary -/
theorem named_start (D : Dealt) : Graupel.Control.Named (D.start F C : Conf F T N) := by
  refine ⟨fun _ => ⟨rfl, nofun, nofun, nofun, nofun⟩, fun _ _ _ _ ⟨_, _, m⟩ => ?_, fun _ _ _ ⟨_, _, _, m, _⟩ => ?_⟩ <;>
    simp [Dealt.start] at m
variable (C) in
/-- Before the change the parties hold dealt values, and the log names each run once. -/
def Held (s : Bool × Keys × Conf F T N) : Prop := (s.1 = false → ∃ D : Dealt, s.2.2 = D.start F C) ∧ Graupel.Control.Named s.2.2
theorem Held.start (κ) (D : Dealt) (b) : Held C (b, κ, (D.start F C : Conf F T N)) := ⟨fun _ => ⟨D, rfl⟩, named_start D⟩
theorem Held.move {test : Test E} {s} (u : Held C s.1) (x) : Sure g (Release.answer F T N C test x s) fun r =>
    Held C r.2.1 ∧ (onBelow Move.isOracle x → r.2.1.1 = s.1.1) := by
  obtain ⟨⟨b, κ, c⟩, l⟩ := s
  rcases x with x | d <;> refine sure_map.2 ?_ <;> rw [Tamper.answer]
  · split_ifs with go
    swap; · exact ⟨u, fun _ => rfl⟩
    refine sure_map.2 ?_
    cases x with
    | oracle z => exact ⟨u, fun _ => rfl⟩
    | corrupt i => exact sure_pure.2 (by rw [if_neg fun c => c.1]; exact ⟨u, fun _ => rfl⟩)
    | ideal _ x => exact x.elim
    | step i run x =>
      obtain rfl : b = true := go.resolve_right nofun
      exact (u.2.step i run x).mono fun _ v => ⟨⟨nofun, v⟩, fun _ => rfl⟩
  · cases b
    swap; · exact ⟨u, nofun⟩
    obtain ⟨D, e⟩ := u.1 rfl
    obtain rfl : c = D.start F C := e
    refine ⟨?_, nofun⟩
    show Held C (true, d.moved κ, d.config F T N C κ (D.start F C))
    rw [config_start]
    exact .start ..
section
variable {Q : Type} {R : Q → Type} (G : Course F T N R)
/-- With the goal of plain forgery, the hashes of the record drop out. -/
theorem plain_eq (A : Given E → Prog Q R (Forgery types)) :
    G.success C (fun l => Graupel.Release.goal F T N (l.map (·.1))) A = (Env.random Oracle.dist).Pr (opening F T N C >>= fun y =>
      (A (G.start y).1).serve G.answer (G.start y).2 >>= fun r =>
        (fun won => G.passed r.2 ∧ won) <$> Graupel.Release.goal F T N (G.record r.2) r.1 (G.config r.2)) := by
  simp only [Course.success, blank_fst, bm]
/-- A plain forgery wins as a list of one, if the log names each run once. -/
theorem plain_le (I : G.σ → Prop) (start : ∀ i κ (D : Dealt), I (G.start (i, κ, D.start F C)).2)
    (move : ∀ g x s, I s → Sure g (G.answer x s) fun r => I r.2) (named : ∀ s, I s → Graupel.Control.Named (G.config s))
    (A : Given E → Prog Q R (Forgery types)) : G.success C (fun l => Graupel.Release.goal F T N (l.map (·.1))) A ≤
      G.success C (pointGoal F T N) fun y => (fun f => (f.origin, f.msg, [f.sig])) <$> A y := by
  have run (g) (p : Prog Q R (Forgery types)) : ∀ s, I s → Sure g (p.serve G.answer s) fun r => I r.2 := by
    induction p with
    | ret a => exact fun _ => id
    | draw _ k ih => exact fun s u b _ => ih b s u
    | ask x k ih => exact fun s u => (move g x s u).bind fun r e => ih _ _ e
  simp only [Course.success, blank_fst, Proof.Text.serve_map, bm, ← LawfulMonad.bind_assoc]
  refine goal_le fun g => Sure.mono (P := fun r => I r.2) ?_ fun r u => either
    (Sure.image ((sure_valid ..).next rfl)) (Sure.image (sure_point _)) (.imp_right (off_of_new (named _ u)))
  rw [opening_eq]
  exact sure_bind.2 (sure_skip fun κ _ _ _ _ => run g _ _ (start ..))
end

/-! ## After a fixed change -/
variable (F T N C) in
/-- The run of p from the keys and the dealt values y, which the change left. -/
def rest (test : Test E) (win : List Mark → Goal (scheme F T N) α) (p : PK → Player F T N α) (y : Keys × Dealt) :
    Prog Oracle Oracle.Ans Prop :=
  (p y.2.table.pk).serve (noting F T N test y.1) (y.2.start F C, []) >>= fun r => win (blank r.2.2) r.1 r.2.1
/-- The chance that the keys of q pass the test on errors and f holds. -/
def chance (q : Prog Oracle Oracle.Ans (Keys × Dealt)) (f : Keys × Dealt → Prog Oracle Oracle.Ans Prop) : ℝ :=
  (Env.random Oracle.dist).Pr (q >>= fun y => (Short y.1 ∧ ·) <$> f y)
/-- The program q gives keys of the dealer's form, which pass the test on errors with chance x. -/
structure Leads (q : Prog Oracle Oracle.Ans (Keys × Dealt)) (x : ℝ) : Prop where
  opens : ∀ g, Sure g q fun y => ∃ s, Opens y.2.table.pk s
  share : (((Env.random Oracle.dist).law q).toOuterMeasure {y | Short y.1}).toReal = x
  lucky : 0 < x → ∃ g y, (∀ z, GoodChallenge (sampleInBall (g (Oracle.H z)))) ∧ Short y.1 ∧ May (V := Oracle.Ans) g q (· = y)
variable {q : Prog Oracle Oracle.Ans (Keys × Dealt)} {x : ℝ} (lead : Leads q x) {test : Test E} (few : #C < T)
include lead in
theorem Leads.sure {f} (u : ∀ g y, (∃ s, Opens y.2.table.pk s) → Sure g (f y) id) : chance q f = x := by
  rw [chance, ← lead.share]
  exact pr_first _ _ _ _ fun g => (lead.opens g).mono fun y o => sure_map.2 ((u g y o).mono fun _ v => and_iff_left v)
include lead few in
theorem Leads.won : chance q (rest F T N C test (pointGoal F T N) fun pk =>
    (fun f => (f.origin, f.msg, [f.sig])) <$> breaker F T N pk msg) = x := lead.sure fun g y opens => by
  refine Sure.bind (plays_noting (P := fun r => r.1 = (⟨y.2.table.pk, committee T N⟩, msg, [(forged T N g y.2.table.pk msg).sig]) ∧
    r.2 = y.2.start F C) (Plays.map (Sure.mono (plays_breaker _) fun _ e => ⟨by rw [e.1]; rfl, e.2⟩))) ?_
  rintro ⟨_, _, l⟩ ⟨rfl, rfl⟩
  refine (sure_point _).mono fun _ e => e ▸ ⟨protects (shape_start y.2) few fun _ _ _ _ _ => id, .inl ⟨_, List.mem_singleton_self _,
    fine_of (y.2.start F C : Conf F T N) (forged_accepted opens), fun m => ?_⟩⟩
  obtain ⟨_, _, _, _, began, -⟩ := entry_of m
  exact (shape_start y.2).started _ _ _ began
variable {t : Task} {I : Finset Attempt} (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (any : I.Nonempty)
  (has : ∀ a ∈ I, t.Has a) (passes : ∀ table streams, E.passes (E.eval table streams))
include lead few many good any has passes in
theorem Leads.twins (lie) : chance q (rest F T N C test (pointGoal F T N) fun pk => stopped F T N lie pk t I msg t.signers >>= fun _ =>
    (fun p => (p.1.origin, p.1.msg, [p.1.sig, p.2])) <$> twins F T N pk msg) = x := by
  refine lead.sure fun g y opens => ?_
  obtain ⟨κ, D⟩ := y
  dsimp only at opens
  have k := epsilon_spec (kernel D.table.pk.A)
  let σ (i : Fin 57) : Sig :=
    { (forged T N g D.table.pk msg).sig with z := (forged T N g D.table.pk msg).sig.z + epsilon (Kernel D.table.pk.A) i }
  refine Sure.bind (plays_noting (P := fun r => Shape D.table C 1024 (fun _ _ c => ∀ h new aux, c ≠ .reshare h new aux) r.2.log ∧
      r.1 = (⟨D.table.pk, committee T N⟩, msg, [σ 0, σ 1])) (Plays.bind (plays_stopped (g := g) (msg := msg) (lie := lie) D
    (fun _ => passes ..) few many good any has _ (Subset.refl _)) ?_)) ?_
  · rintro ⟨c, w⟩ ⟨rid, -, -, -, sh, -⟩
    refine Plays.map (Plays.map (Sure.mono (plays_breaker _) ?_))
    rintro _ ⟨e, e'⟩
    refine ⟨e' ▸ sh.more le_rfl ?_, by rw [e]; rfl⟩
    rintro _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> (rintro _ _ _ rfl; cases u)
  rintro ⟨a, w, l⟩ ⟨sh, rfl⟩
  have fine (i) : Fine (fun y => g (.H y)) D.table.pk msg (σ i) := fine_of w (moved_accepted opens (k.2 i).1 (k.2 i).2)
  refine (sure_point _).mono fun _ e => e ▸ ⟨protects sh few fun _ _ _ _ _ u => u _ _ _ rfl,
    .inr ⟨σ 0, .head _, σ 1, .tail _ (.head _), fine _, fine _, fun e => ?_, ?_⟩⟩
  · simpa using k.1 (add_left_cancel (congrArg (·.z) e))
  · unfold spot
    rw [high_moved opens (k.2 0).2, high_moved opens (k.2 1).2]
theorem noted_down {p : Player F T N α} {P} {c : Conf F T N} {l : List Mark}
    (u : Sure g (p.serve host (c, l)) fun r => P (r.1, r.2.1, r.2.2.map (·.1))) : Noted g p c (l.map (·.1)) P := by
  unfold Noted
  rw [← onto (β := α) (H := Graupel.Release.answer F T N) (fun s => (s.1, s.2.map (·.1))) (fun x s => (Proof.Text.map_twice ..).trans (by
    simp only [Graupel.Release.answer, Graupel.Release.Marks.marked, List.map_append, List.map_map, comp_def, List.map_id'])) p (c, l)]
  exact sure_map.2 u
include lead few many good any has passes in
theorem Leads.picks {a b} (fixed : Constant E a b) (v' : Fin P4) :
    let p := chance q (rest F T N C Release.Opens (excusing F T N msg) fun pk =>
      (fun _ => pk) <$> stopped F T N (fun _ => v') pk t I msg t.signers)
    if nearest P4 (coefficients a 0) = v' ∧ nearest P (coefficients b 0) = 0 then 0 < x → 0 < p else p = 0 := by
  have pos : 0 < T := by omega
  obtain ⟨j, m⟩ := card_pos.1 (show 0 < #t.signers by omega)
  have read {g P} {y : Keys × Dealt} (u : Noted g (stopped F T N (fun _ => v') y.2.table.pk t I msg t.signers) (y.2.start F C) []
      fun r => P (pickedVal F T N g r.2.1.log msg (blank r.2.2) ⟨y.2.table.pk, committee T N⟩ ≠ [])) :
      Sure g (rest F T N C Release.Opens (excusing F T N msg) (fun pk =>
        (fun _ => pk) <$> stopped F T N (fun _ => v') pk t I msg t.signers) y) P :=
    sure_bind.2 (noted_noting (D := y.2) (fun k => entries_eq fixed pos k _) .start (Noted.map (Sure.mono u fun _ v =>
      sure_map.2 ((sure_value (fixed_picked ..)).mono fun _ e => e ▸ v))))
  dsimp only
  split_ifs with opens
  swap
  · refine chance_zero _ fun g => sure_skip fun y => sure_map.2 (Sure.mono (P := Not) (read (Sure.mono (Plays.noted
      (P := fun _ => True) (K := fun _ => False) (fun w _ _ u kept e m => ?_) (valued_stopped v' _) (sure_all _ fun _ => trivial)
      (Kept'.start (D := y.2)) nofun) fun r all some => ?_)) fun _ u v => u v.2)
    · obtain ⟨i, run, vs, t', rid, view, live, a, k, v, rfl, told, value, o, -⟩ := mem_entries m
      obtain rfl := u Output.refused [] a v value
      have := (kept i).run run
      rw [told] at this
      exact opens ((opens_constant fixed kept.ids (card_pos.1 (pos.trans_le this.1)) ..).1 o)
    · obtain ⟨_, m⟩ := List.exists_mem_of_ne_nil _ some
      obtain ⟨_, _, _, _, -, e⟩ := entry_of m
      exact all.2.2.2 _ e
  intro some
  obtain ⟨g, ⟨κ, D⟩, lucky, pass, may⟩ := lead.lucky some
  refine chance_pos _ (law_full g) (may.next (Sure.may (sure_map.2 (Sure.mono (P := id) (read ?_) fun _ u => ⟨pass, u⟩))))
  refine noted_down (l := []) (((noted_up (l := []) (Sure.and (Plays.lift (((plays_stopped D (fun _ => passes ..) few many good any has _
    (Subset.refl _)).and (plays_within (within_stopped D.table.pk t.signers) _ fun e m => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; trivial)).and (OnRequest.plays_picks D (fun _ => passes ..) few many good any has lucky _))
        .start) (noted_stopped D (fun _ => passes ..) few many good any has fixed opens))).and (Whole.serve _ _ (.start D))).mono ?_)
  rintro ⟨c, w, k⟩ ⟨⟨⟨⟨⟨⟨rid, view, o, vs, sh, picks, h⟩, placed⟩, picked⟩, -⟩, got⟩, whole⟩
  obtain ⟨a, pick⟩ := any.imp picked
  obtain ⟨z, got⟩ := got a pick
  have did (i) (n : i ∈ t.signers) : Released F T N (k.map (·.1)) w.log (view, o, vs) z i (request T N D.table.pk t rid I msg) := by
    obtain ⟨⟨_, rfl, run, ⟨_, _, s⟩, noted⟩, ⟨z, second⟩, z', third⟩ := h i n
    obtain rfl : run = 1 := placed _ s
    exact ⟨⟨⟨a, picks a pick⟩, 1, z, z', ⟨_, _, s⟩, noted, second, third⟩, 1, ⟨_, _, s⟩, got _ n⟩
  obtain ⟨-, run, began, mark⟩ := did j m
  obtain ⟨⟨_, s⟩, mark, rfl⟩ := List.mem_map.1 mark
  obtain ⟨p, _, _, _, hash, -⟩ := whole.2.marks _ mark
  obtain rfl : s = .some p.1 := hash
  obtain ⟨y, inside, -⟩ := least_pick (h := ⟨D.table.pk, committee T N⟩) (msg := msg) (x := ((rid, z.1.attempt), p.1)) whole
    ⟨_, z, request T N D.table.pk t rid I msg, I, rfl, rfl, rfl, rfl,
      many.trans (card_le_card fun i n => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (good i n).1⟩, .inl (did i n)⟩),
      fun i n _ => did i n, _, _, began, mark⟩
  exact List.ne_nil_of_mem ((value_blank k).symm ▸ inside)
end Graupel.Tamper.Strong.Steered
