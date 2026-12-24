import Graupel.Adaptive.Quantum.Proof.Strong.MirrorLog
import Graupel.Adaptive.Quantum.Proof.Strong.Split
import Graupel.Adaptive.Quantum.Witness.StrongSpec
import Graupel.Adaptive.Whole.Witness.Controls
import Graupel.Witness.Strong.Release.Points
/-! # The strong forms under adaptive corruption: wins and losses of the two goals -/
noncomputable section
namespace Graupel.Adaptive.Strong.Control
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Adaptive.Control Graupel.Adaptive.Strong.Split
open Graupel.Control.Trace (sure_of)
open Graupel.OneMore.Up (Fine)
open Graupel.Release.Marks.Up (pointVal)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {g : (z : Query) → z.Ans} {α β : Type}
  {c : Config (scheme F T N)} {k : List Mark} {h : Threshold.Holding types} {msg : Bytes}
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood

/-! ## Runs -/
variable (F T N) in
/-- The run of the game with the record. -/
def run (A : Threshold.Adversary (scheme F T N) α) : Prog Query Query.Ans (α × Config (scheme F T N) × List Mark) :=
  ((deal F T N).via fun z => call (R := Query.Ans) (.inl z)) >>= fun d => (A (d.1, fun _ => none)).serve (answer F T N) (begun F T N d, [])
theorem success_run (win : List Mark → Goal (scheme F T N) α) (A) :
    success F T N win A = (Env.random Query.law).Pr (run F T N A >>= fun r => win r.2.2 r.1 r.2.1) := by
  simp only [success, run, scheme, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]; rfl
theorem run_map (f : α → β) (A : Threshold.Adversary (scheme F T N) α) :
    run F T N (fun y => f <$> A y) = (fun r => (f r.1, r.2)) <$> run F T N A := by
  simp only [run, _root_.map_bind, Proof.Text.serve_map]
theorem traced_start (D : Dealt) : Traced g (begun F T N (D.table, D.state E T N), []) := by
  have := Graupel.Control.Trace.Whole.start (g := oraOf g) (F := Adaptive.Control.keyed F (prfOf g)) (T := T) (N := N) (C := ∅) D
  rw [Dealt.start, Finset.toList_empty] at this
  exact this
theorem sure_run {A : Threshold.Adversary (scheme F T N) α} {P} (u : ∀ D : Dealt, (∃ s, Opens D.table.pk s) →
    Sure g ((A (D.table, fun _ => none)).serve (answer F T N) (begun F T N (D.table, D.state E T N), [])) P) : Sure g (run F T N A) P :=
  sure_bind.2 (sure_left (sure_deal.mono (by rintro _ ⟨D, rfl, o⟩; exact u D o)))
theorem sure_traced (A : Threshold.Adversary (scheme F T N) α) : Sure g (run F T N A) fun r => Traced g r.2 :=
  sure_run fun D _ => Traced.serve _ _ (traced_start D)
theorem unnoted {p : Adaptive.Control.Player F T N α} {P} {w : Config (scheme F T N)} (u : Sure g (p.serve (model F T N).answer w) P) (l) :
    Sure g (p.serve (answer F T N) (w, l)) fun r => P (r.1, r.2.1) := sure_map.1 (unrecorded F T N p w l ▸ u)
/-- A goal that holds whenever another does, on all runs. -/
theorem goal_le {p : Prog Query Query.Ans α} {f f' : α → Prog Query Query.Ans Prop}
    (u : ∀ g, Sure g p fun a => Sure g (f a) Not ∨ Sure g (f' a) id) :
    (Env.random Query.law).Pr (p >>= f) ≤ (Env.random Query.law).Pr (p >>= f') := by
  refine (Live.random_le _ (p' := p >>= f') (p'' := p >>= fun _ => pure False) fun g => Live.fixed_le ((u g).mono fun a u => ?_)).trans_eq ?_
  · rcases u with u | u
    · rw [Live.fixed_zero u]; exact zero_le
    · rw [Live.fixed_one u]; exact (PMF.coe_le_one ..).trans le_self_add
  · rw [chance_zero (p := p >>= fun _ => pure False) _ fun g => sure_skip fun _ => id, add_zero]
theorem either {p q : Prog Query Query.Ans Prop} {P Q : Prop} (a : Sure g p (· = P)) (b : Sure g q (· = Q)) (u : P → Q) :
    Sure g p Not ∨ Sure g q id :=
  (Classical.em P).symm.imp (fun n => a.mono fun _ e => e ▸ n) fun y => b.mono fun _ e => e ▸ u y
theorem sure_value {p : Prog Query Query.Ans α} {a} (e : fixed g p = .pure a) : Sure g p (· = a) :=
  sure_of fun _ m => (PMF.mem_support_pure_iff ..).1 (e ▸ m)
theorem sure_point (a : Many) : Sure g (pointGoal F T N k a c) (· = Off F T N g k a c.log) := sure_value (fixed_point ..)
theorem sure_fine (pk m s) : Sure g (accepts ask 55 pk m s) (· = Fine (hashOf g) pk m s) :=
  sure_value (OneMore.Up.yields_accepts (ora g) pk m s).fixed
theorem sure_valid (f : Forgery types) : Sure g ((model F T N).valid c.log 4 f)
    (· = (Fine (hashOf g) f.origin.key f.msg f.sig ∧ (model F T N).Protects c.log true f.origin)) := (sure_fine ..).next rfl
theorem sure_hash (y : Forgery types × Sig) : Sure g (hashGoal F T N k y c) (· = (First F T N g y c ∧
    (¬ Excused F T N c.log k y.1.origin y.1.msg y.1.sig.ct ∨ Second g y))) := (sure_valid _).next ((sure_fine ..).next rfl)

/-! ## Wins -/
theorem offHashOffPoint : OffHashOffPoint := fun _ F T N A => by
  unfold copies doubled
  rw [forgePoints, forgeHashes, success_run, success_run, run_map, run_map, bind_map_left, bind_map_left]
  exact goal_le fun g => (sure_traced A).mono fun r w => either (sure_hash _) (sure_point _) fun ⟨⟨a, d⟩, e⟩ =>
    ⟨d, .inl ⟨_, List.mem_singleton_self _, a, fun m => e.elim (· (a.1.2.symm ▸ excused_of w m)) (·.2.2 rfl)⟩⟩
theorem step_up {i run x o n} : Event.step (S := Graupel.scheme (Adaptive.Control.keyed F (prfOf g)) T N) i run x o n ∈
    (down (prfOf g) (clean F T N c)).log.events ↔ Event.step (S := scheme F T N) i run x o n ∈ c.log.events := step_down.trans step_clean
theorem started_up {i run t} : (down (prfOf g) (clean F T N c)).log.Started i run t ↔ c.log.Started i run t :=
  exists₂_congr fun _ _ => step_up
theorem once_of (w : Traced g (c, k)) (i r t t') (a : c.log.Started i r t) (b : c.log.Started i r t') : t = t' :=
  let ⟨⟨_, _, _, named⟩, _⟩ := w; named.once _ _ _ _ (started_up.2 a) (started_up.2 b)
theorem plainWins : PlainWins := fun _ F T N A => by
  have e : forgeUnreleased F T N A = (Env.random Query.law).Pr (run F T N A >>= fun r => (model F T N).forged 4
      (fun w f => ∀ y z, (model F T N).New w (Released F T N (r.2.2.map (·.1)) w y z) true 4 f) r.1 r.2.1) := by
    have onto (p : Adaptive.Control.Player F T N (Forgery types)) (s) := Out.serve_onto (H := answer F T N) (h := Adaptive.answer F T N)
      (fun s => (s.1, s.2.map (·.1))) (fun x s => (Proof.Text.map_twice ..).trans (by
        simp only [Adaptive.answer, List.map_append, List.map_map, comp_def, List.map_id'])) p s
    simp only [forgeUnreleased, run, scheme, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind] at onto ⊢
    refine congrArg _ (bind_congr fun d => ?_)
    erw [← onto _ (begun F T N d, [])]
    simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  unfold doubled
  rw [e, forgeHashes, success_run, run_map, bind_map_left]
  refine goal_le fun g => (sure_traced A).mono fun r w => either ((sure_valid _).next rfl) (sure_hash _) fun ⟨a, new⟩ => ⟨a, .inl ?_⟩
  rintro ⟨q, o, _, z, a, b, ⟨view, v, -, enough, all⟩, -⟩
  refine new (view, o, v) z _ .first ⟨q, ⟨a, b⟩, a ▸ enough, a ▸ all, fun _ _ _ ⟨_, _, e, run, s, _, _, _, ev, n⟩ => ?_⟩
  obtain ⟨⟨_, -, -, named⟩, -⟩ := id w
  obtain ⟨_, s', m⟩ := named.noted _ _ _ ⟨_, _, _, step_up.2 ev, n⟩
  cases once_of w _ _ _ _ s (started_up.1 s')
  exact ⟨e ▸ m, nofun⟩
theorem twiceLoses : TwiceLoses := fun _ F T N A => by
  unfold copies
  simp only [forgePoints, success_run, run_map, bind_map_left]
  have one {n m : ℕ} (g) (r : Forgery types × Config (scheme F T N) × List Mark) :
      Off F T N g r.2.2 (r.1.origin, r.1.msg, .replicate n r.1.sig) r.2.1.log →
      Off F T N g r.2.2 (r.1.origin, r.1.msg, .replicate (m + 1) r.1.sig) r.2.1.log := .imp_right fun
    | .inl ⟨_, a, b⟩ => .inl ⟨_, .head _, List.eq_of_mem_replicate a ▸ b⟩
    | .inr ⟨_, a, _, b, _, _, ne, _⟩ => (ne ((List.eq_of_mem_replicate a).trans (List.eq_of_mem_replicate b).symm)).elim
  refine ⟨chance_zero _ fun _ => sure_skip fun _ => (sure_point _).mono fun _ e u => ?_, le_antisymm
    (goal_le fun g => sure_all _ fun r => either (sure_point _) (sure_point _) (one g r))
    (goal_le fun g => sure_all _ fun r => either (sure_point _) (sure_point _) (one g r))⟩
  obtain ⟨-, ⟨_, a, -⟩ | ⟨_, a, -⟩⟩ := e ▸ u <;> cases a
theorem fine_of {pk s} (u : Sure (oraOf g) (accepts (fun x => call (Oracle.H x)) 55 pk msg s) id) : Fine (hashOf g) pk msg s :=
  let ⟨_, ⟨a, e⟩, _⟩ := ((sure_left (g := g) u).and (sure_fine pk msg s)).may.exists; e ▸ a
theorem twinsWin : TwinsWin := fun E F T N t I msg one many good any has passes lie C few => by
  intro A
  have key g : Sure g (run F T N A) fun r => First F T N g r.1 r.2.1 ∧ Second g r.1 ∧
      spot g r.1.1.origin.key r.1.1.msg r.1.1.sig = spot g r.1.1.origin.key r.1.1.msg r.1.2 := by
    refine sure_run fun D opens => unnoted (P := fun r => First F T N g r.1 r.2 ∧ Second g r.1 ∧
      spot g r.1.1.origin.key r.1.1.msg r.1.1.sig = spot g r.1.1.origin.key r.1.1.msg r.1.2) ?_ []
    have k := epsilon_spec (kernel D.table.pk.A)
    unfold A
    rw [← relay_stopped (prf := prfOf g)]
    refine sure_serve_bind.2 ((plays_lifted (w := start F T N (D.table, D.state E T N)) (down_start D ▸ plays_stopped (msg := msg) (lie := lie) D
      (fun _ => passes ..) (C := ∅) one many (fun j m => ⟨good j m, notMem_empty j⟩) any has _ (Subset.refl _))).mono ?_)
    rintro r ⟨rid, -, -, -, sh, -⟩
    refine sure_serve_bind.2 ((real_falls few sh).mono fun r' ⟨f, _⟩ => ?_)
    rw [twins, Adaptive.Control.lifted, Hop.via_map]
    refine sure_serve_bind.2 ((sure_breaker ..).mono ?_)
    rintro _ ⟨e, e'⟩
    rw [e, e']
    have fine (i) := fine_of (g := g) (moved_accepted (T := T) (N := N) (msg := msg) opens (k.2 i).1 (k.2 i).2)
    have safe := protects (w := down (prfOf g) r'.2) (f.shape sh) few (by rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u)
    refine ⟨⟨fine 0, alike.protects.2 safe⟩, ⟨fine 1, rfl, fun e => ?_⟩, ?_⟩
    · simpa using k.1 (add_left_cancel (congrArg (·.z) e))
    · exact congrArg (fun v => _ ++ w1Encode v) ((Trace.high_moved (g := oraOf g) opens (k.2 0).2).trans (Trace.high_moved opens (k.2 1).2).symm)
  rw [forgePoints, forgeHashes, success_run, success_run, run_map, bind_map_left]
  exact ⟨chance_one _ fun g => (key g).bind fun _ ⟨a, b, e⟩ => (sure_point _).mono fun _ u => u ▸
      ⟨a.2, .inr ⟨_, .head _, _, .tail _ (.head _), a.1, b.1, b.2.2.symm, e⟩⟩,
    chance_one _ fun g => (key g).bind fun _ ⟨a, b, _⟩ => (sure_hash _).mono fun _ u => u ▸ ⟨a, .inr b⟩⟩

/-! ## One point for each attempt -/
variable (g c h msg) in
/-- The least signer of the request r that is never corrupted picked the point y for the attempt a. -/
def At (r : Request types) (a : Attempt) (y : Bytes) : Prop := let w := (down (prfOf g) (clean F T N c)).log
  ∃ i run o z n rid I v x, Event.step (S := Graupel.scheme (Adaptive.Control.keyed F (prfOf g)) T N) i run (.inr (Input.openers o)) (Output.valueShares z) n ∈ w.events ∧
    More.Opened w i run r v ∧ r.aux = .inr (rid, I) ∧ a ∈ I ∧ bodiesOf F T N c.log i rid = some x ∧
    IsLeast {j | j ∈ r.signers ∧ (model F T N).Honest c.log h j} i ∧
    pointVal (oraOf g) c.log.pub.A (Proof.Hops.Core.muOf (hashOf g) c.log.pub.pk msg) r.signers rid x o a = some y
theorem At.one (w : Traced g (c, k)) {r a y y'} (u : At g c h msg r a y) (u' : At g c h msg r a y') : y = y' := by
  obtain ⟨⟨l, tied, -, -⟩, -⟩ := w
  obtain ⟨i, run, o, z, n, rid, I, v, x, ev, op, aux, held, b, least, pt⟩ := u
  obtain ⟨i', run', o', z', n', rid', I', v', x', ev', op', aux', -, b', least', pt'⟩ := u'
  obtain rfl := least.unique least'
  cases aux.symm.trans aux'
  obtain rfl := tied.alone _ _ _ _ _ _ _ _ _ _ _ op op' aux aux held held
  cases (tied.second _ _ _ _ _ ev).2.2 _ _ _ ev'
  cases b.symm.trans b'
  exact Option.some.inj (pt.symm.trans pt')
theorem at_of (w : Traced g (c, k)) {y} (m : y ∈ pickedVal F T N g c.log k h msg) :
    ∃ r o a z, r.share = h ∧ r.msg = msg ∧ ReleasedOn F T N c.log k r o a z ∧ At g c h msg r a y := by
  obtain ⟨⟨l, tied, -, named⟩, w⟩ := w
  obtain ⟨_, a₀, b⟩ := List.mem_flatten.1 m
  obtain ⟨e, ev, rfl⟩ := List.mem_map.1 a₀
  unfold eventPoints at b
  split at b
  swap; · cases b
  next i run o _ _ =>
  cases q : requestOf F T N c.log i run <;> rw [q] at b
  · cases b
  next r =>
  obtain ⟨r, rid⟩ := r
  cases q' : bodiesOf F T N c.log i rid <;> simp only [q', Option.elim] at b
  · cases b
  obtain ⟨a, -, pt⟩ := List.mem_filterMap.1 b
  split_ifs at pt with v
  obtain ⟨rfl, rfl, ⟨z, rel⟩, least⟩ := v
  obtain ⟨view, v', rfl, -, all⟩ := id rel
  obtain ⟨e, ev', u⟩ := List.exists_of_findSome?_eq_some q
  split at u
  swap; · cases u
  split_ifs at u with same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨⟨_, I⟩, aux, e⟩ := Option.map_eq_some_iff.1 u
  cases e
  replace aux := Sum.getRight?_eq_some_iff.1 aux
  obtain ⟨-, ρ, began, mark⟩ := all _ least.1.1 least.1.2
  obtain ⟨⟨_, s⟩, mark', rfl⟩ := List.mem_map.1 mark
  obtain ⟨_, _, _, _, -, -, third, live⟩ := w.marks _ mark'
  obtain ⟨_, _, _, _, ⟨_, _, _, opened⟩, aux', held⟩ := tied.third _ _ _ _ _ third
  cases named.once _ _ _ _ (started_up.2 began) ⟨_, _, opened⟩
  cases aux.symm.trans aux'
  obtain ⟨⟨_, view', _, _, _, first⟩, -, -⟩ := tied.second _ _ _ _ _ (step_up.2 ev)
  cases named.once _ _ _ _ ⟨_, _, step_up.2 ev'⟩ ⟨_, _, first⟩
  exact ⟨_, _, _, z, rfl, rfl, rel, _, _, _, _, _, _, I, view', _, step_up.2 ev, ⟨_, _, _, first⟩, aux, held _ live, q', least, pt⟩
theorem onePoint : OnePoint := fun _ _ _ _ A => (success_run ..).trans (chance_one _ fun g => (sure_traced A).bind fun r w =>
  sure_map.2 ((sure_value (fixed_picked ..)).mono fun _ e => e ▸ ⟨fun q a => epsilon (At g r.2.1 r.1.1 r.1.2 q a), fun _ m =>
    let ⟨q, o, a, z, u, u', rel, at'⟩ := at_of (c := r.2.1) (k := r.2.2) w m
    ⟨q, o, a, z, u, u', rel, At.one (k := r.2.2) w at' (epsilon_spec ⟨_, at'⟩)⟩⟩))
end Graupel.Adaptive.Strong.Control
