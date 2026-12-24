import Graupel.Proof.Strong.Release.Split
import Graupel.Witness.Strong.Release.Claims
import Graupel.Witness.Strong.Release.PointSpec
/-! # Graupel: the rules on lists decide in both directions -/
noncomputable section
namespace Graupel.Control.Trace
open Classical Finset Function Common Common.Threshold
open Graupel.Release (entries Released)
open Graupel.Release.Marks (Mark releases released Excused ReleasedOn points pointGoal listGoal forgeList)
open Graupel.Proof.Hops.Core (highOf)
open Graupel.Release.Marks.Up (Off pointsVal pickedVal pointVal eventPoints spot point_of_pick mem_points fixed_point fixed_points
  fixed_picked fixed_spots)
open Graupel.OneMore.Up (Fine)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {g : (z : Oracle) → z.Ans} {α : Type}
  {c : Conf F T N} {k : List Mark} {h : Threshold.Holding types} {msg : Bytes}
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood

theorem sure_value {p : Prog Oracle Oracle.Ans α} {a} (e : fixed g p = .pure a) : Sure g p (· = a) :=
  sure_of fun _ m => (PMF.mem_support_pure_iff ..).1 (e ▸ m)
theorem sure_point (a : Many) : Sure g (pointGoal F T N k a c) (· = Off F T N g k a c.log) := sure_value (fixed_point ..)
/-- The least honest signer of a released attempt picked a point. -/
theorem least_pick (w : Whole g (c, k)) {x} (m : x ∈ releases F T N k c.log h msg) : ∃ y ∈ pickedVal F T N g c.log msg k h,
    ∃ j run r o I, c.log.Started j run (.sign r) ∧ r.aux = .inr (x.1.1, I) ∧ x.1.2 ∈ I ∧
      ∀ P, P j r o x.1.2 → y ∈ pointsVal F T N g c.log msg P := by
  obtain ⟨⟨view, o, v⟩, z, r, I, rfl, rfl, aux, attempt, enough, all, i, run, began, mark⟩ := m
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, some, -⟩ := answered_at w aux all began mark
  obtain ⟨j, hon, least⟩ := Set.exists_min_image {j | j ∈ r.signers ∧ (model F T N).Honest c.log r.share j} id (Set.toFinite _) ⟨i, some⟩
  obtain ⟨-, run, began, mark⟩ := all j hon.1 hon.2
  obtain ⟨⟨_, s⟩, mark, rfl⟩ := List.mem_map.1 mark
  obtain ⟨_, b, p, _, _, -, second, bodies, -, pick, -, -, held⟩ := answered_at w aux all began mark
  obtain ⟨y, at', -⟩ := point_of_pick g pick
  obtain ⟨⟨_, -, -, named⟩, -⟩ := w
  exact ⟨y, mem_points named.once began aux second bodies ⟨rfl, rfl, ⟨view, v, _, rfl, enough, all⟩, hon, least⟩ at', j, _, r, o, I,
    began, aux, attempt ▸ held, fun P u => mem_points named.once began aux second bodies (attempt ▸ u) at'⟩
theorem twin_of {a : Many} (ok : ∀ v ∈ a.2.2.map (Fine (fun y => g (.H y)) a.1.key a.2.1), v) (nd : a.2.2.Nodup)
    (two : ¬ (a.2.2.map (spot g a.1.key a.2.1)).Nodup) : ∃ s ∈ a.2.2, ∃ s' ∈ a.2.2, Fine (fun y => g (.H y)) a.1.key a.2.1 s ∧
      Fine (fun y => g (.H y)) a.1.key a.2.1 s' ∧ s ≠ s' ∧ spot g a.1.key a.2.1 s = spot g a.1.key a.2.1 s' :=
  by_contra fun no => two ((List.nodup_map_iff_inj_on nd).2 fun s m s' m' e => by_contra fun ne =>
    no ⟨s, m, s', m', ok _ (List.mem_map_of_mem m), ok _ (List.mem_map_of_mem m'), ne, e⟩)
theorem sure_list (a : Many) : Sure g (listGoal F T N k a c) (· = ((∀ v ∈ a.2.2.map (Fine (fun y => g (.H y)) a.1.key a.2.1), v) ∧
    a.2.2.Nodup ∧ (model F T N).Protects c.log true a.1 ∧ ((∃ s ∈ a.2.2, ¬ Excused F T N k c.log a.1 a.2.1 s.ct) ∨
      released F T N k c.log a.1 a.2.1 < a.2.2.length ∨ ¬ (a.2.2.map (spot g a.1.key a.2.1)).Nodup))) :=
  (sure_mapM (More.sure_verify c.log.pub a.1.key a.2.1) a.2.2).next ((sure_value (fixed_spots ..)).next rfl)
theorem released_none {w : Log (scheme F T N)} : released F T N k w h msg < 1 ↔ releases F T N k w h msg = ∅ := by
  rw [Nat.lt_one_iff, released, Set.ncard_eq_zero (Set.toFinite _), Set.image_eq_empty]

/-! ## Wins -/
theorem offHashOffPoint : OffHashOffPoint := fun E F T N C A => by
  unfold copies
  rw [Release.Marks.forgePoints, Release.Marks.success, Release.Marks.success, play_map, bind_map_left]
  exact goal_le fun g => (sure_whole A).mono fun r w => either ((sure_valid ..).next rfl) (sure_point _) fun ⟨⟨a, d⟩, e⟩ =>
    ⟨d, .inl ⟨_, List.mem_singleton_self _, a, fun m => e (a.1.2.symm ▸ excused_of w m)⟩⟩
theorem plainWins : PlainWins := fun E F T N C A => by
  refine le_trans ?_ (offHashOffPoint E F T N C A)
  rw [Release.forge, play_plain, bind_map_left, Release.Marks.success]
  exact goal_le fun g => (sure_whole A).mono fun r w => either ((sure_valid ..).next rfl) ((sure_valid ..).next rfl) fun ⟨a, e⟩ =>
    ⟨a, fun ⟨x, m, _⟩ => Set.notMem_empty x ((none_iff w a.2).2 e ▸ m)⟩
theorem listForms : ListForms := fun E F T N C => by
  refine ⟨fun A => ?_, fun A => goal_le fun g => sure_all _ fun r => either (sure_more ..) (sure_list _)
    fun ⟨a, b, d, e⟩ => ⟨a, b, d, .inr (.inl e)⟩⟩
  unfold copies
  rw [forgeList, Release.Marks.success, Release.Marks.success, play_map, bind_map_left]
  refine le_antisymm (goal_le fun g => sure_all _ fun r => either (sure_list _) ((sure_valid ..).next rfl) fun ⟨a, _, d, e⟩ =>
    ⟨⟨a _ List.mem_cons_self, d⟩, ?_⟩) (goal_le fun g => sure_all _ fun r => either ((sure_valid ..).next rfl) (sure_list _)
      fun ⟨⟨a, d⟩, e⟩ => ⟨fun _ m => List.mem_singleton.1 m ▸ a, List.nodup_singleton _, d, .inl ⟨_, List.mem_singleton_self _, e⟩⟩)
  rcases e with ⟨s, m, e⟩ | e | e
  · exact List.mem_singleton.1 m ▸ e
  · exact fun ⟨x, m, _⟩ => Set.notMem_empty x (released_none.1 e ▸ m)
  · exact (e (List.nodup_singleton _)).elim
theorem listWins : ListWins := fun E F T N C A => by
  have one (g) (r : Many × Conf F T N × List Mark) : Sure g (offOrTwin F T N r.2.2 r.1 r.2.1) (· = _) :=
    (sure_mapM (More.sure_verify r.2.1.log.pub r.1.1.key r.1.2.1) r.1.2.2).next ((sure_value (fixed_spots ..)).next rfl)
  exact ⟨goal_le fun g => (sure_whole A).mono fun r w => either (one g r) (sure_point _) fun ⟨a, b, d, e⟩ =>
      ⟨d, e.imp (fun ⟨s, m, off⟩ => ⟨s, m, a _ (List.mem_map_of_mem m), fun u =>
        off ((a _ (List.mem_map_of_mem m)).1.2.symm ▸ excused_of w u)⟩) (twin_of a b)⟩,
    goal_le fun g => sure_all _ fun r => either (one g r) (sure_list _) fun ⟨a, b, d, e⟩ => ⟨a, b, d, e.imp_right .inr⟩⟩
theorem twiceLoses : TwiceLoses := fun E F T N C A => by
  unfold copies
  simp only [Release.Marks.forgePoints, forgeList, Release.Marks.success, play_map, bind_map_left]
  have one {n m : ℕ} (g) (r : Forgery types × Conf F T N × List Mark) : Off F T N g r.2.2 (r.1.origin, r.1.msg, .replicate n r.1.sig) r.2.1.log →
      Off F T N g r.2.2 (r.1.origin, r.1.msg, .replicate (m + 1) r.1.sig) r.2.1.log := .imp_right fun
    | .inl ⟨_, a, b⟩ => .inl ⟨_, .head _, List.eq_of_mem_replicate a ▸ b⟩
    | .inr ⟨_, a, _, b, _, _, ne, _⟩ => (ne ((List.eq_of_mem_replicate a).trans (List.eq_of_mem_replicate b).symm)).elim
  refine ⟨chance_zero _ fun _ => sure_skip fun _ => (sure_point _).mono fun _ e u => ?_, le_antisymm
    (goal_le fun g => sure_all _ fun r => either (sure_point _) (sure_point _) (one g r))
    (goal_le fun g => sure_all _ fun r => either (sure_point _) (sure_point _) (one g r)),
    fun n m => chance_zero _ fun _ => sure_skip fun _ => (sure_list _).mono fun _ e u => ?_⟩
  · obtain ⟨-, ⟨_, a, -⟩ | ⟨_, a, -⟩⟩ := e ▸ u <;> cases a
  · obtain ⟨-, a, -, b⟩ := e ▸ u
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    exacts [by simp at b, by simp at a]
theorem beside : Beside := fun E F T N C A => by
  refine ⟨fun L => ?_, goal_le fun g => sure_all _ fun r => either (sure_point _)
    ((sure_mapM (More.sure_verify r.2.1.log.pub r.1.1.key r.1.2.1) r.1.2.2).next rfl) ?_⟩
  · rw [Release.Marks.forgePoints, Release.Marks.success, Release.Marks.success, play_map, bind_map_left]
    exact goal_le fun g => sure_all _ fun r => either (sure_point _) (sure_point _) (.imp_right (.imp
      (.imp fun _ => .imp_left (List.mem_append_right _)) fun ⟨s, m, s', m', u⟩ =>
        ⟨s, List.mem_append_right _ m, s', List.mem_append_right _ m', u⟩))
  · rintro ⟨-, ⟨s, m, a, -⟩ | ⟨s, m, -, -, a, -⟩⟩ <;> exact ⟨_, List.mem_map_of_mem m, a⟩
theorem fine_of (c : Conf F T N) {pk s} (u : Sure g (accepts (fun x => call (Oracle.H x)) 55 pk msg s) id) :
    Fine (fun y => g (.H y)) pk msg s :=
  let ⟨_, ⟨a, e⟩, _⟩ := (u.and (More.sure_verify (F := F) (T := T) (N := N) c.log.pub pk msg s)).may.exists; e ▸ a
theorem high_moved {pk : PK} (h : ∃ s, Opens pk s) {δ : Vec 5 Fq} (b : size (centred (pk.A.app δ)) ≤ 16000) :
    highOf (fun y => g (.H y)) pk { (forged T N g pk msg).sig with z := (forged T N g pk msg).sig.z + δ } = 0 := by
  have o := epsilon_spec h
  refine funext fun i => high_zero' ?_
  simp only [forged]
  have add (x : Vec 5 Fq) : pk.A.app (x + δ) = pk.A.app x + pk.A.app δ :=
    eq_add_of_sub_eq ((app_sub ..).symm.trans (by rw [add_sub_cancel_right]))
  rw [add, add_sub_right_comm, app_scale, ← scale_sub]
  exact size_le_iff.1 ((size_add ..).trans (add_le_add (size_scale_challenge _ o.2) b)) i
theorem twinsWin : TwinsWin := fun E F T N C t I msg few many good any has passes lie => by
  intro A
  have key g : Sure g (Release.Marks.play F T N C A) fun r => (∀ v ∈ r.1.2.2.map (Fine (fun y => g (.H y)) r.1.1.key r.1.2.1), v) ∧
      r.1.2.2.Nodup ∧ (model F T N).Protects r.2.1.log true r.1.1 ∧ ¬ (r.1.2.2.map (spot g r.1.1.key r.1.2.1)).Nodup := by
    refine sure_bind.2 (sure_map.2 (sure_deal.mono ?_))
    rintro _ ⟨D, rfl, opens⟩
    have k := epsilon_spec (kernel D.table.pk.A)
    let σ (i : Fin 57) : Sig :=
      { (forged T N g D.table.pk msg).sig with z := (forged T N g D.table.pk msg).sig.z + epsilon (Kernel D.table.pk.A) i }
    refine Sure.mono (lift (P := fun r => Shape D.table C 1024 (fun _ _ c => ∀ h new aux, c ≠ .reshare h new aux) r.2.log ∧
        r.1 = (⟨D.table.pk, committee T N⟩, msg, [σ 0, σ 1])) (Plays.bind (plays_stopped (g := g) (msg := msg) (lie := lie) D
      (fun _ => passes ..) few many good any has _ (Subset.refl _)) ?_) []) ?_
    · rintro ⟨c, w⟩ ⟨rid, -, -, -, sh, -⟩
      refine Plays.map (Plays.map (Sure.mono (plays_breaker _) ?_))
      rintro _ ⟨e, e'⟩
      refine ⟨e' ▸ sh.more le_rfl ?_, by rw [e]; rfl⟩
      rintro _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> (rintro _ _ _ rfl; cases u)
    rintro ⟨a, w, l⟩ ⟨sh, rfl⟩
    have fine (i) : Fine (fun y => g (.H y)) D.table.pk msg (σ i) :=
      fine_of w (moved_accepted opens (k.2 i).1 (k.2 i).2)
    refine ⟨?_, List.nodup_cons.2 ⟨fun m => ?_, List.nodup_singleton _⟩, protects sh few fun _ _ _ _ _ u => u _ _ _ rfl,
      fun nd => (List.nodup_cons.1 nd).1 (List.mem_singleton.2 ?_)⟩
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl) <;> exact fine _
    · simpa using k.1 (add_left_cancel (congrArg (·.z) (List.mem_singleton.1 m)))
    · unfold spot
      rw [high_moved opens (k.2 0).2, high_moved opens (k.2 1).2]
  exact ⟨chance_one _ fun g => (key g).bind fun _ ⟨a, b, d, e⟩ => (sure_point _).mono fun _ u => u ▸ ⟨d, .inr (twin_of a b e)⟩,
    chance_one _ fun g => (key g).bind fun _ ⟨a, b, d, e⟩ => (sure_list _).mono fun _ u => u ▸ ⟨a, b, d, .inr (.inr e)⟩⟩

/-! ## The excuse -/
variable (g c h msg) in
/-- The least honest signer of the request r picked the point y for the attempt a. -/
def At (r : Request types) (a : Attempt) (y : Bytes) : Prop := ∃ i run o z n rid I v x,
  Event.step (S := scheme F T N) i run (.inr (Input.openers o)) (Output.valueShares z) n ∈ c.log.events ∧
  More.Opened c.log i run r v ∧ r.aux = .inr (rid, I) ∧ a ∈ I ∧ bodiesOf F T N c.log i rid = some x ∧
  IsLeast {j | j ∈ r.signers ∧ (model F T N).Honest c.log h j} i ∧
  pointVal g c.log.pub.A (Proof.Hops.Core.muOf (fun y => g (.H y)) c.log.pub.pk msg) r.signers rid x o a = some y
theorem At.one (w : Whole g (c, k)) {r a y y'} (u : At g c h msg r a y) (u' : At g c h msg r a y') : y = y' := by
  obtain ⟨⟨l, tied, -, -⟩, -⟩ := w
  obtain ⟨i, run, o, z, n, rid, I, v, x, ev, op, aux, held, b, least, pt⟩ := u
  obtain ⟨i', run', o', z', n', rid', I', v', x', ev', op', aux', -, b', least', pt'⟩ := u'
  obtain rfl := least.unique least'
  cases aux.symm.trans aux'
  obtain rfl := tied.alone _ _ _ _ _ _ _ _ _ _ _ op op' aux aux held held
  cases (tied.second _ _ _ _ _ ev).2.2 _ _ _ ev'
  cases b.symm.trans b'
  exact Option.some.inj (pt.symm.trans pt')
theorem at_of (w : Whole g (c, k)) {y} (m : y ∈ pickedVal F T N g c.log msg k h) :
    ∃ r o a, r.share = h ∧ r.msg = msg ∧ ReleasedOn F T N k c.log r o a ∧ At g c h msg r a y := by
  have ⟨⟨_, tied, _, named⟩, _⟩ := w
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
  obtain ⟨rfl, rfl, rel, least⟩ := v
  obtain ⟨view, v', z, rfl, enough, all⟩ := id rel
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
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, held⟩ := answered_at w aux all began mark'
  obtain ⟨⟨_, view', _, _, _, first⟩, -, -⟩ := tied.second _ _ _ _ _ ev
  cases named.once _ _ _ _ ⟨_, _, ev'⟩ ⟨_, _, first⟩
  exact ⟨_, _, _, rfl, rfl, rel, _, _, _, _, _, _, I, view', _, ev, ⟨_, _, _, first⟩, aux, held, q', least, pt⟩
theorem onePoint : OnePoint := fun _ _ _ _ _ A => chance_one _ fun g => (sure_whole A).bind fun r w =>
  sure_map.2 ((sure_value (fixed_picked ..)).mono fun _ e => e ▸ ⟨fun q a => epsilon (At g r.2.1 r.1.1 r.1.2 q a), fun _ m =>
    let ⟨q, o, a, u, u', rel, at'⟩ := at_of (c := r.2.1) (k := r.2.2) w m
    ⟨q, o, a, u, u', rel, At.one (k := r.2.2) w at' (epsilon_spec ⟨_, at'⟩)⟩⟩)
theorem excusesPoint : ExcusesPoint := fun E F T N C t I msg few many good any has ε most pos right alike passes B => by
  refine le_trans ?_ (excuses E F T N C t I msg few many good any has ε most pos right alike passes)
  let first := Release.Marks.play F T N C fun y => (y.1.pk, ·) <$> stopped F T N id y.1.pk t I msg t.signers
  have split {β : Type} (f : PK → ByAttempt Pick → Player F T N β) : Release.Marks.play F T N C (fun y =>
      stopped F T N id y.1.pk t I msg t.signers >>= f y.1.pk) = first >>= fun r => (f r.1.1 r.1.2).serve host r.2 := by
    simp only [first, Release.Marks.play, LawfulMonad.bind_assoc, Proof.Text.serve_map, bind_map_left]
    exact bind_congr fun _ => Law.serve_bind ..
  have a := split fun pk _ => pure pk
  have b := split fun pk _ => breaker F T N pk msg
  rw [Release.forge, play_plain, bind_map_left, Release.Marks.success]
  erw [a, b]
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine goal_le fun g => Sure.mono ((sure_whole _).and (show Sure g first fun r => ∃ D : Dealt, r.1.1 = D.table.pk ∧
    (∃ s, Opens D.table.pk s) ∧ ∃ rid, Shape D.table C 1024 (Asked T N D.table.pk t rid I msg t.signers) r.2.1.log from
      sure_bind.2 (sure_map.2 (sure_deal.mono ?_)))) ?_
  · rintro _ ⟨D, rfl, opens⟩
    exact Sure.mono (lift (P := fun r => ∃ D : Dealt, r.1.1 = D.table.pk ∧ (∃ s, Opens D.table.pk s) ∧
      ∃ rid, Shape D.table C 1024 (Asked T N D.table.pk t rid I msg t.signers) r.2.log) (Plays.map (Sure.mono
      (plays_stopped D (fun _ => passes _) few many good any has _ (Subset.refl _))
        fun _ ⟨rid, _, _, _, u, _⟩ => ⟨D, rfl, opens, rid, u⟩)) []) fun _ u => u
  rintro ⟨⟨_, c⟩, w, l⟩ ⟨whole, D, rfl, opens, rid, sh⟩
  have safe := protects sh few (by rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u)
  by_cases none : releases F T N l w.log ⟨D.table.pk, committee T N⟩ msg = ∅
  · refine .inr (sure_bind.2 (Sure.mono (asks_keep _ (P := (· = forged T N g D.table.pk msg)) ?_ _) ?_))
    · have first : Sure g (digest (fun x => call (Oracle.H x)) D.table.pk msg) (· = digestOf g D.table.pk msg) := rfl
      exact first.next ((sure_ask _).next ((sure_ask _).next (sure_pure.2 rfl)))
    rintro ⟨_, _⟩ ⟨rfl, rfl⟩
    exact sure_map.2 (sure_map.2 ((forged_accepted opens).mono fun _ v =>
      ⟨⟨v, safe⟩, (none_iff (f := forged T N g D.table.pk msg) whole safe).1 none⟩))
  obtain ⟨y, m⟩ := Set.nonempty_iff_ne_empty.2 none
  refine .inl (sure_bind.2 (sure_pure.2 (sure_skip fun σ => ?_)))
  have again : Sure g (recompute (fun y => call (Oracle.H y)) D.table.pk msg σ) fun r =>
      r.1 ++ w1Encode r.2.1 = spot g D.table.pk msg σ := Sure.mono (sure_value (Proof.Sign.yields_recompute
    (ev := fixed g) (v := fun y => g (.H y)) (fun _ _ => rfl) _ _ _).fixed) fun _ e => by rw [e]; rfl
  refine (sure_point _).next (sure_bind.2 (again.mono fun r e => (sure_value (fixed_points ..)).next fun ⟨⟨_, u⟩, all⟩ => ?_))
  obtain ⟨_, u, -, off⟩ | ⟨_, a, _, b, -, -, ne, -⟩ := u
  swap; · exact ne ((List.mem_singleton.1 a).trans (List.mem_singleton.1 b).symm)
  obtain rfl := List.mem_singleton.1 u
  obtain ⟨p, inside, j, run, q, o, I', began, aux, held, move⟩ := least_pick whole m
  have same : I' = I := by
    obtain ⟨-, u⟩ | ⟨-, u⟩ := sh.started _ _ _ began <;> cases u
    cases aux; rfl
  exact off ((all _ (move _ (same ▸ held))).trans e ▸ inside)
end Graupel.Control.Trace
namespace Graupel.Control
theorem plainWins : PlainWins := Trace.plainWins
theorem offHashOffPoint : OffHashOffPoint := Trace.offHashOffPoint
theorem listForms : ListForms := Trace.listForms
theorem listWins : ListWins := Trace.listWins
theorem twiceLoses : TwiceLoses := Trace.twiceLoses
theorem beside : Beside := Trace.beside
theorem onePoint : OnePoint := Trace.onePoint
theorem twinsWin : TwinsWin := Trace.twinsWin
theorem excusesPoint : ExcusesPoint := Trace.excusesPoint
end Graupel.Control
