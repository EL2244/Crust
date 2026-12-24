import Graupel.Witness.Strong.Claims
/-! # Graupel: the stronger games hold the ordinary one, and only picked hashes are excused -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
open Graupel.LastMessage (Does)
open Graupel.Mirror (marksVal eventVal pickVal)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {α β : Type}

theorem wonTwice : WonTwice := fun _ F T N C msg few => chance_one _ fun _ => sure_game fun D _ opens =>
  Sure.mono (plays_twins _ opens) (by
    rintro _ ⟨s, s', ⟨e, e'⟩, a, b, ct, ne⟩
    rw [e, e']
    exact sure_bind.2 (sure_map.2 (a.mono fun _ v => sure_bind.2 (b.mono fun _ v' =>
      ⟨⟨v, protects (shape_start D) few fun _ _ _ _ _ => id⟩, v', ct, ne⟩))))

/-! ## One set of inputs for the last two rounds -/
/-- Step W2 runs on the openers o at signers in run 1, and step W3 on the values v. -/
def Only (S : Finset Party) (o : Attempt → ByParty Opener) (v : ByAttempt (Fin P4)) : Event (scheme F T N) → Prop
  | .step c run (.inr (.openers o')) .. => o' = o ∧ run = 1 ∧ c ∈ S
  | .step _ _ (.inr (.values v')) .. => v' = v
  | _ => True
theorem plays_only {t : Task} {I msg lie} (D : Dealt) : Plays g (stopped F T N lie D.table.pk t I msg t.signers) (D.start F C)
    fun r => ∃ o v, (∀ a, (v a).isSome → (r.1 a).isSome) ∧ ∀ e ∈ r.2.log.events, Only t.signers o v e := by
  let J (e : Event (scheme F T N)) := ∀ o v, Only t.signers o v e
  have r {run x} (h : ∀ j o n, J (.step j run x o n) := by exact fun _ _ _ _ _ => trivial) :
      Causing J (round F T N run x t.signers.toList) := within_round _ fun j _ => h j
  have first : Causing J (requested F T N D.table.pk t I msg t.signers.toList) := by
    unfold requested prepare
    refine Does.then ?_ fun _ => Does.over r fun _ => trivial
    refine Does.then ?_ fun _ => Does.then ?_ fun _ => Does.then ?_ fun _ => Does.then ?_ fun _ => trivial <;> exact r
  unfold stopped
  refine (plays_within first _ fun e m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact fun _ _ => trivial).bind ?_
  rintro ⟨⟨⟨rid, x⟩, _⟩, w⟩ u
  refine (plays_within (within_asks _) w u).bind fun ⟨o, w⟩ u => (plays_within (within_asks _) w u).bind fun ⟨_, w⟩ u =>
    (plays_within (within_asks _) w u).bind fun ⟨c, w⟩ u => ?_
  have second : Causing (fun e => ∀ v, Only t.signers o v e) (round F T N 1 (.inr (.openers o)) t.signers.toList) :=
    within_round _ fun j m _ _ _ => ⟨rfl, rfl, mem_toList.1 m⟩
  have third (v) : Causing (Only t.signers o v) (round F T N 1 (.inr (.values v)) t.signers.toList) :=
    within_round _ fun _ _ _ _ => rfl
  refine (plays_within second w fun e m => u e m o).bind fun ⟨_, w⟩ u => Plays.map ?_
  exact Sure.mono (plays_within (third _) w fun e m => u e m _) fun _ z => ⟨o, _, fun a s => by simpa using s, z⟩
theorem onlyPicked : OnlyPicked := fun E F T N C t I msg few many good any has passes lie => by
  refine chance_one _ fun g => sure_game fun D _ opens => Plays.bind ((plays_whole (g := g) (msg := msg) (lie := lie) D
    (fun _ => passes ..) few many good any has).and (plays_only D)) ?_
  rintro ⟨c, w⟩ ⟨⟨rid, view, x, o, v', ⟨sh, -, val, h⟩, bodies⟩, o₀, v₀, some', only⟩
  refine Plays.map (Sure.mono (plays_breaker _) ?_)
  rintro ⟨f, w'⟩ ⟨e, e'⟩
  obtain rfl : w = w' := e'.symm
  obtain rfl : f = forged T N g D.table.pk msg := e
  have no : ∀ i r k new aux, ¬ Asked T N D.table.pk t rid I msg t.signers i r (.reshare k new aux) := by
    rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u
  refine sure_map.2 (sure_bind.2 (sure_map.2 ((forged_accepted opens).mono fun _ ok => (sure_marks ..).next ?_)))
  refine (Classical.em _).symm.imp (fun u => ⟨⟨ok, protects sh few no⟩, u⟩) fun u => ?_
  obtain ⟨l, a, b⟩ := List.mem_flatten.1 u
  obtain ⟨ev, m, rfl⟩ := List.mem_map.1 a
  obtain ⟨j, mj⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  obtain rfl : o = o₀ := let ⟨_, ⟨_, z⟩, _⟩ := h j mj; (only _ z).1
  unfold eventVal at b
  split at b
  swap; · cases b
  next i run o' _ _ =>
  obtain ⟨rfl, rfl, mi⟩ := only _ m
  cases q : requestOf F T N w.log i 1 <;> rw [q] at b
  · cases b
  next y =>
  obtain rfl : y = (request T N D.table.pk t rid I msg, rid) := by
    obtain ⟨e, ev, u⟩ := List.exists_of_findSome?_eq_some q
    split at u
    swap; · cases u
    obtain ⟨-, v⟩ | ⟨-, v⟩ := sh.started _ _ _ ⟨_, _, ev⟩ <;> cases v
    split_ifs at u
    exact (Option.some.inj u).symm
  simp only [bodies i mi, Option.elim] at b
  obtain ⟨a, -, b⟩ := List.mem_filterMap.1 b
  split_ifs at b with z
  swap; · cases b
  obtain ⟨-, -, _, v'', live, -, all⟩ := z
  obtain ⟨-, _, _, _, -, -, -, third⟩ := all j mj ((honest_iff sh ..).2 (good j mj).2)
  obtain rfl : v'' = v₀ := only _ third
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (some' a live)
  rw [sh.pub] at b
  exact ⟨a, p, hp, (Option.some.inj ((congrArg (Option.map _) (val a p hp)).symm.trans b)).symm⟩

/-! ## An honest party answers only requests that name it -/
/-- The party is a signer of each task that it holds. -/
structure Inside (s : State E) : Prop where
  first : ∀ r t a b c d, s.run r = .coinCommitted t a b c d → s.secrets.id ∈ t.signers
  second : ∀ r t a b c d, s.run r = .coinOpened t a b c d → s.secrets.id ∈ t.signers
  kept : ∀ rid t k, s.batch rid = some (.committed t k) → s.secrets.id ∈ t.signers
  ready : ∀ rid t a b k, s.batch rid = some (.ready t a b k) → s.secrets.id ∈ t.signers
variable {s : State E} {r : ℕ}
theorem Inside.put (h : Inside s) {u : Run E} (a : ∀ t a b c d, u = .coinCommitted t a b c d → s.secrets.id ∈ t.signers := by nofun)
    (b : ∀ t a b c d, u = .coinOpened t a b c d → s.secrets.id ∈ t.signers := by nofun) : Inside (s.put r u) := by
  refine ⟨fun r' _ _ _ _ _ e => ?_, fun r' _ _ _ _ _ e => ?_, h.kept, h.ready⟩ <;> rcases eq_or_ne r' r with rfl | z
  all_goals simp only [State.put, update_self] at e
  · exact a _ _ _ _ _ e
  · rw [update_of_ne z] at e; exact h.first _ _ _ _ _ _ e
  · exact b _ _ _ _ _ e
  · rw [update_of_ne z] at e; exact h.second _ _ _ _ _ _ e
theorem Inside.store (h : Inside s) {rid} {u : Batch E} (a : ∀ t k, u = .committed t k → s.secrets.id ∈ t.signers := by nofun)
    (b : ∀ t a b k, u = .ready t a b k → s.secrets.id ∈ t.signers := by nofun) : Inside (s.store rid u) := by
  refine ⟨h.first, h.second, fun r' _ _ e => ?_, fun r' _ _ _ _ e => ?_⟩ <;> rcases eq_or_ne r' rid with rfl | z
  exacts [a _ _ (Option.some.inj ((update_self r' _ s.batch).symm.trans e)), h.kept _ _ _ ((update_of_ne z _ s.batch).symm.trans e),
    b _ _ _ _ (Option.some.inj ((update_self r' _ s.batch).symm.trans e)),
    h.ready _ _ _ _ _ ((update_of_ne z _ s.batch).symm.trans e)]
theorem step_inside {keys} (h : Inside s) (x : Input) : Sure (answers F g keys) (step s r x) fun y => y.2.secrets = s.secrets ∧
    Inside y.2 ∧ ∀ v k k', y.1 = .openers v k k' → ∃ S rid I m, x = .sign S rid I m ∧ s.secrets.id ∈ S := by
  unfold step
  dsimp only
  split
  · split_ifs with u
    · exact sure_skip fun _ => sure_skip fun _ => sure_skip fun _ => sure_skip fun _ =>
        ⟨rfl, h.put (a := fun _ _ _ _ _ e => by cases e; exact u.1), nofun⟩
    · exact ⟨rfl, h, nofun⟩
  · next e =>
    split_ifs
    exacts [⟨rfl, h.put (b := fun _ _ _ _ _ z => by cases z; exact h.first _ _ _ _ _ _ e), nofun⟩, ⟨rfl, h.put, nofun⟩]
  · next e =>
    split_ifs
    swap; · exact ⟨rfl, h.put, nofun⟩
    refine sure_skip fun y => ?_
    cases y
    · exact ⟨rfl, h.put, nofun⟩
    refine sure_skip fun _ => sure_skip fun _ => sure_skip fun _ => sure_skip fun _ => sure_skip fun _ => ?_
    split_ifs
    · exact sure_skip fun _ => ⟨rfl, h.put.store (a := fun _ _ z => by cases z; exact h.second _ _ _ _ _ _ e), nofun⟩
    · exact ⟨rfl, h.put, nofun⟩
  · split
    · next e =>
      split_ifs
      · exact sure_skip fun _ => ⟨rfl, h.put.store (b := fun _ _ _ _ z => by cases z; exact h.kept _ _ _ e), nofun⟩
      · exact ⟨rfl, h.put.store, nofun⟩
    · exact ⟨rfl, h, nofun⟩
  · split
    · next e =>
      split_ifs with u
      swap; · exact ⟨rfl, h, nofun⟩
      exact sure_skip fun _ => sure_skip fun _ => sure_skip fun _ => ⟨rfl,
        h.put.store (b := fun _ _ _ _ z => by cases z; exact h.ready _ _ _ _ _ e),
        fun _ _ _ _ => ⟨_, _, _, _, rfl, u.1 ▸ h.ready _ _ _ _ _ e⟩⟩
    · exact ⟨rfl, h, nofun⟩
  · split_ifs
    rotate_left
    · exact ⟨rfl, h.put.store, nofun⟩
    · exact ⟨rfl, h, nofun⟩
    refine sure_skip fun _ => ?_
    split_ifs
    · exact ⟨rfl, h.put.store, nofun⟩
    · exact sure_skip fun _ => sure_skip fun _ => ⟨rfl, h.put, nofun⟩
  · split_ifs
    rotate_left
    · exact ⟨rfl, h.put.store, nofun⟩
    · exact ⟨rfl, h, nofun⟩
    exact sure_skip fun _ => sure_skip fun _ => ⟨rfl, h.put, nofun⟩
  · exact ⟨rfl, h, nofun⟩
/-- Each run starts once, and a party opens its commitments only on a request that names it. -/
structure Named (c : Conf F T N) : Prop where
  inside : ∀ i, (State.secrets (c.state i)).id = i ∧ Inside (c.state i)
  once : ∀ i run t t', c.log.Started i run t → c.log.Started i run t' → t = t'
  noted : ∀ i run y, c.log.Noted i run (.release y) → ∃ q, c.log.Started i run (.sign q) ∧ i ∈ q.signers
theorem Named.after {c : Conf F T N} (h : Named c) {i run x o n} {st : Party → State E}
    (ok : x.isLeft → ∀ t, ¬ c.log.Started i run t) (me : (st i).secrets.id = i ∧ Inside (st i)) (off : ∀ j, j ≠ i → st j = c.state j)
    (out : ∀ y, .release y ∈ n → ∃ q, x = .inl (.sign q) ∧ i ∈ q.signers) : Named ⟨c.log.add (.step i run x o n), st, ()⟩ := by
  refine ⟨fun j => ?_, fun j r t t' a b => ?_, fun j r y ⟨x', o', n', m, u⟩ => ?_⟩
  · by_cases z : j = i
    exacts [z ▸ me, (congrArg (fun s : State E => s.secrets.id = j ∧ Inside s) (off j z)).mpr (h.inside j)]
  · rcases started_add a with a | ⟨rfl, rfl, e⟩ <;> rcases started_add b with b | ⟨z, z', e'⟩
    exacts [h.once _ _ _ _ a b, (ok (e' ▸ rfl) t (z ▸ z' ▸ a)).elim, (ok (e ▸ rfl) t' b).elim, Sum.inl.inj (e.symm.trans e')]
  · rcases List.mem_cons.1 m with e | m
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Event.step.inj e
      obtain ⟨q, rfl, mem⟩ := out y u
      exact ⟨q, ⟨_, _, List.mem_cons_self⟩, mem⟩
    · obtain ⟨q, ⟨_, _, z⟩, mem⟩ := h.noted j r y ⟨_, _, _, m, u⟩
      exact ⟨q, ⟨_, _, List.mem_cons_of_mem _ z⟩, mem⟩
theorem Named.step {c : Conf F T N} (h : Named c) (i run x) : Sure g ((model F T N).answer (.step i run x) c) fun r => Named r.2 := by
  by_cases ok : ¬ c.log.Corrupt i ∧ (model F T N).allows c.log i run x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
  swap; · rw [Model.answer, if_neg ok]; exact h
  cases e : input (State.secrets (c.state i)) x with
  | some x' =>
    refine (answer_step ok e (step_inside (h.inside i).2 x')).mono ?_
    rintro ⟨y, ⟨log, st, ⟨⟩⟩⟩ ⟨o, ⟨a, b, d⟩, -, rfl, same⟩
    refine h.after ok.2.2 ⟨(congrArg _ a).trans (h.inside i).1, b⟩ same fun v m => ?_
    cases o <;> simp only [notes, List.not_mem_nil] at m
    obtain ⟨S, rid, I, msg, rfl, mem⟩ := d _ _ _ rfl
    unfold input at e
    split at e <;> try cases e
    · split_ifs at e
      cases e
      exact ⟨_, rfl, (h.inside i).1 ▸ mem⟩
    · next _ u => exact (u _ _ _ _ rfl).elim
  | none =>
    rw [Model.answer, if_pos ok]
    refine sure_skip fun _ => ?_
    simp only [scheme, e]
    exact h.after ok.2.2 ((congrArg (fun s : State E => s.secrets.id = i ∧ Inside s) (dif_pos rfl)).mpr (h.inside i))
      (fun _ z => dif_neg z) nofun
theorem plays_named (p : Player F T N α) : ∀ c : Conf F T N, Named c → Plays g p c fun r => Named r.2 := by
  induction p with
  | ret a => exact fun _ u => u
  | draw q k ih => exact fun w u b _ => ih b w u
  | ask x k ih =>
    intro w u
    cases x with
    | oracle z => exact ih _ w u
    | corrupt i => exact sure_bind.2 (sure_pure.2 (by rw [if_neg fun c => c.1]; exact ih _ w u))
    | ideal _ x => exact x.elim
    | step i run x => exact Sure.bind (u.step i run x) fun r e => ih _ _ e
theorem sure_named (A : Adversary F T N) : Sure g ((model F T N).play C A) fun r => Named r.2 :=
  sure_bind.2 (sure_map.2 (sure_deal.mono (by
    rintro _ ⟨D, rfl, -⟩
    refine plays_named _ (D.start F C) ⟨fun _ => ⟨rfl, nofun, nofun, nofun, nofun⟩, fun _ _ _ _ ⟨_, _, m⟩ => ?_, fun _ _ _ ⟨_, _, _, m, _⟩ => ?_⟩ <;>
      simp [Dealt.start] at m)))
/-- On an unsigned message, no request under the key is finished. -/
theorem unfinished {c : Conf F T N} (h : Named c) {f : Forgery types} (u : Unsigned F T N .answered c.log f) {y q}
    (a : q.share = f.origin) (b : q.msg = f.msg) (enough : (model F T N).Enough c.log f.origin (Finished F T N c.log y · q))
    (all : ∀ i ∈ q.signers, (model F T N).Honest c.log f.origin i → Finished F T N c.log y i q) : False :=
  u y _ .first ⟨q, ⟨a, b⟩, enough, all, fun _ _ _ ⟨_, _, e, run, s, n⟩ => by
    obtain ⟨_, s', m⟩ := h.noted _ _ _ n
    cases h.once _ _ _ _ s s'
    exact ⟨e ▸ m, nofun⟩⟩
theorem pr_le {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog Z V α} {k : α → Prop} {k' : α → Prog Z V Prop}
    (h : ∀ g, Sure g p fun a => k a → Sure g (k' a) id) : (Env.random ν).Pr (k <$> p) ≤ (Env.random ν).Pr (p >>= k') := by
  let q := p >>= fun a => (k a, ·) <$> k' a
  have law {γ : Type} (f : Prop × Prop → γ) : (Env.random ν).law (f <$> q) = ((Env.random ν).law q).map f := by
    rw [Env.law, Env.law, PMF.map_bind]
    exact congrArg _ (funext fun s => by rw [Lock.with_map, PMF.map_comp, PMF.map_comp]; rfl)
  have one : (Env.random ν).law (k <$> p) = (Env.random ν).law (Prod.fst <$> q) := by
    refine congrArg (PMF.bind _) (funext fun s => ?_)
    simp only [q, _root_.map_bind, Functor.map_map, Lock.with_bind, Lock.with_map, PMF.map_bind, PMF.map_comp]
    exact congrArg _ (funext fun r => (PMF.map_const ..).symm)
  have two : p >>= k' = Prod.snd <$> q := by simp only [q, _root_.map_bind, Functor.map_map, id_map']
  have sup := law_sure ν (p := q) (P := fun x => x.1 → x.2) fun g => sure_bind.2 ((h g).mono fun a u => sure_map.2 (by
    by_cases z : k a
    exacts [(u z).mono fun _ v _ => v, sure_all _ fun _ v => (z v).elim]))
  rw [Env.Pr, Env.Pr, one, two, law, law, PMF.map_apply, PMF.map_apply]
  refine ENNReal.toReal_mono (((PMF.map_apply ..).symm.trans_ne (PMF.apply_ne_top _ _))) (ENNReal.tsum_le_tsum fun x => ?_)
  by_cases m : x ∈ ((Env.random ν).law q).support
  · split_ifs with u v
    exacts [le_rfl, (v (eq_true (sup x m (of_eq_true u.symm))).symm).elim, zero_le, le_rfl]
  · simp [(PMF.apply_eq_zero_iff _ _).2 m]
theorem stronger : Stronger := fun E F T N C A => by
  let p := (model F T N).play C A >>= fun y => (·, y) <$> (scheme F T N).verify y.2.log.pub y.1.origin.key y.1.msg y.1.sig
  let k (x : Prop × Forgery types × Conf F T N) :=
    (x.1 ∧ (model F T N).Protects x.2.2.log true x.2.1.origin) ∧ Unsigned F T N .answered x.2.2.log x.2.1
  have e : (model F T N).game C (goal F T N .answered) A = k <$> p := by
    simp only [p, k, Model.game, goal, Model.forged, Model.valid, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    rfl
  have play {γ : Type} (f : Forgery types → γ) : (model F T N).play C (fun y => f <$> A y) =
      (fun r => (f r.1, r.2)) <$> (model F T N).play C A := by
    have map (p : Player F T N (Forgery types)) (w) : (f <$> p).serve (model F T N).answer w =
        (fun r => (f r.1, r.2)) <$> p.serve (model F T N).answer w := by
      induction p generalizing w with
      | ret a => rfl
      | draw q k ih => exact congrArg _ (funext fun b => ih b w)
      | ask x k ih =>
        exact (congrArg ((model F T N).answer x w >>= ·) (funext fun r => ih r.1 r.2)).trans (_root_.map_bind _ _ _).symm
    simp only [Model.play, _root_.map_bind, map]
  have named (g) : Sure g p fun x => Named x.2.2 := sure_bind.2 ((sure_named A).mono fun _ u => sure_map.2 (sure_all _ fun _ => u))
  unfold forge forgeMore forgeStrong Model.adv
  rw [e]
  refine ⟨(pr_le _ (k' := fun x => pure ((∀ v ∈ [x.1], v) ∧ [x.2.1.sig].Nodup ∧ (model F T N).Protects x.2.2.log true x.2.1.origin ∧
      answered F T N x.2.2.log x.2.1.origin x.2.1.msg < 1)) fun g => (named g).mono fun x u v => ?_).trans_eq (congrArg _ ?_),
    (pr_le _ (k' := fun x => do
      let m ← (marks F T N x.2.2.log x.2.1.origin x.2.1.msg).via (primitives F fun _ => 0)
      pure (((x.1 ∧ (model F T N).Protects x.2.2.log true x.2.1.origin) ∧ x.2.1.sig.ct ∉ m) ∨
        (← twice F T N (x.2.1, x.2.1.sig) x.2.2))) fun g => (named g).mono fun x u v => ?_).trans_eq (congrArg _ ?_)⟩
  · refine ⟨fun _ m => List.mem_singleton.1 m ▸ v.1.1, List.nodup_singleton _, v.1.2, (congrArg Set.ncard (Set.eq_empty_of_forall_notMem ?_)).trans_lt (by simp)⟩
    rintro _ ⟨y, q, _, a, b, -, -, enough, all⟩
    exact unfinished u v.2 a b enough all
  · rw [Model.game, play]
    simp only [p, Model.oneMore, List.mapM_cons, List.mapM_nil, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    rfl
  · refine (sure_marks ..).next (sure_skip fun _ => .inl ⟨v.1, fun z => ?_⟩)
    obtain ⟨q, o, a, b, b', view, v', -, enough, all⟩ := mem_marks z
    exact unfinished u v.2 (y := (view, o, v')) b b' (b ▸ enough) (b ▸ all)
  · rw [Model.game, play]
    simp only [p, unmarked, Model.valid, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    rfl
end Graupel.Control
