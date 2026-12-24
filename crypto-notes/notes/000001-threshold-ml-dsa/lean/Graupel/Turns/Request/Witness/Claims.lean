import Graupel.Turns.Request.Witness.Spec
import Graupel.Turns.Request.Proof.Transfer
import Graupel.Filter.Main
import Graupel.Witness.Delivery.Claims
import Graupel.Witness.Strong.Claims
/-! # Graupel on request: the game is won, an honest run signs, and the counts decide -/
noncomputable section
namespace Graupel.OnRequest
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {α : Type}

/-! ## By asking at once -/
theorem calls_none {p : Prog (Move (scheme F T N)) Move.Reply α} (h : Law.Calls (!Move.isOracle ·) p 0) :
    Law.Calls (rule F T N).isMessage p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih =>
    cases x
    case oracle => exact ⟨le_rfl, fun r => ih r (h.2 r)⟩
    all_goals exact absurd h.1 (by simp [Move.isOracle])
theorem won : Won := fun E F T N C msg few => by
  have c := converse_holds E F T N C
  have w := Control.won E F T N C msg few
  have short {α : Type} {A : Threshold.Adversary (Graupel.scheme F T N) α}
      (h : ∀ y, Law.Calls Move.isOracle (A y) 4 ∧ Law.Calls (!Move.isOracle ·) (A y) 0) : Bounded F T N (atOnce F T N A) 4 0 :=
    fun x => ⟨((c.2.2.2 _).1 _ 4 fun _ => True).1 (fun y => (h y).1) x,
      calls_none (((c.2.2.2 _).1 _ 0 fun _ => True).2.1 (fun y => (h y).2) x)⟩
  refine ⟨⟨short w.1, fun m => (c.1 m _).trans ?_⟩,
    ⟨short fun y => ⟨Law.calls_map.2 (w.1 y).1, Law.calls_map.2 (w.1 y).2⟩, (c.2.1 _).trans (wonMore E F T N C msg few).1⟩,
    short fun y => ⟨Law.calls_map.2 (w.1 y).1, Law.calls_map.2 (w.1 y).2⟩, (c.2.2.1 _).trans (wonStrong E F T N C msg few)⟩
  cases m
  · exact w.2
  · exact le_antisymm (Env.pr_le_one ..) (w.2.symm.trans_le (later ..))
theorem delivery_eq (C t I msg) : delivery F T N C t I msg = Live.delivery F T N C t I msg :=
  success_atOnce (blind fun _ _ => rfl) C _
theorem delivers : Delivers := by
  obtain ⟨E, right, -, -, -, -, h⟩ := Luck.reached Filter.rate
  exact ⟨fun _ _ _ _ => delivery_eq, E, right, fun hash T N C t I msg a b c d e f =>
    (h hash T N C t I msg a b c d e f).imp fun _ u => u.trans_eq (delivery_eq ..).symm⟩

/-! ## With no request -/
/-- A message of Graupel with 0 in place of the shares of z. -/
abbrev blank (y : Output) : Output := read (sent y)
variable (F T N) in
abbrev blanking := Rule.through (S := Graupel.scheme F T N) blank
theorem relay_silent (win : Goal (Graupel.scheme F T N) α) (C A) :
    (Graupel.model F T N).adv (.random Oracle.dist) C win (relay F T N (silent F T N A)) =
      (Graupel.model F T N).adv (.random Oracle.dist) C win fun y => (A y).via (blanking F T N) :=
  Rule.Recall.recalled (W := rule F T N) _ (J := fun _ _ => True) trivial (fun _ _ _ _ _ _ => ⟨rfl, trivial⟩) ..
theorem asks_blank (p : Prog Oracle Oracle.Ans α) : (asks F T N p).via (blanking F T N) = asks F T N p :=
  (via_via ..).trans (congrArg (p.via ·) (funext fun _ => via_call ..))
theorem round_blank (n x l) : (Control.round F T N n x l).via (blanking F T N) =
    (fun r j => (r j).map blank) <$> Control.round F T N n x l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have e : blanking F T N (.step j n x) = Option.map (Prod.map blank id) <$> call (Move.step (S := Graupel.scheme F T N) j n x) := rfl
    simp only [Control.round, via_bind, via_call, ih, via_pure, e, bind_map_left, _root_.map_bind, map_pure]
    refine (Law.map_bind ..).trans (congrArg (Prog.ask _) (funext fun y => congrArg (Control.round F T N n x l >>= ·)
      (funext fun r => ?_)))
    congr 1
    funext i
    by_cases e : i = j
    · subst e; simp only [update_self]; cases y <;> rfl
    · simp [update_of_ne e]
theorem blank_in (o : Option Output) : commitmentIn (o.map blank) = commitmentIn o ∧ openerIn (o.map blank) = openerIn o ∧
    batchIn (o.map blank) = batchIn o ∧ openersIn (o.map blank) = openersIn o ∧ sharesIn (o.map blank) = sharesIn o := by
  rcases o with _ | o
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases o <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem blank_commitment (o) : commitmentIn (Option.map blank o) = commitmentIn o := (blank_in o).1
theorem blank_opener (o) : openerIn (Option.map blank o) = openerIn o := (blank_in o).2.1
theorem blank_batch (o) : batchIn (Option.map blank o) = batchIn o := (blank_in o).2.2.1
theorem blank_openers (o) : openersIn (Option.map blank o) = openersIn o := (blank_in o).2.2.2.1
theorem blank_shares (o) : sharesIn (Option.map blank o) = sharesIn o := (blank_in o).2.2.2.2
theorem prepare_blank (t) : (prepare F T N t).via (blanking F T N) = prepare F T N t := by
  have head (l : List Party) (r : ByParty Output) : batchIn (l.head?.bind fun j => (r j).map blank) = batchIn (l.head?.bind r) := by
    cases l
    exacts [rfl, blank_batch _]
  simp only [prepare, via_bind, via_pure, round_blank, bind_map_left, blank_commitment, blank_opener, blank_batch, head]
theorem requested_blank (pk t I msg l) : (requested F T N pk t I msg l).via (blanking F T N) =
    (fun y => (y.1, fun j => (y.2 j).map blank)) <$> requested F T N pk t I msg l := by
  simp only [requested, via_bind, via_map, prepare_blank, round_blank, _root_.map_bind, Functor.map_map]
theorem stopped_blank (lie pk t I msg l) :
    (stopped F T N lie pk t I msg l).via (blanking F T N) = stopped F T N lie pk t I msg l := by
  have un (r : ByParty Output) (j a) : unmask (E := E) (fun j => (r j).map blank) j a = unmask r j a :=
    congrArg (fun o : Party → Digest × ByAttempt Opener × ByParty Key => (((o j).2.1 a).elim (pure none) fun m =>
      (fun mask => some (xor m mask)) <$> oracle (.gate (o j).1 j (((List.finRange 128).filterMap fun k => (o k).2.2 j).foldl xor 0) a) :
        Code E (Option Opener))) (funext fun k => blank_openers (r k))
  unfold stopped
  rw [via_bind, requested_blank, bind_map_left]
  refine congrArg _ (funext fun ⟨⟨rid, x⟩, r⟩ => ?_)
  simp only [via_bind, via_map, asks_blank, round_blank, bind_map_left, Functor.map_map, un, blank_shares]
theorem breaker_blank (pk msg) : (breaker F T N pk msg).via (blanking F T N) = breaker F T N pk msg := asks_blank _
theorem countsOpened : CountsOpened := fun E F T N C t I msg few many good any has passes => by
  have e (l : Finset Party) : forge F T N .opened C (silent F T N fun y =>
      requested F T N y.1.pk t I msg l.toList >>= fun _ => breaker F T N y.1.pk msg) = Graupel.forge F T N .opened C fun y =>
        requested F T N y.1.pk t I msg l.toList >>= fun _ => breaker F T N y.1.pk msg := by
    refine (success_relay (blind_goal _) ..).trans ((relay_silent ..).trans ?_)
    simp only [via_bind, requested_blank, bind_map_left, breaker_blank]; rfl
  have c := Control.counts E F T N C t I msg few many good any has passes
  exact ⟨(e _).trans c.1, fun j m => (e _).trans (c.2 j m)⟩
theorem countsLocks : CountsLocks := fun E F T N C t I msg few many good any has passes lie => by
  have c := countsLate E F T N C t I msg few many good any has passes lie
  refine ⟨fun j m => (success_relay (blind_goal _) ..).trans ((relay_silent ..).trans (.trans ?_ (c.1 j m))),
    (success_relay (blind fun r g => ?_) ..).trans ((relay_silent ..).trans (.trans ?_ c.2))⟩
  · simp only [via_bind, stopped_blank, breaker_blank]; rfl
  · rw [(blind_goal .answered).goal]
  · simp only [via_bind, via_map, stopped_blank, breaker_blank]

/-! ## The control on a count at the request -/
/-- The log holds no request and no order. -/
def Unasked (w : Log (scheme F T N)) : Prop := ∀ i run a o n, .step i run (.inr (.inr a)) o n ∉ w.events
theorem unasked_play (C) (A : Threshold.Adversary (Graupel.scheme F T N) α) :
    Leaves (fun r => Unasked r.2.log) ((model F T N).play C (silent F T N A)) := by
  let V : (rule F T N).Recall := ⟨fun _ _ _ => [], fun y _ => read y⟩
  have one (x e) (g : Config (scheme F T N)) (h : Unasked g.log) :
      Leaves (fun r => Unasked r.2.log) ((V.host x e).serve (model F T N).answer g) := by
    rcases x with z | ⟨i, run, x⟩ | i | ⟨_, x⟩
    · exact fun _ => h
    · rw [V.host_step, serve_seq, serve_call]
      refine Hop.leaves_bind (P := fun r => Unasked r.2.log) ?_ fun ⟨y, _⟩ u => by cases y <;> exact u
      rw [model, Rule.answer_whole]
      split_ifs
      · refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ i' run' a o n m => ?_
        rcases List.mem_cons.1 m with e | m
        · rcases x with _ | _ <;> cases e
        · exact h _ _ _ _ _ m
      · exact h
    · rw [V.host_corrupt, serve_map, serve_call, Model.answer, if_neg fun c => c.1]
      exact h
    · exact x.elim
  have all (p : Prog (Move (Graupel.scheme F T N)) Move.Reply α) (e) (g : Config (scheme F T N)) (h : Unasked g.log) :
      Leaves (fun r => Unasked r.2.log) ((p.serve V.host e).serve (model F T N).answer g) := by
    induction p generalizing e g with
    | ret a => exact h
    | draw q k ih => exact fun b => ih b e g h
    | ask x k ih =>
      rw [Prog.ask_eq, serve_seq, serve_call, serve_seq]
      exact Hop.leaves_bind (one x e g h) fun r u => ih _ _ _ u
  refine Hop.leaves_bind (Hop.leaves_true _) fun d _ => ?_
  show Leaves _ ((Prod.fst <$> (A _).serve V.host _).serve _ _)
  rw [serve_map]
  exact Hop.leaves_bind (all _ _ _ (by simp [Unasked])) fun _ u => u
theorem bind_leaves {Q β : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} {f f' : α → Prog Q R β} (h : Leaves P p)
    (e : ∀ a, P a → f a = f' a) : p >>= f = p >>= f' := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (h r))
/-- With no answered request, each valid signature counts at the request. -/
theorem unasked_new {w : Log (scheme F T N)} (h : Unasked w) {f : Forgery types}
    (p : (model F T N).Protects w (strictAt 4) f.origin) (y) : (model F T N).New w (Responded F T N w y) true 4 f := by
  rintro k l ⟨r, -, enough, -⟩
  have reach : (model F T N).Reach w (strictAt 4) f.origin k := by
    clear enough
    induction l with
    | first => exact .first
    | next _ a _ _ ih => exact ih.next a
  refine ((p.2 k reach).trans_le (enough.trans (card_le_card fun c m => ?_))).false
  exact mem_filter.2 ((mem_filter.1 m).imp_right fun u => u.resolve_left fun ⟨_, _, _, _, _, _, _, _, e⟩ => h _ _ _ _ _ e)
variable {C : Finset Party} {t : Task} {I : Finset Attempt} {msg : Bytes} {lie : Fin P4 → Fin P4} {g : (z : Oracle) → z.Ans}
/-- If each value of the hash gives a good challenge, each attempt of the request has one. -/
theorem plays_picks (D : Dealt) (passes : ∀ id, E.passes (E.eval D.table (g (.streams id)))) (few : #C < T) (many : T ≤ #t.signers)
    (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
    (lucky : ∀ x, GoodChallenge (sampleInBall (g (.H x)))) (l) :
    Plays g (stopped F T N lie D.table.pk t I msg l) (D.start F C) fun r => ∀ a ∈ I, (r.1 a).isSome := by
  unfold stopped
  refine (plays_requested D passes few many good any has).bind ?_
  rintro ⟨⟨⟨rid, x⟩, r⟩, w⟩ ⟨sh, no, view, h⟩
  choose! k h using h
  dsimp only at sh no h ⊢
  refine (plays_asks (sure_code (sure_each_eq fun a => sure_each_eq fun j => sure_unmask D no h j a)) w).bind ?_
  rintro ⟨o, _⟩ ⟨eo, rfl⟩
  have ho a j (m : j ∈ t.signers) : o a j = (k j a).map (·.opener) := (congrFun₂ eo a j).trans (if_pos m)
  have fit a (u : a ∈ I) j (m : j ∈ t.signers) : (x a).2 j = some (g (.wCommit rid a j ((o a j).getD 0))).1 := by
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (((h j m).has a).2 u)
    rw [ho a j m, e]; exact (h j m).fit a v e
  clear eo
  refine (plays_asks (sure_code (sure_digest ..)) _).bind ?_
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  refine (plays_asks (sure_code (sure_each_eq (v := fun a => if a ∈ I then
    chosen g D.table.pk.A (digestOf g D.table.pk msg) t.signers rid x o a else none) fun a => ?_)) _).bind ?_
  · split_ifs with u
    · with_reducible refine Sure.next (sure_openAll (fun _ _ => sure_oracle _) (fit a u)) ?_
      delta chosen
      dsimp only
      with_reducible exact sure_pick ..
    · rfl
  rintro ⟨c, w⟩ ⟨ec, rfl⟩
  dsimp only at ec ⊢
  refine Plays.bind (sure_all _ fun _ => trivial) fun _ _ => Plays.map (sure_all _ fun _ a u => ?_)
  simp only [ec, if_pos u, chosen, Control.pickOf, firstGood, Option.isSome_map, List.find?_isSome]
  exact ⟨0, List.mem_finRange _, decide_eq_true (lucky _)⟩
/-- After a full round the forger loses in Graupel's game with positive chance. -/
theorem stopped_loses : Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) → ∀ lie,
    Graupel.forge F T N .answered C (fun y => stopped F T N lie y.1.pk t I msg t.signers >>= fun _ =>
      breaker F T N y.1.pk msg) < 1 := fun E F T N C t I msg few many good any has passes lie => by
  have run (g D) := plays_stopped (g := g) (msg := msg) (lie := lie) (F := F) (C := C) D (fun _ => passes ..) few many good any has
    t.signers (Subset.refl _)
  obtain ⟨o, lucky⟩ : ∃ o : Out, GoodChallenge (sampleInBall o) := by
    by_contra none
    have := Filter.rate
    rw [Filter.Rate, Filter.filterRate, Graupel.chance, Set.eq_empty_of_forall_notMem
      (s := {x | GoodChallenge (sampleInBall x)}) fun o m => none ⟨o, m⟩] at this
    norm_num at this
  obtain ⟨g, lucky⟩ : ∃ g : (z : Oracle) → z.Ans, ∀ x, GoodChallenge (sampleInBall (g (.H x))) :=
    ⟨fun z => match z with | .H _ => o | z => z.dist.support_nonempty.some, fun _ => by with_reducible exact lucky⟩
  have lose {p : Prog Oracle Oracle.Ans Prop} (h : Sure g p Not) : (Env.random Oracle.dist).Pr p < 1 := by
    have := chance_pos _ (law_full g) (Sure.may (p := Not <$> p) (sure_map.2 h))
    rwa [Env.pr_not, sub_pos] at this
  refine lose ?_
  refine sure_game fun D _ _ => Plays.bind (((run g D).and (plays_within (within_stopped D.table.pk t.signers) _ fun e m => ?_)).and
    (plays_picks D (fun _ => passes ..) few many good any has lucky _)) ?_
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; trivial
  rintro ⟨c, w⟩ ⟨⟨⟨rid, view, o, v', sh, picks, h⟩, placed⟩, some⟩
  refine Sure.mono (plays_breaker _) ?_
  rintro _ ⟨e, e'⟩
  rw [e, e']
  refine sure_map.2 (sure_all _ fun _ u => ?_)
  obtain ⟨a, m⟩ := any
  have did (i) (n : i ∈ t.signers) : Finished F T N w.log (view, o, v') i (request T N D.table.pk t rid I msg) := by
    obtain ⟨⟨_, rfl, run, ⟨_, _, s⟩, noted⟩, ⟨z, second⟩, z', third⟩ := h i n
    obtain rfl : run = 1 := placed _ s
    exact ⟨⟨a, picks a (some a m)⟩, 1, z, z', ⟨_, _, s⟩, noted, second, third⟩
  refine u.2 (view, o, v') _ .first ⟨request T N D.table.pk t rid I msg, ⟨rfl, rfl⟩,
    many.trans (card_le_card fun i n => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (good i n).1⟩, .inl (did i n)⟩),
    fun i n _ => did i n, fun _ c _ ⟨_, i, e, _, s, _⟩ => ⟨?_, nofun⟩⟩
  rcases sh.started _ _ _ s with ⟨-, u⟩ | ⟨m, -⟩
  · cases u
  · exact e ▸ m
theorem notAtRequest : NotAtRequest := fun E F T N C t I msg few many good any has passes lie => by
  have blanked (win : Goal (Graupel.scheme F T N) (Forgery types)) : (Graupel.model F T N).adv (.random Oracle.dist) C win
      (relay F T N (silent F T N fun y => stopped F T N lie y.1.pk t I msg t.signers >>= fun _ => breaker F T N y.1.pk msg)) =
      (Graupel.model F T N).adv (.random Oracle.dist) C win fun y =>
        stopped F T N lie y.1.pk t I msg t.signers >>= fun _ => breaker F T N y.1.pk msg :=
    (relay_silent ..).trans (by simp only [via_bind, stopped_blank, breaker_blank])
  have run (g D) := plays_stopped (g := g) (msg := msg) (lie := lie) (F := F) (C := C) D (fun _ => passes ..) few many good any has
    t.signers (Subset.refl _)
  constructor
  · refine Eq.trans (b := (model F T N).adv (.random Oracle.dist) C (fun f g => (model F T N).valid g.log 4 f) _)
      (congrArg (Env.random Oracle.dist).Pr (bind_leaves (unasked_play C _) fun r u => ?_)) ?_
    · simp only [Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
      exact congrArg _ (funext fun v => congrArg Prog.ret (propext (and_iff_left_of_imp fun p => unasked_new u p.2)))
    refine (adv_relay (win := fun f g => (Graupel.model F T N).valid g.log 4 f) (fun f _ _ _ h => valid_eq h 4 f) ..).trans
      ((blanked _).trans (chance_one _ fun g => sure_game fun D _ opens => Plays.bind (run g D) ?_))
    rintro ⟨c, w⟩ ⟨rid, -, -, -, sh, -⟩
    refine Sure.mono (plays_breaker _) ?_
    rintro _ ⟨e, e'⟩
    rw [e, e']
    have no : ∀ i r k new aux, ¬ Asked T N D.table.pk t rid I msg t.signers i r (.reshare k new aux) := by
      rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u
    refine sure_map.2 ((forged_accepted opens).mono fun _ v => ⟨v, .inl (sh.pub ▸ rfl), fun k l => ?_⟩)
    rw [reach_eq sh few no l]
    exact (card_le_card fun c m => not_not.1 ((honest_iff sh ..).not.1 (mem_filter.1 m).2)).trans_lt few
  · exact (blanked _).trans_lt (stopped_loses E F T N C t I msg few many good any has passes lie)
end Graupel.OnRequest
