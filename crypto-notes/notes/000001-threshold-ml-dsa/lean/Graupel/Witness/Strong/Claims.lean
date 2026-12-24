import Graupel.Witness.OneMore.Claims
import Graupel.Witness.Strong.Log
import Graupel.Witness.Strong.Spec
/-! # Graupel: the marks decide in both directions -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Mirror (marksVal eventVal pickVal openVal yields_marks requestOf_eq)
variable {E : Evaluator} {F : Primitives E} {T N n : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {pk : PK} {msg : Bytes}
  {pub : Table} {cmd : Party → ℕ → Command types → Prop}
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood

/-! ## The marks of a log -/
theorem sure_marks (w : Log (scheme F T N)) (h m) :
    Sure g ((marks F T N w h m).via (primitives F fun _ => 0)) (· = marksVal F T N g w h m) := by
  refine sure_code ?_
  have := yields_marks F T N w h m (ev := fun p : Code E (List Bytes) => Sure (answers F g fun _ => 0) p (· = marksVal F T N g w h m))
    (ora := g) (fun _ _ => rfl) pure
  exact sure_bind.1 (this.mpr rfl)
theorem mem_marks {w : Log (scheme F T N)} {h m ct} (u : ct ∈ marksVal F T N g w h m) :
    ∃ r o a, r.share = h ∧ r.msg = m ∧ AnsweredOn F T N w r o a := by
  obtain ⟨l, a, b⟩ := List.mem_flatten.1 u
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 a
  unfold eventVal at b
  split at b
  swap; · cases b
  next c run o _ _ =>
  cases q : requestOf F T N w c run <;> rw [q] at b
  · cases b
  next y =>
  obtain ⟨r, rid⟩ := y
  cases q : bodiesOf F T N w c rid <;> simp only [q, Option.elim] at b
  · cases b
  obtain ⟨a, -, b⟩ := List.mem_filterMap.1 b
  split_ifs at b with v
  exacts [⟨r, o, a, v⟩, nomatch b]
theorem protects {w : Conf F T N} (h : Shape pub C n cmd w.log) (few : #C < T) (no : ∀ i r k new aux, ¬ cmd i r (.reshare k new aux)) :
    (model F T N).Protects w.log true ⟨pub.pk, committee T N⟩ := ⟨.inl (h.pub ▸ rfl), fun k l => by
  rw [reach_eq h few no l]
  exact (card_le_card fun c m => not_not.1 ((honest_iff h ..).not.1 (mem_filter.1 m).2)).trans_lt few⟩
/-- One signature wins if no attempt on the message is answered. -/
theorem alone_wins {w : Conf F T N} (h : Shape pub C n cmd w.log) (few : #C < T) (opens : ∃ s, Opens pub.pk s)
    (no : ∀ i r k new aux, ¬ cmd i r (.reshare k new aux))
    (left : ∀ y r, (∃ i run, w.log.Started i run (.sign r)) → ∃ j ∈ r.signers, j ∉ C ∧ ¬ Finished F T N w.log y j r) :
    Sure g (unmarked F T N (forged T N g pub.pk msg) w) id := by
  refine sure_bind.2 (sure_map.2 ((forged_accepted opens).mono fun _ v => (sure_marks ..).next
    ⟨⟨v, protects h few no⟩, fun u => ?_⟩))
  obtain ⟨r, o, a, e, -, view, v', -, enough, all⟩ := mem_marks u
  by_cases some : ∃ i run, w.log.Started i run (.sign r)
  · obtain ⟨j, m, good, miss⟩ := left (view, o, v') r some
    exact miss (all j m ((honest_iff h ..).2 good))
  · rw [e] at enough
    refine (few.trans_le (enough.trans (card_le_card fun c m => ?_))).false
    rcases (mem_filter.1 m).2 with ⟨-, run, _, _, s, -⟩ | bad
    exacts [(some ⟨c, run, s⟩).elim, not_not.1 ((honest_iff h ..).not.1 bad)]
theorem plays_doubled (w : Conf F T N) : Plays g (doubled F T N pk msg) w fun y =>
    y.1 = (forged T N g pk msg, (forged T N g pk msg).sig) ∧ y.2 = w :=
  Plays.map (Sure.mono (plays_breaker w) (by rintro _ ⟨e, e'⟩; exact ⟨by rw [e], e'⟩))
theorem wonStrong : WonStrong := fun _ F T N C msg few =>
  chance_one _ fun _ => sure_game fun D _ opens => Sure.mono (plays_doubled _) (by
    rintro _ ⟨e, e'⟩
    rw [e, e']
    exact sure_bind.2 ((alone_wins (shape_start D) few opens (fun _ _ _ _ _ => id) fun _ _ ⟨_, _, s⟩ =>
      ((shape_start D).started _ _ _ s).elim).mono fun _ u => sure_skip fun _ => .inl u))
theorem notTwice : NotTwice := fun _ _ _ _ _ _ => chance_zero _ fun _ => sure_game fun _ _ _ =>
  Plays.map (sure_all _ fun _ => sure_skip fun _ => sure_skip fun _ u => u.2.2.2 rfl)

/-! ## A whole signing run -/
theorem picked {A μ S rid} {x : Bodies} {o : Attempt → ByParty Opener} {a p}
    (fit : ∀ j ∈ S, (x a).2 j = some (g (.wCommit rid a j ((o a j).getD 0))).1) (u : chosen g A μ S rid x o a = some p) :
    (pickVal g A μ S rid x o a).join = some p := by
  have e : openVal S (fun j o => g (.wCommit rid a j o)) (x a).2 (o a) =
      some (streamsOf S (fun j o => g (.wCommit rid a j o)) (o a)) := by
    unfold openVal
    rw [if_pos fun j m => by simp [m, fit j m]]
    exact congrArg some (funext fun j => by by_cases m : j ∈ S <;> simp [streamsOf, m])
  rw [pickVal, e]; exact u
variable (F T N C g) in
/-- What the log holds after all signers answered the last round on the batch rid. -/
def Ran (D : Dealt) (t : Task) (I : Finset Attempt) (msg : Bytes) (rid view : Digest) (x : Bodies) (o : Attempt → ByParty Opener)
    (v' : ByAttempt (Fin P4)) (r : ByAttempt Pick × Conf F T N) : Prop :=
  Shape D.table C 1024 (Asked T N D.table.pk t rid I msg t.signers) r.2.log ∧ (∀ a, (r.1 a).isSome → (v' a).isSome) ∧
  (∀ a p, r.1 a = some p → (pickVal g D.table.pk.A (digestOf g D.table.pk msg) t.signers rid x o a).join = some p) ∧
  ∀ j ∈ t.signers, r.2.log.Released view j (request T N D.table.pk t rid I msg) ∧
    (∃ z, Event.step (S := scheme F T N) j 1 (.inr (Input.openers o)) (Output.valueShares z) [] ∈ r.2.log.events) ∧
    ∃ z, Event.step (S := scheme F T N) j 1 (.inr (Input.values v')) (Output.responseShares z) [] ∈ r.2.log.events
variable {t : Task} {I : Finset Attempt} {lie : Fin P4 → Fin P4} (D : Dealt) (passes : ∀ id, E.passes (E.eval D.table (g (.streams id))))
  (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
include passes few many good any has in
theorem plays_whole : Plays g (stopped F T N lie D.table.pk t I msg t.signers) (D.start F C) fun r => ∃ rid view x o v',
    Ran F T N C g D t I msg rid view x o v' r ∧ ∀ j ∈ t.signers, bodiesOf F T N r.2.log j rid = some x := by
  have bad j m := (good j m).2
  unfold stopped
  refine Plays.bind ((plays_requested D passes few many good any has).and (plays_filed _ _ (filed_start D))) ?_
  rintro ⟨⟨⟨rid, x⟩, r⟩, w⟩ ⟨⟨sh, no, view, h⟩, filed, -⟩
  choose! k h using h
  dsimp only at sh no h filed ⊢
  refine Sure.mono (Sure.and (P := fun r => ∃ o, ∃ v' : ByAttempt (Fin P4), Ran F T N C g D t I msg rid view x o v' r) ?_
    (plays_filed _ w filed)) fun r ⟨⟨o, v', u⟩, _, keep⟩ =>
      ⟨rid, view, x, o, v', u, fun j m => keep _ _ _ (filed.opened _ _ _ _ _ _ _ _ (h j m).run)⟩
  refine (plays_asks (sure_code (sure_each_eq fun a => sure_each_eq fun j => sure_unmask D no h j a)) w).bind ?_
  rintro ⟨o, _⟩ ⟨eo, rfl⟩
  have ho a j (m : j ∈ t.signers) : o a j = (k j a).map (·.opener) := (congrFun₂ eo a j).trans (if_pos m)
  have ho' a j (m : j ∉ t.signers) : o a j = none := (congrFun₂ eo a j).trans (if_neg m)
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
  refine (round_message sh (by omega) bad fun j m => ⟨_, rfl, (step_opened (h j m).run (h j m).alive (fun a => ⟨fun i => ?_,
    fun v e => ?_⟩) fun a u => fit a (((h j m).has a).1 u)).and (opened_out (h j m).run)⟩).bind ?_
  · by_cases n : i ∈ t.signers
    · simp [ho a i n, (h i n).has, (h j m).has, n]
    · simp [ho' a i n, n]
  · rw [(h j m).secrets]; exact (ho a j m).trans (by rw [e]; rfl)
  rintro ⟨r', w'⟩ ⟨sh', yes, -, grows⟩
  have told j (m : j ∈ t.signers) : ∃ view' live, (w'.state j).run 1 = .told t rid view' live ∧ State.Alive (w'.state j) rid ∧
      (∀ a, (live a).isSome ↔ (c a).isSome) ∧
      ∃ z, Event.step (S := scheme F T N) j 1 (.inr (Input.openers o)) (Output.valueShares z) [] ∈ w'.log.events := by
    obtain ⟨_, -, ⟨⟨view', live, e, u⟩, out⟩, ev⟩ := yes j m
    dsimp only at e
    obtain ⟨z, rfl⟩ := out.resolve_right fun q => q t rid view' live (by dsimp only; rw [e]; rfl)
    refine ⟨view', live, by rw [e]; rfl, by rw [e]; exact (h j m).alive, fun a => ?_, z, ev⟩
    rw [u a, (h j m).has, (h j m).secrets, ec]
    by_cases n : a ∈ I <;> simp [n, Dealt.state, Table.pk]
  choose! view' live run alive hl second using told
  refine Plays.map (Sure.mono (round_message sh' (by omega) bad fun j m => ⟨_, rfl,
    step_told (run j m) (alive j m) fun a => by simp [hl j m]⟩) ?_)
  rintro ⟨r'', v⟩ ⟨sh'', yes, -, grows'⟩
  refine ⟨o, fun a => (c a).map fun _ =>
      lie (Fin.ofNat P4 ((ZMod.val (∑ j, (sharesIn (r' j) a).getD 0) + 2 ^ 7) / 2 ^ 8)),
    sh'', fun a u => by simpa using u, fun a p u => ?_, fun j m => ⟨?_, (second j m).imp fun _ u => grows' u, ?_⟩⟩
  · rw [ec] at u
    dsimp only at u
    split_ifs at u with n
    exact picked (fit a n) u
  swap
  · obtain ⟨_, -, ⟨y, rfl, -⟩, ev⟩ := yes j m
    exact ⟨y, ev⟩
  · obtain ⟨i, e, n, ⟨_, _, s⟩, _, _, _, u, u'⟩ := (h j m).released
    exact ⟨i, sh''.pub.trans sh.pub.symm ▸ e, n, ⟨_, _, grows' (grows s)⟩, _, _, _, grows' (grows u), u'⟩

theorem plays_twins (w : Conf F T N) (opens : ∃ s, Opens pk s) : Plays g (twins F T N pk msg) w fun y => ∃ s s',
    (y.1 = (⟨⟨pk, committee T N⟩, msg, s⟩, s') ∧ y.2 = w) ∧ Sure g (accepts (fun x => call (Oracle.H x)) 55 pk msg s) id ∧
      Sure g (accepts (fun x => call (Oracle.H x)) 55 pk msg s') id ∧ s'.ct = s.ct ∧ s' ≠ s := by
  have k := epsilon_spec (kernel pk.A)
  refine Plays.map (Sure.mono (plays_breaker w) ?_)
  rintro _ ⟨e, e'⟩
  exact ⟨_, _, ⟨by rw [e]; rfl, e'⟩, moved_accepted opens (k.2 0).1 (k.2 0).2, moved_accepted opens (k.2 1).1 (k.2 1).2, rfl,
    fun e => by simpa using k.1 (add_left_cancel (congrArg (·.z) e))⟩
theorem marksDecide : MarksDecide := fun E F T N C t I msg few many good any has passes lie => by
  have start (D : Dealt) (l) : ∀ e ∈ (D.start F C : Conf F T N).log.events, Placed l e := fun e m => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; trivial
  have no {pk rid} : ∀ i r k new aux, ¬ Asked T N pk t rid I msg t.signers i r (.reshare k new aux) := by
    rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u
  refine ⟨fun j m => chance_one _ fun g => sure_game fun D _ opens => Plays.bind ((plays_stopped (g := g) (msg := msg) (lie := lie) D
      (fun _ => passes ..) few many good any has _ (erase_subset ..)).and (plays_within (within_stopped D.table.pk _) _ (start D _))) ?_,
    chance_one _ fun g => sure_game fun D _ opens => Plays.bind (plays_stopped (g := g) (msg := msg) (lie := lie) D
      (fun _ => passes ..) few many good any has _ (Subset.refl _)) ?_,
    fun B => chance_zero _ fun g => sure_game fun D _ _ => Plays.bind ((plays_whole (g := g) (msg := msg) (lie := lie) D
      (fun _ => passes ..) few many good any has).and (plays_within (within_stopped D.table.pk _) _ (start D _))) ?_⟩
  · rintro ⟨c, w⟩ ⟨⟨rid, -, -, -, sh, -⟩, placed⟩
    refine Sure.mono (plays_doubled _) ?_
    rintro _ ⟨e, e'⟩
    rw [e, e']
    refine sure_bind.2 ((alone_wins sh few opens no ?_).mono fun _ u => sure_skip fun _ => .inl u)
    rintro y r ⟨i, run, s⟩
    obtain ⟨-, u⟩ | ⟨-, u⟩ := sh.started _ _ _ s <;> cases u
    exact ⟨j, m, (good j m).2, fun ⟨_, _, _, _, _, _, _, ev⟩ => notMem_erase j _ (placed _ ev)⟩
  · rintro ⟨c, w⟩ ⟨rid, -, -, -, sh, -⟩
    refine Sure.mono (plays_twins _ opens) ?_
    rintro _ ⟨s, s', ⟨e, e'⟩, a, b, ct, ne⟩
    rw [e, e']
    exact sure_skip fun _ => sure_bind.2 (sure_bind.2 (sure_map.2 (a.mono fun _ v => sure_bind.2 (b.mono fun _ v' =>
      .inr ⟨⟨v, protects sh few no⟩, v', ct, ne⟩))))
  · rintro ⟨c, w⟩ ⟨⟨rid, view, x, o, v', ⟨sh, picks, val, h⟩, bodies⟩, placed⟩
    refine Plays.map (Sure.mono (plays_asks (sure_all _ fun _ => trivial) w) ?_)
    rintro ⟨σ, w'⟩ ⟨-, e⟩
    obtain rfl : w = w' := e.symm
    refine sure_map.2 (sure_skip fun _ => (sure_marks ..).next fun ⟨⟨_, u⟩, a, p, pick, ct⟩ => u ?_)
    have did (i) (n : i ∈ t.signers) : Finished F T N w.log (view, o, v') i (request T N D.table.pk t rid I msg) := by
      obtain ⟨⟨_, rfl, run, ⟨_, _, s⟩, noted⟩, ⟨z, second⟩, z', third⟩ := h i n
      obtain rfl : run = 1 := placed _ s
      exact ⟨⟨a, picks a (Option.isSome_of_mem pick)⟩, 1, z, z', ⟨_, _, s⟩, noted, second, third⟩
    obtain ⟨j, m⟩ : t.signers.Nonempty := card_pos.1 (by omega)
    obtain ⟨-, run, _, _, ⟨o', n', s⟩, -⟩ := did j m
    obtain rfl : run = 1 := placed (.step j run (.inl (.sign (request T N D.table.pk t rid I msg))) o' n') s
    obtain ⟨-, ⟨z, second⟩, -⟩ := h j m
    have asked : requestOf F T N w.log j 1 = some (request T N D.table.pk t rid I msg, rid) := by
      cases q : requestOf F T N w.log j 1 with
      | none => simpa [request] using List.findSome?_eq_none_iff.1 q _ s
      | some y =>
        obtain ⟨e, ev, u⟩ := List.exists_of_findSome?_eq_some q
        split at u
        swap; · cases u
        obtain ⟨-, v⟩ | ⟨-, v⟩ := sh.started _ _ _ ⟨_, _, ev⟩ <;> cases v
        split_ifs at u
        exact u.symm
    refine List.mem_flatten.2 ⟨_, List.mem_map_of_mem second, ?_⟩
    simp only [eventVal, asked, bodies j m, Option.elim]
    refine List.mem_filterMap.2 ⟨a, List.mem_finRange a, ?_⟩
    rw [if_pos ⟨rfl, rfl, view, v', picks a (Option.isSome_of_mem pick), many.trans (card_le_card fun i n => mem_filter.2
      ⟨mem_filter.2 ⟨mem_univ _, (good i n).1⟩, .inl (did i n)⟩), fun i n _ => did i n⟩, sh.pub]
    exact (congrArg (Option.map _) (val a p pick)).trans (congrArg some ct.symm)
end Graupel.Control
