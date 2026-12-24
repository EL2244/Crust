import Graupel.Proof.LastMessage.QuietTool
import Graupel.Witness.LastMessage.Spec
import Graupel.Witness.Run
/-! # Graupel: the rule of the later moment decides in both directions -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
open Graupel.LastMessage (Does)
variable {E : Evaluator} {F : Primitives E} {T N n : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {α : Type}
  {J : Event (scheme F T N) → Prop}

/-! ## The events that a program can cause -/
def Causes (J : Event (scheme F T N) → Prop) : Move (scheme F T N) → Prop
  | .step j run x => ∀ o n, J (.step j run x o n)
  | _ => True
abbrev Causing (J : Event (scheme F T N) → Prop) (p : Player F T N α) : Prop := Does (fun _ _ => True) (Causes J) (fun _ => True) p
theorem plays_within {p : Player F T N α} (h : Causing J p) : ∀ w : Conf F T N, (∀ e ∈ w.log.events, J e) →
    Plays g p w fun r => ∀ e ∈ r.2.log.events, J e := by
  induction p with
  | ret a => exact fun _ u => u
  | draw q k ih => exact fun w u b _ => ih b (h b) w u
  | ask x k ih =>
    intro w u
    cases x with
    | oracle z => exact ih _ (h.2 _ trivial) w u
    | corrupt i => exact sure_bind.2 (sure_pure.2 (by rw [if_neg fun c => c.1]; exact ih _ (h.2 _ trivial) w u))
    | ideal _ x => exact x.elim
    | step i run x =>
      refine Sure.bind (answer_log w i run x) fun r e => ih _ (h.2 _ trivial) _ ?_
      rcases e with e | ⟨o, m, e⟩ <;> rw [e]
      exacts [u, fun y z => (List.mem_cons.1 z).elim (fun z => z ▸ h.1 o m) (u y)]
theorem within_round {run x} (l : List Party) (h : ∀ j ∈ l, ∀ o n, J (.step j run x o n)) : Causing J (round F T N run x l) := by
  induction l with
  | nil => trivial
  | cons j l ih => exact ⟨h j (.head _), fun _ _ => (ih fun i m => h i (.tail _ m)).then fun _ => trivial⟩
theorem within_asks (p : Prog Oracle Oracle.Ans α) : Causing J (asks F T N p) := by
  induction p with
  | ret a => trivial
  | draw _ k ih => exact ih
  | ask z k ih => exact ⟨trivial, fun r _ => ih r⟩
/-- Requests go to run 1, and the last round goes to the parties of l. -/
def Placed (l : Finset Party) : Event (scheme F T N) → Prop
  | .step _ run (.inl (.sign _)) .. => run = 1
  | .step j _ (.inr (.values _)) .. => j ∈ l
  | _ => True
variable {t : Task} {I : Finset Attempt} {msg : Bytes} {lie : Fin P4 → Fin P4}
theorem within_stopped (pk) (l : Finset Party) : Causing (Placed l) (stopped F T N lie pk t I msg l) := by
  have r {run x} (h : ∀ j o n, Placed (F := F) (T := T) (N := N) l (.step j run x o n) := by exact fun _ _ _ => trivial) :
      Causing (Placed l) (round F T N run x t.signers.toList) := within_round _ fun j _ => h j
  unfold stopped requested prepare
  refine Does.then (Does.then ?_ fun _ => Does.over ?_ fun _ => trivial) fun ⟨⟨_, _⟩, _⟩ => ?_
  · refine Does.then ?_ fun _ => Does.then ?_ fun _ => Does.then ?_ fun _ => Does.then ?_ fun _ => trivial <;> exact r
  · exact within_round _ fun _ _ _ _ => rfl
  refine (within_asks _).then fun _ => (within_asks _).then fun _ => (within_asks _).then fun _ =>
    Does.then ?_ fun _ => Does.over ?_ fun _ => trivial
  exacts [r, within_round _ fun j m _ _ => mem_toList.1 m]

/-! ## The run -/
theorem opened_out {keys} {s : State E} {r rid view μ x kept o} (run : s.run r = .opened t rid view μ x kept) :
    Sure (answers F g keys) (step s r (.openers o)) fun y =>
      (∃ z, y.1 = .valueShares z) ∨ ∀ t rid v live, y.2.run r ≠ .told t rid v live := by
  have idle (b) : ∀ t rid' v live, ((s.put r .idle).store rid b).run r ≠ .told t rid' v live := fun _ _ _ _ e => by
    have : ((s.put r .idle).store rid b).run r = .idle := update_self ..
    cases this.symm.trans e
  unfold step; simp only [run]
  split_ifs
  · refine sure_skip fun _ => ?_
    split_ifs
    exacts [.inr fun _ _ _ _ e => idle .dropped _ _ _ _ e, sure_skip fun _ => sure_map.2 (sure_all _ fun _ => .inl ⟨_, rfl⟩)]
  · exact .inr fun _ _ _ _ e => idle .dropped _ _ _ _ e
  · exact .inr fun _ _ _ _ e => by cases run.symm.trans e
variable (D : Dealt) (passes : ∀ id, E.passes (E.eval D.table (g (.streams id))))
  (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
include passes few many good any has in
theorem plays_stopped (l : Finset Party) (sub : l ⊆ t.signers) : Plays g (stopped F T N lie D.table.pk t I msg l) (D.start F C) fun r =>
    ∃ rid view o, ∃ v' : ByAttempt (Fin P4), Shape D.table C 1024 (Asked T N D.table.pk t rid I msg t.signers) r.2.log ∧
      (∀ a, (r.1 a).isSome → (v' a).isSome) ∧ ∀ j ∈ l, r.2.log.Released view j (request T N D.table.pk t rid I msg) ∧
        (∃ z, Event.step (S := scheme F T N) j 1 (.inr (Input.openers o)) (Output.valueShares z) [] ∈ r.2.log.events) ∧
        ∃ z, Event.step (S := scheme F T N) j 1 (.inr (Input.values v')) (Output.responseShares z) [] ∈ r.2.log.events := by
  have bad j m := (good j m).2
  unfold stopped
  refine (plays_requested D passes few many good any has).bind ?_
  rintro ⟨⟨⟨rid, x⟩, r⟩, w⟩ ⟨sh, no, view, h⟩
  choose! k h using h
  dsimp only at sh no h ⊢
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
  refine Plays.map (Sure.mono (round_message sh' (by omega) (fun j m => bad j (sub m)) fun j m => ⟨_, rfl,
    step_told (run j (sub m)) (alive j (sub m)) fun a => by simp [hl j (sub m)]⟩) ?_)
  rintro ⟨r'', v⟩ ⟨sh'', yes, -, grows'⟩
  refine ⟨rid, view, o, fun a => (c a).map fun _ =>
      lie (Fin.ofNat P4 ((ZMod.val (∑ j, (sharesIn (r' j) a).getD 0) + 2 ^ 7) / 2 ^ 8)),
    sh'', fun a u => by simpa using u, fun j m => ⟨?_, (second j (sub m)).imp fun _ u => grows' u, ?_⟩⟩
  swap
  · obtain ⟨_, -, ⟨y, rfl, -⟩, ev⟩ := yes j m
    exact ⟨y, ev⟩
  · obtain ⟨i, e, n, ⟨_, _, s⟩, _, _, _, u, u'⟩ := (h j (sub m)).released
    exact ⟨i, sh''.pub.trans sh.pub.symm ▸ e, n, ⟨_, _, grows' (grows s)⟩, _, _, _, grows' (grows u), u'⟩

/-! ## The claims -/
theorem unsigned_later {w : Log (scheme F T N)} {f} (h : Unsigned F T N .opened w f) : Unsigned F T N .answered w f := by
  have up {y c r} (u : Finished F T N w y c r) : w.Released y.1 c r := let ⟨_, run, _, _, a, b, _⟩ := u; ⟨c, rfl, run, a, b⟩
  rintro y k l ⟨r, a, enough, all, exact⟩
  exact h y.1 k l ⟨r, a, enough.trans (card_le_card fun c m => mem_filter.2 ((mem_filter.1 m).imp_right (.imp_left up))),
    fun c m z => up (all c m z), exact⟩
theorem pr_mono {Q : Type} {R : Q → Type} (X : Env Q R) (p : Prog Q R α) {f f' : α → Prop} (h : ∀ a, f a → f' a) :
    X.Pr (f <$> p) ≤ X.Pr (f' <$> p) := by
  have e (f : α → Prop) : X.law (f <$> p) = (X.law p).map f := by
    rw [Env.law, Env.law, PMF.map_bind]
    exact congrArg _ (funext fun s => by rw [Lock.with_map, PMF.map_comp, PMF.map_comp]; rfl)
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [e, e, PMF.map_apply, PMF.map_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  split_ifs with u v
  exacts [le_rfl, (v (eq_true (h a (of_eq_true u.symm))).symm).elim, zero_le, le_rfl]
theorem later : Later := fun _ F T N C A => by
  have e (m) : (model F T N).game C (goal F T N m) A = (fun x : Prop × Forgery types × Conf F T N => x.1 ∧ Unsigned F T N m x.2.2.log x.2.1) <$>
      ((model F T N).play C A >>= fun y => (·, y) <$> (model F T N).valid y.2.log 4 y.1) := by
    simp only [Model.game, goal, Model.forged, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  unfold forge Model.adv
  rw [e, e]
  exact pr_mono _ _ fun _ => .imp_right unsigned_later
theorem countsLate : CountsLate := fun E F T N C t I msg few many good any has passes lie => by
  have start (D : Dealt) (l) : ∀ e ∈ (D.start F C : Conf F T N).log.events, Placed l e := fun e m => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; trivial
  have run (g D l sub) := (plays_stopped (g := g) (msg := msg) (lie := lie) D (fun _ => passes ..) few many good any has l sub).and
    (plays_within (within_stopped D.table.pk l) _ (start D l))
  refine ⟨fun j m => chance_one _ fun g => sure_game fun D _ opens => Plays.bind (run g D _ (erase_subset ..)) ?_,
    chance_zero _ fun g => sure_game fun D _ _ => Plays.bind (run g D _ (Subset.refl _)) ?_⟩
  · rintro ⟨c, w⟩ ⟨⟨rid, -, -, -, sh, -⟩, placed⟩
    refine Sure.mono (plays_breaker _) ?_
    rintro _ ⟨e, e'⟩
    rw [e, e']
    have no : ∀ i r k new aux, ¬ Asked T N D.table.pk t rid I msg t.signers i r (.reshare k new aux) := by
      rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u
    refine sure_map.2 (sure_map.2 ((forged_accepted opens).mono fun _ v => ⟨⟨v, .inl (sh.pub ▸ rfl), fun k l => ?_⟩, fun y k l => ?_⟩))
    · rw [reach_eq sh few no l]
      exact (card_le_card fun c m => not_not.1 ((honest_iff sh ..).not.1 (mem_filter.1 m).2)).trans_lt few
    rw [line_eq sh no l]
    rintro ⟨r, -, enough, all, -⟩
    by_cases some : ∃ i run, w.log.Started i run (.sign r)
    · obtain ⟨i, run, s⟩ := some
      obtain ⟨-, u⟩ | ⟨-, u⟩ := sh.started _ _ _ s <;> cases u
      obtain ⟨-, _, _, _, -, -, -, ev⟩ := all j m ((honest_iff sh ..).2 (good j m).2)
      exact notMem_erase j _ (placed _ ev)
    · refine (few.trans_le (enough.trans (card_le_card fun c m => ?_))).false
      rcases (mem_filter.1 m).2 with ⟨-, run, _, _, s, -⟩ | bad
      exacts [(some ⟨c, run, s⟩).elim, not_not.1 ((honest_iff sh ..).not.1 bad)]
  · rintro ⟨c, w⟩ ⟨⟨rid, view, o, v', sh, picks, h⟩, placed⟩
    refine Plays.map (Sure.mono (plays_breaker _) ?_)
    rintro _ ⟨e, e'⟩
    rw [e, e']
    refine sure_map.2 (sure_map.2 (sure_all _ fun _ ⟨u, a, pick⟩ => ?_))
    have did (i) (n : i ∈ t.signers) : Finished F T N w.log (view, o, v') i (request T N D.table.pk t rid I msg) := by
      obtain ⟨⟨_, rfl, run, ⟨_, _, s⟩, noted⟩, ⟨z, second⟩, z', third⟩ := h i n
      obtain rfl : run = 1 := placed _ s
      exact ⟨⟨a, picks a pick⟩, 1, z, z', ⟨_, _, s⟩, noted, second, third⟩
    refine u.2 (view, o, v') _ .first ⟨request T N D.table.pk t rid I msg, ⟨rfl, rfl⟩,
      many.trans (card_le_card fun i n => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (good i n).1⟩, .inl (did i n)⟩),
      fun i n _ => did i n, fun _ c _ ⟨_, i, e, _, s, _⟩ => ⟨?_, nofun⟩⟩
    rcases sh.started _ _ _ s with ⟨-, u⟩ | ⟨m, -⟩
    · cases u
    · exact e ▸ m
end Graupel.Control
