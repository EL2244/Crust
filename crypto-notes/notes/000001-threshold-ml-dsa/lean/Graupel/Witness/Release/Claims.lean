import Graupel.Proof.Release.Reading
import Graupel.Proof.Strong.Box
import Graupel.Proof.Top.LiveWit
import Graupel.Witness.LastMessage.Claims
import Graupel.Witness.Release.Spec
/-! # Graupel: the rule of a true release decides in both directions -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
open Graupel.LastMessage (Does)
open Graupel.Release (Entry entries padInputs Released Sound nearest)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {α β : Type}
  {w : Conf F T N} {l : List Entry} {D : Dealt}

/-! ## Runs with the record -/
def Noted (g : (z : Oracle) → z.Ans) (p : Player F T N α) (w : Conf F T N) (l : List Entry)
    (P : α × Conf F T N × List Entry → Prop) : Prop := Sure g (p.serve (Release.answer F T N) (w, l)) P
theorem Noted.bind {p : Player F T N α} {f : α → Player F T N β} {P P'} (h : Noted g p w l P)
    (h' : ∀ r, P r → Noted g (f r.1) r.2.1 r.2.2 P') : Noted g (p >>= f) w l P' := sure_serve_bind.2 (Sure.mono h h')
theorem Noted.map {p : Player F T N α} {f : α → β} {P : β × Conf F T N × List Entry → Prop}
    (h : Noted g p w l fun r => P (f r.1, r.2)) : Noted g (f <$> p) w l P := h.bind fun _ u => u
theorem sure_noted {win : α × Conf F T N × List Entry → Prog Oracle Oracle.Ans Prop} {A : Threshold.Adversary (scheme F T N) α}
    {P : Prop → Prop} (h : ∀ (D : Dealt) y, (∃ s, Opens D.table.pk s) →
      Noted g (A (D.table, y)) (D.start F C) [] fun r => Sure g (win r) P) : Sure g (Release.play F T N C A >>= win) P :=
  sure_bind.2 (sure_bind.2 (sure_map.2 (sure_deal.mono (by rintro _ ⟨D, rfl, o⟩; exact h D _ o))))
theorem sure_leaves {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : Sure g p P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask z k ih => exact ih _ (h _)
/-- Each party keeps the dealer's secrets, and signs with T or more parties. -/
def Kept' (D : Dealt) (w : Conf F T N) : Prop := ∀ i, Sound (D.state E T N i).secrets (w.state i)
theorem Kept'.start : Kept' D (D.start F C : Conf F T N) := fun _ => ⟨rfl, fun _ => trivial, nofun⟩
theorem Kept'.move (h : Kept' D w) (x) : Sure g ((model F T N).answer x w) fun r => Kept' D r.2 := by
  cases x with
  | oracle z => exact h
  | corrupt i => exact sure_pure.2 (by rw [if_neg fun c => c.1]; exact h)
  | ideal _ x => exact x.elim
  | step i run x =>
    by_cases ok : ¬ w.log.Corrupt i ∧ (model F T N).allows w.log i run x ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t)
    swap; · rw [Model.answer, if_neg ok]; exact h
    cases e : input (w.state i).secrets x with
    | some x' =>
      refine (answer_step (Q := fun y => Sound _ y.2) ok e (sure_leaves ((h i).step run x'))).mono fun r ⟨_, q, _, _, same⟩ j => ?_
      by_cases u : j = i
      exacts [u ▸ q, same j u ▸ h j]
    | none =>
      rw [Model.answer, if_pos ok]
      refine sure_skip fun _ => ?_
      simp only [scheme, e, Option.elim]
      intro j
      by_cases u : j = i
      · subst u; exact (congrArg (Sound _) (dif_pos rfl)).mpr (h j)
      · exact (congrArg (Sound _) (dif_neg u)).mpr (h j)
/-- A run with the record is a run without it, and each entry has the property K of the entries of its moves. -/
theorem Plays.noted {p : Player F T N α} {P} {c : Move (scheme F T N) → Prop} {K : Entry → Prop}
    (new : ∀ w x r, c x → Kept' D w → ∀ e ∈ entries F T N w x r, K e) (moves : Does (fun _ _ => True) c (fun _ => True) p) :
    ∀ {w l}, Plays g p w P → Kept' D w → (∀ e ∈ l, K e) →
      Noted g p w l fun r => P (r.1, r.2.1) ∧ Kept' D r.2.1 ∧ l ⊆ r.2.2 ∧ ∀ e ∈ r.2.2, K e := by
  induction p with
  | ret a => exact fun h k o => ⟨h, k, List.Subset.refl _, o⟩
  | draw q f ih => exact fun h k o b m => ih b (moves b) (h b m) k o
  | ask x f ih =>
    intro w l h k o
    refine sure_bind.2 (sure_map.2 (((sure_bind.1 h).and (k.move x)).mono fun r u => Sure.mono (ih r.1 (moves.2 _ trivial) u.1 u.2
      fun e m => (List.mem_append.1 m).elim (new w x r.1 moves.1 k e) (o e)) fun _ v => ⟨v.1, v.2.1, ?_, v.2.2.2⟩))
    exact List.Subset.trans (List.subset_append_right ..) v.2.2.1
theorem Plays.lift {p : Player F T N α} {P} (h : Plays g p w P) (k : Kept' D w) :
    Noted g p w l fun r => P (r.1, r.2.1) ∧ Kept' D r.2.1 ∧ l ⊆ r.2.2 :=
  Sure.mono (Plays.noted (c := fun _ => True) (K := fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
    (Proof.Two.Whole.Wide.Ground.does_any _) h k fun _ _ => trivial) fun _ u => ⟨u.1, u.2.1, u.2.2.1⟩
theorem mem_entries {x r e} (m : e ∈ entries F T N w x r) : ∃ i run vs t rid view live a k v, x = .step i run (.inr (.values vs)) ∧
    State.run (w.state i) run = .told t rid view live ∧ vs a = some v ∧
    Release.Opens w.state t.signers (State.secrets (w.state i)) a k v ∧
    e = (i, run, padInputs F (State.secrets (w.state i)) (F.hash (.values view vs)) a k v) := by
  unfold entries at m
  split at m
  swap; · cases m
  dsimp only at m
  split at m
  swap; · cases m
  next told =>
  obtain ⟨a, -, m⟩ := List.mem_filterMap.1 m
  obtain ⟨k, -, m⟩ := Option.bind_eq_some_iff.1 m
  obtain ⟨v, value, m⟩ := Option.bind_eq_some_iff.1 m
  split_ifs at m with o
  exact ⟨_, _, _, _, _, _, _, a, k, v, rfl, told, value, o, (Option.some.inj m).symm⟩
theorem plaintext_constant {state : Party → State E} {S : Finset Party} (ids : ∀ i, (state i).secrets.id = i) (some : S.Nonempty)
    (m x) : Release.plaintext state S m (x, 0) = nearest m (coefficients x 0) := by
  unfold Release.plaintext phaseShare
  rw [sum_congr rfl fun j _ => by
    rw [zero_mul, zero_add, ids, if_congr ⟨fun u => u.unique (S.isLeast_min' some), fun e => e ▸ S.isLeast_min' some⟩ rfl rfl],
    sum_ite_eq', if_pos (S.min'_mem some)]
theorem opens_constant {x y} (fixed : Constant E x y) {state : Party → State E} {S : Finset Party}
    (ids : ∀ i, (state i).secrets.id = i) (some : S.Nonempty) (p a k v) : Release.Opens state S p a k v ↔
      nearest P4 (coefficients x 0) = v ∧ nearest P (coefficients y 0) = 0 := by
  rw [Release.Opens, fixed.1, fixed.2.1, plaintext_constant ids some, plaintext_constant ids some]
theorem Kept'.ids (h : Kept' D w) (i) : (State.secrets (w.state i)).id = i := by rw [(h i).secrets]; rfl
/-- The forger wins if no request that was sent is released at all its honest signers. -/
theorem sure_unreleased {n cmd pub msg} (h : Shape pub C n cmd w.log) (few : #C < T) (opens : ∃ s, Opens pub.pk s)
    (no : ∀ i r k new aux, ¬ cmd i r (.reshare k new aux))
    (left : ∀ i run r y z, cmd i run (.sign r) → ¬ ∀ c ∈ r.signers, c ∉ C → Released F T N l w.log y z c r) :
    Sure g (Release.goal F T N l (forged T N g pub.pk msg) w) id := by
  refine sure_map.2 (sure_map.2 ((forged_accepted opens).mono fun _ v => ⟨⟨v, .inl (h.pub ▸ rfl), fun k l => ?_⟩, fun y z k l => ?_⟩))
  · rw [reach_eq h few no l]
    exact (card_le_card fun c m => not_not.1 ((honest_iff h ..).not.1 (mem_filter.1 m).2)).trans_lt few
  rw [line_eq h no l]
  rintro ⟨r, -, enough, all, -⟩
  by_cases some : ∃ i run, w.log.Started i run (.sign r)
  · obtain ⟨i, run, s⟩ := some
    exact left i run r y z (h.started _ _ _ s) fun c m u => all c m ((honest_iff h ..).2 u)
  · refine (few.trans_le (enough.trans (card_le_card fun c m => ?_))).false
    rcases (mem_filter.1 m).2 with ⟨-, run, s, -⟩ | bad
    exacts [(some ⟨c, run, s⟩).elim, not_not.1 ((honest_iff h ..).not.1 bad)]

/-! ## The last round -/
variable {t : Task} {I : Finset Attempt} {msg : Bytes} {rid : Digest}
theorem step_picked {keys} {s : State E} {r view μ x kept} {o : Attempt → ByParty Opener}
    (run : s.run r = .opened t rid view μ x kept) (alive : s.Alive rid)
    (ok : ∀ a, On (fun j => j ∈ t.signers ∧ (kept a).isSome) (o a) ∧ ∀ v ∈ kept a, o a s.secrets.id = some v.opener)
    (fit : ∀ a, (kept a).isSome → ∀ j ∈ t.signers, (x a).2 j = some (g (.wCommit rid a j ((o a j).getD 0))).1) :
    Sure (answers F g keys) (step s r (.openers o)) fun y => ∃ z, y = (.valueShares z, s.put r (.told t rid
      (F.hash (.openers view o)) fun a => (kept a).bind fun k => (chosen g s.secrets.table.A μ t.signers rid x o a).map (k, ·))) := by
  unfold step; simp only [run]; rw [if_neg (not_not.2 alive), if_neg (not_not.2 ok)]
  with_reducible refine Sure.next (forEach_eq (φ := fun a _ => some (chosen g s.secrets.table.A μ t.signers rid x o a))
    fun a v m => Sure.next (sure_openAll (fun _ _ => sure_oracle _) (fit a (Option.isSome_of_mem m))) ?_) ?_
  · delta chosen
    dsimp only
    with_reducible exact Sure.image (sure_pick ..)
  rw [if_neg (by rintro ⟨a, e⟩; cases h : kept a <;> simp [h] at e)]
  refine Sure.next (sure_hash _) (sure_map.2 (sure_all _ fun z => ⟨z, congrArg (_, s.put r <| .told t rid _ ·) (funext fun a => ?_)⟩))
  dsimp only
  cases kept a <;> cases chosen g s.secrets.table.A μ t.signers rid x o a <;> rfl
theorem round_noted {run view vs} {live : Party → ByAttempt (Kept E × Pick)} (L : List Party) (nd : L.Nodup) :
    ∀ {w : Conf F T N} {l}, Kept' D w → (∀ j ∈ L, ¬ w.log.Corrupt j) → w.log.events.length + L.length ≤ 2 ^ 40 →
    (∀ j ∈ L, State.run (w.state j) run = .told t rid view (live j) ∧ State.Alive (w.state j) rid ∧
      On (fun a => (live j a).isSome) vs) →
    (∀ state : Party → State E, (∀ i, (state i).secrets.id = i) → ∀ p a k, ∀ v ∈ vs a, Release.Opens state t.signers p a k v) →
    Noted g (round F T N run (.inr (.values vs)) L) w l fun r => l ⊆ r.2.2 ∧ ∀ j ∈ L, ∀ a, ∀ k ∈ live j a, ∀ v ∈ vs a,
      (j, run, padInputs F (D.state E T N j).secrets (F.hash (.values view vs)) a k v) ∈ r.2.2 := by
  induction L with
  | nil => exact fun _ _ _ _ _ => ⟨List.Subset.refl _, nofun⟩
  | cons j L ih =>
    intro w l kept clean small told opens
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨now, alive, full⟩ := told j (.head _)
    have other {i} (m : i ∈ L) : i ≠ j := fun e => out (e ▸ m)
    refine sure_bind.2 (sure_map.2 (((answer_step (x := .inr (.values vs)) ⟨clean j (.head _), allows_short (by simp at small; omega) ..,
      nofun⟩ rfl (step_told now alive full)).and (kept.move _)).mono ?_))
    rintro ⟨y, w'⟩ ⟨⟨_, ⟨u, rfl, -⟩, rfl, log, same⟩, kept'⟩
    dsimp only at log same kept'
    refine Noted.map (Sure.mono (ih nd kept' (fun i m => log ▸ corrupt_add.not.2 (clean i (.tail _ m)))
      (by simp [log, Log.add] at small ⊢; omega) (fun i m => same i (other m) ▸ told i (.tail _ m)) opens) fun r ⟨sub, b⟩ =>
      ⟨List.Subset.trans (List.subset_append_right ..) sub, fun i m a k mk v mv => ?_⟩)
    rcases List.mem_cons.1 m with rfl | m
    swap; · exact b i m a k mk v mv
    refine sub (List.mem_append_left _ ?_)
    simp only [entries, now]
    refine List.mem_filterMap.2 ⟨a, List.mem_finRange a, ?_⟩
    rw [show live i a = some k from mk, show vs a = some v from mv, Option.bind_some, Option.bind_some,
      if_pos (opens _ kept.ids _ a k v mv), (kept i).secrets]
variable (D) (passes : ∀ id, E.passes (E.eval D.table (g (.streams id)))) (few : #C < T) (many : T ≤ #t.signers)
  (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
include passes few many good any has in
/-- With a true value and an accepting bit, all signers note the same pad inputs for each attempt with a good challenge. -/
theorem noted_stopped {x y v'} (fixed : Constant E x y)
    (opens : nearest P4 (coefficients x 0) = v'.val ∧ nearest P (coefficients y 0) = 0) :
    Noted g (stopped F T N (fun _ => v') D.table.pk t I msg t.signers) (D.start F C) [] fun r =>
      ∀ a, (r.1 a).isSome → ∃ z, ∀ j ∈ t.signers, (j, 1, z) ∈ r.2.2 := by
  have bad j m := (good j m).2
  unfold stopped
  refine ((plays_requested D passes few many good any has).lift .start).bind ?_
  rintro ⟨⟨⟨rid, b⟩, r⟩, w, l⟩ ⟨⟨sh, no, view, h⟩, kept, -⟩
  choose! k h using h
  dsimp only at sh no h kept ⊢
  refine ((plays_asks (sure_code (sure_each_eq fun a => sure_each_eq fun j => sure_unmask D no h j a)) w).lift kept).bind ?_
  rintro ⟨o, _, l⟩ ⟨⟨eo, rfl⟩, -⟩
  have ho a j (m : j ∈ t.signers) : o a j = (k j a).map (·.opener) := (congrFun₂ eo a j).trans (if_pos m)
  have ho' a j (m : j ∉ t.signers) : o a j = none := (congrFun₂ eo a j).trans (if_neg m)
  have fit a (u : a ∈ I) j (m : j ∈ t.signers) : (b a).2 j = some (g (.wCommit rid a j ((o a j).getD 0))).1 := by
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (((h j m).has a).2 u)
    rw [ho a j m, e]; exact (h j m).fit a v e
  clear eo
  refine ((plays_asks (sure_code (sure_digest ..)) _).lift kept).bind ?_
  rintro ⟨_, _, l⟩ ⟨⟨rfl, rfl⟩, -⟩
  refine (Plays.lift (plays_asks (sure_code (sure_each_eq (v := fun a => if a ∈ I then
    chosen g D.table.pk.A (digestOf g D.table.pk msg) t.signers rid b o a else none) fun a => ?_)) _) kept).bind ?_
  · split_ifs with u
    · with_reducible refine Sure.next (sure_openAll (fun _ _ => sure_oracle _) (fit a u)) ?_
      delta chosen
      dsimp only
      with_reducible exact sure_pick ..
    · rfl
  rintro ⟨c, w, l⟩ ⟨⟨ec, rfl⟩, -⟩
  dsimp only at ec sh h kept ⊢
  refine (Plays.lift (round_message sh (by omega) bad fun j m => ⟨_, rfl, step_picked (h j m).run (h j m).alive (fun a => ⟨fun i => ?_,
    fun v e => ?_⟩) fun a u => fit a (((h j m).has a).1 u)⟩) kept).bind ?_
  · by_cases n : i ∈ t.signers
    · simp [ho a i n, (h i n).has, (h j m).has, n]
    · simp [ho' a i n, n]
  · rw [(h j m).secrets]; exact (ho a j m).trans (by rw [e]; rfl)
  rintro ⟨r', w', l⟩ ⟨⟨sh', yes, -, -⟩, kept', -⟩
  let live (j : Party) (a : Attempt) := (k j a).bind fun y => (c a).map (y, ·)
  have held j (m : j ∈ t.signers) a (p) (u : c a = some p) : ∃ y, k j a = some y := Option.isSome_iff_exists.1
    (((h j m).has a).2 (by_contra fun n => by simp [ec, n] at u))
  refine Noted.bind (round_noted (D := D) (t := t) (rid := rid) (view := F.hash (.openers view o)) (live := live) _ t.signers.nodup_toList
    kept' (fun j m u => bad j (mem_toList.1 m) ((sh'.corrupt j).1 u))
    (by have := sh'.short; have : t.signers.toList.length ≤ 128 := by simpa using card_le_univ t.signers
        dsimp only at *; omega) (fun j m => ?_) fun state ids p a y v m => ?_) fun r ⟨_, got⟩ a u => ?_
  · have m := mem_toList.1 m
    obtain ⟨_, -, ⟨z, e⟩, -⟩ := yes j m
    have e : w'.state j = _ := congrArg (·.2) e
    refine ⟨?_, by rw [e]; exact (h j m).alive, fun a => ?_⟩
    · rw [e, (h j m).secrets]
      refine (congrArg (Run.told t rid _) (funext fun a => ?_) : Run.told t rid _ _ = _)
      by_cases n : a ∈ I
      · simp only [live, ec, if_pos n]; rfl
      · simp [live, Option.not_isSome_iff_eq_none.1 (mt ((h j m).has a).1 n)]
    · cases u : c a with
      | none => simp [live, u]
      | some p => obtain ⟨y, e⟩ := held j m a p u; simp [live, u, e]
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m
    exact (opens_constant fixed ids (card_pos.1 (by omega)) ..).2 opens
  · obtain ⟨p, u⟩ : ∃ p, c a = some p := Option.isSome_iff_exists.1 u
    obtain ⟨j₀, m₀⟩ := card_pos.1 (show 0 < #t.signers by omega)
    obtain ⟨y₀, -⟩ := held j₀ m₀ a p u
    refine ⟨padInputs F (D.state E T N j₀).secrets (F.hash (.values (F.hash (.openers view o)) fun a => (c a).map fun _ => v'))
      a (y₀, p) v', fun j m => ?_⟩
    obtain ⟨y, e⟩ := held j m a p u
    have := got j (mem_toList.2 m) a (y, p) (by simp [live, u, e]) v' (by simp [u])
    simpa only [padInputs, Evaluator.lockInput, fixed.1, fixed.2.1, fixed.2.2 _ 0, Dealt.state] using this

/-! ## The claims -/
theorem laterStill : LaterStill := fun E F T N C A => by
  have drop {β : Type} (p : Player F T N β) (w l) :
      (fun r => (r.1, r.2.1)) <$> p.serve (Release.answer F T N) (w, l) = p.serve (model F T N).answer w := by
    induction p generalizing w l with
    | ret a => rfl
    | draw q k ih => exact congrArg _ (funext fun b => ih b w l)
    | ask x k ih =>
      refine (_root_.map_bind (m := Prog _ _) ..).trans ((bind_map_left (m := Prog _ _) ..).trans ?_)
      exact congrArg _ (funext fun r => ih r.1 r.2 _)
  let p := Release.play F T N C A >>= fun y => (·, y) <$> (model F T N).valid y.2.1.log 4 y.1
  have play : (model F T N).play C A = (fun r => (r.1, r.2.1)) <$> Release.play F T N C A := by
    simp only [Model.play, Release.play, _root_.map_bind, drop]
    congr!
  have a : (model F T N).game C (goal F T N .answered) A = (fun x => x.1 ∧ Unsigned F T N .answered x.2.2.1.log x.2.1) <$> p := by
    simp only [p, Model.game, play, goal, Model.forged, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  have b : (Release.play F T N C A >>= fun r => Release.goal F T N r.2.2 r.1 r.2.1) = (fun x => x.1 ∧ ∀ y z,
      (model F T N).New x.2.2.1.log (Released F T N x.2.2.2 x.2.2.1.log y z) true 4 x.2.1) <$> p := by
    simp only [p, Release.goal, Model.forged, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  unfold forge Model.adv Release.forge
  rw [a, b]
  refine pr_mono _ _ fun _ => .imp_right fun h y z k l ⟨r, own, enough, all, exact⟩ => h y k l ⟨r, own,
    enough.trans (card_le_card fun c m => mem_filter.2 ((mem_filter.1 m).imp_right (.imp_left (·.1)))), fun c m u => (all c m u).1, exact⟩
/-- Each value in a last round is v'. -/
def Valued (v' : Fin P4) : Event (scheme F T N) → Prop
  | .step _ _ (.inr (.values vs)) .. => ∀ a, ∀ v ∈ vs a, v = v'
  | _ => True
theorem valued_stopped (v' pk) : Causing (Valued v') (stopped F T N (fun _ => v') pk t I msg t.signers) := by
  have r {run x} (h : ∀ j o n, Valued (F := F) (T := T) (N := N) v' (.step j run x o n) := by exact fun _ _ _ => trivial) :
      Causing (Valued v') (round F T N run x t.signers.toList) := within_round _ fun j _ => h j
  unfold stopped requested prepare
  refine Does.then (Does.then ?_ fun _ => Does.over r fun _ => trivial) fun ⟨⟨_, _⟩, _⟩ => ?_
  · refine Does.then ?_ fun _ => Does.then ?_ fun _ => Does.then ?_ fun _ => Does.then ?_ fun _ => trivial <;> exact r
  refine (within_asks _).then fun _ => (within_asks _).then fun _ => (within_asks _).then fun _ =>
    Does.then r fun _ => Does.over (r fun _ _ _ a v m => ?_) fun _ => trivial
  obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 m
  exact e.symm
include passes few many good any has in
/-- The forger wins after a full run, if entries with the property K cannot stand for all signers on one input. -/
theorem wins_after {lie} {c : Move (scheme F T N) → Prop} {K : Entry → Prop} (opens : ∃ s, Opens D.table.pk s)
    (new : ∀ (w : Conf F T N) x r, c x → Kept' D w → ∀ e ∈ entries F T N w x r, K e)
    (moves : Does (fun _ _ => True) c (fun _ => True) (stopped F T N lie D.table.pk t I msg t.signers))
    (never : ∀ z, ¬ ∀ j ∈ t.signers, ∃ run, K (j, run, z)) :
    Noted g (stopped F T N lie D.table.pk t I msg t.signers >>= fun _ => breaker F T N D.table.pk msg) (D.start F C) []
      fun r => Sure g (Release.goal F T N r.2.2 r.1 r.2.1) id := by
  refine (Plays.noted new moves (plays_stopped D passes few many good any has _ (Subset.refl _)) .start fun _ m => by cases m).bind ?_
  rintro ⟨_, w, l⟩ ⟨⟨rid, -, -, -, sh, -⟩, kept, -, all⟩
  refine Sure.mono (Plays.noted (c := Causes fun _ => False) (K := K) (fun _ x _ u _ e m => ?_) (within_asks _)
    (plays_breaker _) kept all) ?_
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, -⟩ := mem_entries m
    exact (u Output.refused []).elim
  rintro ⟨_, _, l⟩ ⟨⟨rfl, rfl⟩, -, -, all⟩
  refine sure_unreleased sh few opens (by rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u) ?_
  rintro _ _ _ y z (⟨-, u⟩ | ⟨-, u⟩) each <;> cases u
  exact never z fun j m => let ⟨_, run, _, e⟩ := each j m (good j m).2; ⟨run, all _ e⟩
theorem countsRelease : CountsRelease := fun E F T N C t I msg few many good any has passes x y fixed v' => by
  refine ⟨fun shut => chance_one _ fun g => sure_noted fun D _ opens => wins_after (K := fun _ => False) D (fun _ => passes ..)
    few many good any has opens (fun w _ _ u kept e m => ?_) (valued_stopped v' _) fun _ all => ?_,
    fun opens => chance_zero _ fun g => sure_noted fun D _ _ => ?_⟩
  · obtain ⟨i, run, vs, t', rid, view, live, a, k, v, rfl, told, value, o, -⟩ := mem_entries m
    obtain rfl := u Output.refused [] a v value
    have := (kept i).run run
    rw [told] at this
    exact shut ((opens_constant fixed kept.ids (card_pos.1 (lt_of_lt_of_le (show 0 < T by omega) this.1)) ..).1 o)
  · obtain ⟨j, m⟩ := card_pos.1 (show 0 < #t.signers by omega)
    exact (all j m).elim fun _ => id
  refine Noted.bind (Sure.and (Plays.lift ((plays_stopped D (fun _ => passes ..) few many good any has _ (Subset.refl _)).and
    (plays_within (within_stopped D.table.pk t.signers) _ fun e m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; trivial)) .start)
    (noted_stopped D (fun _ => passes ..) few many good any has fixed opens)) ?_
  rintro ⟨c, w, l⟩ ⟨⟨⟨⟨rid, view, o, vs, sh, picks, h⟩, placed⟩, kept, -⟩, got⟩
  refine Noted.bind ((plays_breaker _).lift kept) ?_
  rintro ⟨_, w, l'⟩ ⟨⟨rfl, rfl⟩, -, sub⟩
  refine sure_map.2 (sure_map.2 (sure_all _ fun _ ⟨u, a, pick⟩ => ?_))
  obtain ⟨z, got⟩ := got a pick
  have did (i) (n : i ∈ t.signers) : Released F T N l' w.log (view, o, vs) z i (request T N D.table.pk t rid I msg) := by
    obtain ⟨⟨_, rfl, run, ⟨_, _, s⟩, noted⟩, ⟨z, second⟩, z', third⟩ := h i n
    obtain rfl : run = 1 := placed _ s
    exact ⟨⟨⟨a, picks a pick⟩, 1, z, z', ⟨_, _, s⟩, noted, second, third⟩, 1, ⟨_, _, s⟩, sub (got _ n)⟩
  refine u.2 (view, o, vs) z _ .first ⟨request T N D.table.pk t rid I msg, ⟨rfl, rfl⟩,
    many.trans (card_le_card fun i n => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (good i n).1⟩, .inl (did i n)⟩),
    fun i n _ => did i n, fun _ c _ ⟨_, i, e, _, s, _⟩ => ⟨?_, nofun⟩⟩
  rcases sh.started _ _ _ s with ⟨-, u⟩ | ⟨m, -⟩
  · cases u
  · exact e ▸ m
theorem countsApart : CountsApart := fun E F T N C t I msg few many good any has passes j m j' m' apart lie => by
  refine chance_one _ fun g => sure_noted fun D _ opens => wins_after (c := fun _ => True)
    (K := fun e => ∃ p view a k v, p.id = e.1 ∧ e.2.2 = padInputs F p view a k v) D (fun _ => passes ..) few many good any has opens
    (fun w _ _ _ kept e u => ?_) (Proof.Two.Whole.Wide.Ground.does_any _) fun z all => ?_
  · obtain ⟨i, _, _, _, _, _, _, _, _, _, -, -, -, -, rfl⟩ := mem_entries u
    exact ⟨_, _, _, _, _, kept.ids i, rfl⟩
  obtain ⟨_, p, view, a, k, v, id, e⟩ := all j m
  obtain ⟨_, p', view', a', k', v', id', e'⟩ := all j' m'
  have same := congrArg (·.1) (e.symm.trans e')
  obtain rfl : view = view' := congrArg Context.view same
  obtain rfl : a = a' := congrArg Context.attempt same
  exact apart p p' id id' view a k k' v v' same
/-- An evaluator that passes all blocks and gives fixed ciphertexts. -/
def fixedAt (x : Party → RQ) (y : RQ) : Evaluator := { Live.inClear with
  passes := fun _ => True
  valueAt := fun i _ _ _ _ => (x i, 0)
  rejectAt := fun _ _ _ _ _ => (y, 0)
  switch := fun _ => Table.timesLockSecret }
theorem nearest_bit (m : ℕ) (b : Fin 2) (low : 2 ≤ m) (most : m ≤ 2 ^ 40) :
    nearest m (coefficients (algebraMap ZQ RQ (b * Q / m : ℕ)) 0) = b := by
  have unit : coefficients 1 0 = 1 := (Proof.Two.Actual.fits _ _ _ Live.inClear.host 1 1 ∅ le_rfl (by decide) one_pos).unit
  have m0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have Q0 : (2 : ℝ) ^ 42 < realQ := by norm_num [realQ]
  have m1 : (m : ℝ) ≤ 2 ^ 40 := by exact_mod_cast most
  rw [Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply, unit, smul_eq_mul, mul_one]
  refine Release.nearest_eq (e := (b * Q / m : ℕ) / realQ - (b : ℕ) / m) (by omega)
    (by rw [add_sub_cancel]; exact Proof.Up.aims_nat _) ?_
  have h1 : (m * (b * Q / m : ℕ) : ℝ) ≤ (b : ℕ) * realQ := by rw [← q6]; exact_mod_cast Nat.mul_div_le _ _
  have h2 : ((b : ℕ) * realQ : ℝ) < m * ((b * Q / m : ℕ) + 1) := by
    rw [← q6]; exact_mod_cast Nat.lt_mul_div_succ _ (show 0 < m by omega)
  generalize ((b * Q / m : ℕ) : ℝ) = n at h1 h2
  rw [show n / realQ - (b : ℕ) / m = (m * n - (b : ℕ) * realQ) / (m * realQ) by field_simp, abs_div, abs_of_nonpos (by linarith),
    abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_one (by positivity)]
  nlinarith
theorem metRelease : MetRelease := by
  have zero (m) (low : 2 ≤ m) (most : m ≤ 2 ^ 40) : nearest m (coefficients 0 0) = 0 := by simpa using nearest_bit m 0 low most
  refine ⟨fun b => ⟨fixedAt 0 _, _, fun _ _ => trivial, ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩,
    zero _ (by decide) (by decide), nearest_bit P b (by decide) (by decide)⟩, ?_⟩
  have ne : (1 : RQ) ≠ 0 := fun e => by
    have : coefficients 1 0 = 1 := (Proof.Two.Actual.fits _ _ _ Live.inClear.host 1 1 ∅ le_rfl (by decide) one_pos).unit
    rw [e, map_zero] at this
    exact absurd this (by decide +kernel)
  refine ⟨{ fixedAt 0 0 with switch := fun i _ _ _ => (0, if i = 1 then 1 else 0) }, ⟨fun
    | .half c => if c = 0 then 0 else 1 | .lock _ l => l 0 | _ => 0, (Live.silentPrimitives Live.inClear).prf⟩,
    fun _ _ => trivial, fun _ _ => ⟨rfl, rfl⟩, fun p p' id id' view a k k' v v' e => ?_⟩
  have := congrFun (congrArg Context.ciphertexts e) 0
  simp [padInputs, id, id', ne] at this
end Graupel.Control
