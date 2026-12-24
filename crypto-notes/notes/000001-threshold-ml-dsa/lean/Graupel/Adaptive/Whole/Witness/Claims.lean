import Graupel.Adaptive.Proof.Points
import Graupel.Adaptive.Whole.Witness.Base
import Graupel.Witness.Delivery.EveryRare
import Graupel.Witness.Reuse.Alg
/-! # The witnesses of the adaptive game -/
noncomputable section
namespace Graupel.Adaptive.Control
open Classical Finset Function Common Common.Threshold Graupel.Control
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {α β : Type} {g : (z : Query) → z.Ans} {M : Model (scheme F T N)}
  {prf : Key → (x : PrfInput) → x.Ans}

/-! ## The start, and corruptions -/
variable (F T N) in
def start (d : Table × (Party → State E)) : Conf F T N := ⟨⟨d.1, []⟩, fun i => (d.2 i, []), ()⟩
theorem down_start (D : Dealt) : down prf (start F T N (D.table, D.state E T N)) = D.start (keyed F prf) ∅ := by
  simp only [Dealt.start, toList_empty]; rfl
theorem game_eq (win : Goal (scheme F T N) α) (A) : M.game ∅ win A = ((deal F T N).via fun z => call (R := Query.Ans) (.inl z)) >>= fun d =>
    (A (d.1, fun _ => none)).serve M.answer (start F T N d) >>= fun r => win r.1 r.2 := by
  simp only [Model.game, Model.play, scheme, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, toList_empty, notMem_empty,
    if_false]; rfl
theorem sure_game {win : Goal (scheme F T N) α} {A : Threshold.Adversary (scheme F T N) α} {P : Prop → Prop}
    (h : ∀ D : Dealt, (∃ s, Opens D.table.pk s) → Sure g ((A (D.table, fun _ => none)).serve M.answer (start F T N (D.table, D.state E T N)))
      fun r => Sure g (win r.1 r.2) P) : Sure g (M.game ∅ win A) P :=
  game_eq win A ▸ sure_bind.2 (sure_left (sure_deal.mono (by rintro _ ⟨D, rfl, o⟩; exact sure_bind.2 (h D o))))
theorem forget {p : Player F T N α} {P} : ∀ {w l}, Sure g (p.serve (model F T N).answer w) P →
    Sure g (p.serve (answer F T N) (w, l)) fun r => P (r.1, r.2.1) := by
  induction p with
  | ret a => exact id
  | draw q k ih => exact fun h b m => ih b (h b m)
  | ask x k ih => exact fun h => sure_bind.2 (sure_map.2 ((sure_bind.1 h).mono fun _ => ih _))
theorem sure_noted {A : Adversary F T N} {P : Prop → Prop} {win : Forgery types × Conf F T N × List Release.Entry → Prog Query Query.Ans Prop}
    (h : ∀ D : Dealt, (∃ s, Opens D.table.pk s) → Sure g ((A (D.table, fun _ => none)).serve (model F T N).answer
      (start F T N (D.table, D.state E T N))) fun r => ∀ l, Sure g (win (r.1, r.2, l)) P) :
    Sure g ((scheme F T N).setup >>= fun d => (A (d.1, fun _ => none)).serve (answer F T N) (⟨⟨d.1, []⟩, d.2.1, d.2.2⟩, []) >>= win) P :=
  sure_bind.2 (sure_map.2 (sure_left (sure_deal.mono (by rintro _ ⟨D, rfl, o⟩; exact sure_bind.2 ((forget (h D o)).mono fun _ u => u _)))))
theorem plays_lifted {p : Graupel.Control.Player (keyed F (prfOf g)) T N α} {w : Conf F T N} {P} (h : Plays (oraOf g) p (down (prfOf g) w) P) :
    Sure g ((p.via relay').serve (model F T N).answer w) fun y => P (y.1, down (prfOf g) y.2) := sure_relay move_down h
theorem sure_asks {p : Prog Oracle Oracle.Ans α} {P} (h : Sure (oraOf g) p P) (w : Conf F T N) :
    Sure g ((lifted F T N (asks F T N p)).serve M.answer w) fun y => P y.1 ∧ y.2 = w := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact ih _ h
theorem corrupt_fall {w : Log (scheme F T N)} {i j} : (w.add (.corrupt j)).Corrupt i ↔ i = j ∨ w.Corrupt i := by simp [Log.Corrupt, Log.add]
/-- The corrupted parties. -/
def fallen (w : Log (scheme F T N)) : Finset Party := {i | w.Corrupt i}
theorem mem_fallen {w : Log (scheme F T N)} {i} : i ∈ fallen w ↔ w.Corrupt i := by simp [fallen]
theorem count_fall {w : Log (scheme F T N)} {j} : #(fallen (w.add (.corrupt j))) ≤ #(fallen w) + 1 :=
  (card_le_card (t := insert j (fallen w)) fun i m => by simpa [corrupt_fall, mem_fallen] using m).trans (card_insert_le ..)
/-- The log w' adds corruptions of the parties of l to w. -/
structure Fell (l : List Party) (w w' : Conf F T N) : Prop where
  (state : w'.state = w.state) (events : w'.log.events = l.reverse.map (fun j : Party => Event.corrupt j) ++ w.log.events) (pub : w'.log.pub = w.log.pub)
theorem sure_falls {b : ℕ} (can : ∀ w j, #(fallen w) + 1 ≤ b → M.corruptible w j) : ∀ (l : List Party) (w : Conf F T N), l.Nodup →
    (∀ j ∈ l, ¬ w.log.Corrupt j) → #(fallen w.log) + l.length ≤ b →
    Sure g ((falls F T N l).serve M.answer w) fun r => Fell l w r.2 ∧ ∀ j ∈ l, r.1 j = some (w.state j)
  | [], _, _, _, _ => ⟨⟨rfl, rfl, rfl⟩, nofun⟩
  | j :: l, w, nd, clean, room => by
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    have := count_fall (w := w.log) (j := j)
    rw [List.length_cons] at room
    refine sure_bind.2 (sure_pure.2 ?_)
    rw [if_pos ⟨can _ _ (by omega), clean j (.head _)⟩]
    refine (sure_serve_bind (p := falls F T N l)).2 ((sure_falls can l { w with log := w.log.add (.corrupt j) } nd (fun i m c => (corrupt_fall.1 c).elim
      (fun e => out (e ▸ m)) (clean i (.tail _ m))) (by dsimp only; omega)).mono fun r u => ⟨⟨u.1.state, ?_, u.1.pub⟩, fun i m => ?_⟩)
    · simp [u.1.events, Log.add]
    · rcases List.mem_cons.1 m with rfl | m
      exacts [update_self .., (update_of_ne (fun e : i = j => out (e ▸ m)) ..).trans (u.2 i m)]
theorem Fell.shape {l : Finset Party} {w w' : Conf F T N} {pub n cmd} (f : Fell l.toList w w') (h : Shape pub ∅ n cmd (downLog prf w.log)) :
    Shape pub l (n + 128) cmd (downLog prf w'.log) := by
  refine ⟨f.pub.trans h.pub, ?_, fun i => ?_, fun i run c ⟨o, m, e⟩ => h.started i run c ⟨o, m, ?_⟩⟩
  · have := h.short; have := card_le_univ l
    simp only [downLog, f.events, List.length_map, List.length_append, List.length_reverse, length_toList, Fintype.card_fin] at *; omega
  · have := (h.corrupt i).not.2 (notMem_empty i)
    rw [← (alike (prf := prf)).corrupt] at this ⊢
    simpa [Log.Corrupt, f.events] using fun c => absurd c this
  · simpa [f.events] using step_down.2 (by simpa [f.events] using step_down.1 e)
theorem can_real (w : Log (scheme F T N)) (j) (h : #(fallen w) + 1 ≤ T - 1) : (model F T N).corruptible w j := by
  show #(fallen w) + 1 < T; omega
theorem none_corrupt {w : Log (scheme F T N)} {pub n cmd} (h : Shape pub ∅ n cmd (downLog prf w)) (i) : ¬ w.Corrupt i :=
  (alike (prf := prf)).corrupt ▸ (h.corrupt i).not.2 (notMem_empty i)
theorem real_falls {C : Finset Party} (few : #C < T) {w : Conf F T N} {pub n cmd} (h : Shape pub ∅ n cmd (downLog prf w.log)) :
    Sure g ((falls F T N C.toList).serve (model F T N).answer w) fun r => Fell C.toList w r.2 ∧ ∀ j ∈ C, (r.1 j).isSome :=
  (sure_falls can_real _ w C.nodup_toList (fun j _ => none_corrupt h j) (by
    rw [eq_empty_of_forall_notMem (s := fallen _) fun j m => none_corrupt h j (mem_fallen.1 m), length_toList, card_empty]; omega)).mono
    fun _ => .imp_right fun u j m => u j (mem_toList.2 m) ▸ rfl
theorem few_falls (l : List Party) {α : Type} {k : _ → Player F T N α} {q m : ℕ}
    (h : ∀ r, Law.Calls Move.isOracle (k r) q ∧ Law.Calls (!Move.isOracle ·) (k r) m) :
    Law.Calls Move.isOracle (falls F T N l >>= k) q ∧ Law.Calls (!Move.isOracle ·) (falls F T N l >>= k) (l.length + m) := by
  have a : Law.Calls Move.isOracle (falls F T N l) 0 ∧ Law.Calls (!Move.isOracle ·) (falls F T N l) l.length := by
    induction l with
    | nil => exact ⟨trivial, trivial⟩
    | cons j l ih => exact ⟨⟨le_rfl, fun _ => Hop.calls_add (p := falls F T N l) (m := 0) ih.1 fun _ => trivial⟩,
        ⟨Nat.le_add_left 1 _, fun _ => Hop.calls_add (p := falls F T N l) (m := 0) ih.2 fun _ => trivial⟩⟩
  exact ⟨Hop.calls_le a.1 (fun r => (h r).1) (by omega), Hop.calls_add a.2 fun r => (h r).2⟩
theorem few_asks {p : Prog Oracle Oracle.Ans α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls Move.isOracle (lifted F T N (asks F T N p)) n ∧ Law.Calls (!Move.isOracle ·) (lifted F T N (asks F T N p)) 0 := by
  induction p generalizing n with
  | ret a => exact ⟨trivial, trivial⟩
  | draw q k ih => exact ⟨fun b m => (ih b (h b m)).1, fun b m => (ih b (h b m)).2⟩
  | ask z k ih => exact ⟨⟨h.1, fun r => (ih r (h.2 r)).1⟩, ⟨le_rfl, fun r => (ih r (h.2 r)).2⟩⟩

/-! ## The goal and the counts -/
theorem sure_breaker (pk msg) (w : Conf F T N) : Sure g ((lifted F T N (breaker F T N pk msg)).serve (model F T N).answer w)
    fun y => y.1 = forged T N (oraOf g) pk msg ∧ y.2 = w :=
  have first : Sure (oraOf g) (digest (fun x => call (Oracle.H x)) pk msg) (· = digestOf (oraOf g) pk msg) := rfl
  sure_asks (P := (· = forged T N (oraOf g) pk msg)) (first.next ((sure_ask _).next ((sure_ask _).next (sure_pure.2 rfl)))) w
theorem forged_mono {level Q Q' f} {c : Conf F T N} (h : Q c.log f → Q' c.log f) (u : Sure g (M.forged level Q f c) id) :
    Sure g (M.forged level Q' f c) id := sure_map.2 ((sure_map.1 u).mono fun _ => .imp_right h)
theorem later {w : Log (scheme F T N)} {f} (h : Unsigned F T N .opened w f) : Unsigned F T N .answered w f :=
  (unsigned_down (prf := F.prf)).1 (unsigned_later (unsigned_down.2 h))
theorem laterStill {w : Log (scheme F T N)} {f} (h : Unsigned F T N .answered w f) (l y z) :
    (model F T N).New w (Released F T N l w y z) true 4 f := by
  rintro k u ⟨r, a, enough, all, exact⟩
  exact h y k u ⟨r, a, enough.trans (card_le_card fun c m => mem_filter.2 ((mem_filter.1 m).imp_right (.imp_left (·.1)))),
    fun c m z => (all c m z).1, exact⟩
theorem few_breaker {pk msg} : Law.Calls Move.isOracle (lifted F T N (breaker F T N pk msg)) 4 ∧
    Law.Calls (!Move.isOracle ·) (lifted F T N (breaker F T N pk msg)) 0 := by
  unfold breaker
  exact few_asks ⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ => ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
theorem won_run {C : Finset Party} {msg} (few : #C < T) (D : Dealt) (opens : ∃ s, Opens D.table.pk s) :
    Sure g ((falls F T N C.toList >>= fun r => (fun f => if ∀ j ∈ C, (r j).isSome then f else { f with sig := Reuse.void }) <$>
      lifted F T N (breaker F T N D.table.pk msg)).serve (model F T N).answer
      (start F T N (D.table, D.state E T N))) fun r => Sure g ((model F T N).forged 4 (Unsigned F T N .opened) r.1 r.2) id := by
  have sh := shape_start (F := keyed F (prfOf g)) (T := T) (N := N) (C := ∅) D
  rw [← down_start] at sh
  refine sure_serve_bind.2 ((real_falls few sh).mono fun r ⟨f, got⟩ => ?_)
  simp only [if_pos got, id_map']
  refine (sure_breaker ..).mono ?_
  rintro _ ⟨e, e'⟩; rw [e, e']
  exact sure_forged unsigned_down (sure_wins (w := down _ r.2) (f.shape sh) few opens (fun _ _ _ _ _ => id) nofun)
theorem sure_unreleased {A : Adversary F T N} {P : Prop → Prop} (h : ∀ D : Dealt, (∃ s, Opens D.table.pk s) →
    Sure g ((A (D.table, fun _ => none)).serve (model F T N).answer (start F T N (D.table, D.state E T N))) fun r => ∀ l,
      Sure g ((model F T N).forged 4 (fun w f => ∀ y z, (model F T N).New w (Released F T N l w y z) true 4 f) r.1 r.2) P) :
    Sure g (do
      let (pub, state, shared) ← (scheme F T N).setup
      let r ← (A (pub, fun _ => none)).serve (answer F T N) (⟨⟨pub, []⟩, state, shared⟩, [])
      (model F T N).forged 4 (fun w f => ∀ y z, (model F T N).New w (Released F T N r.2.2 w y z) true 4 f) r.1 r.2.1) P :=
  sure_noted (win := fun r => (model F T N).forged 4 (fun w f => ∀ y z, (model F T N).New w (Released F T N r.2.2 w y z) true 4 f) r.1 r.2.1) h
theorem won : Won := fun _ F T N C msg few => by
  intro A
  refine ⟨fun _ => ?_, chance_one _ fun g => sure_game fun D o => ?_, chance_one _ fun g => sure_game fun D o => ?_,
    chance_one _ fun g => sure_unreleased fun D o => ?_⟩
  · rw [← length_toList]; exact few_falls (m := 0) _ fun _ => ⟨Law.calls_map.2 few_breaker.1, Law.calls_map.2 few_breaker.2⟩
  · exact won_run few D o
  · exact (won_run few D o).mono fun _ u => forged_mono (fun h => later h) u
  · exact (won_run few D o).mono fun _ u l => forged_mono (fun h => laterStill (later h) l) u
section
variable {F : Primitives E} {g : (z : Oracle) → z.Ans} {t : Task} {I : Finset Attempt} {msg : Bytes} (D : Dealt)
/-- The parties of l open on one view. -/
theorem plays_some (passes : ∀ id, E.passes (E.eval D.table (g (.streams id)))) (one : 1 ≤ T) (many : T ≤ #t.signers)
    (good : ∀ j ∈ t.signers, j.val < N) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a) {l : Finset Party} (sub : l ⊆ t.signers) :
    Plays g (requested F T N D.table.pk t I msg l.toList) (D.start F ∅) fun r =>
      Shape D.table ∅ 768 (Asked T N D.table.pk t r.1.1.1 I msg l) r.2.log ∧
      ∃ view, ∀ j ∈ l, r.2.log.Released view j (request T N D.table.pk t r.1.1.1 I msg) := by
  refine (plays_prepare D passes one many fun j m => ⟨good j m, notMem_empty j⟩).bind ?_
  rintro ⟨⟨rid, x⟩, w⟩ ⟨sh, view, h⟩
  choose! k h using h
  dsimp only at sh h ⊢
  refine Plays.map (Sure.mono (round_all (cmd' := Asked T N D.table.pk t rid I msg l) sh (by omega) (fun j _ => notMem_empty j)
    (fun _ _ _ u => by cases u.1) (fun _ _ _ => .inl) (fun _ m _ e => .inr ⟨m, (Sum.inl.inj e).symm⟩)
    fun j m => let h := h j (sub m); ⟨.sign t.signers rid I msg, by rw [h.secrets]; exact if_pos rfl, step_sign (μ := digestOf g D.table.pk msg)
      h.idle h.batch ⟨any, fun a u => (h.has a).2 (has a u)⟩ (by rw [h.secrets]; rfl) rfl⟩) ?_)
  rintro ⟨r, v⟩ ⟨sh, yes, -, -⟩
  refine ⟨sh, F.hash (.request view I (digestOf g D.table.pk msg)), fun j m => ?_⟩
  obtain ⟨_, -, q, ev⟩ := yes j m
  obtain ⟨rfl, -⟩ := Prod.mk.inj q
  exact ⟨j, rfl, 1, ⟨_, _, ev⟩, _, _, _, ev, .head _⟩
end
theorem counts : Counts := fun E F T N t I msg one many good any has passes => by
  have run (g) (D : Dealt) {l C : Finset Party} (sub : l ⊆ t.signers) (few : #C < T) {P : Prop → Prop}
      (h : ∀ rid view (w : Graupel.Control.Conf (keyed F (prfOf g)) T N), Shape D.table C 896 (Asked T N D.table.pk t rid I msg l) w.log →
        (∀ j ∈ l, w.log.Released view j (request T N D.table.pk t rid I msg)) →
        Sure (oraOf g) ((Graupel.model _ T N).unreleased 4 (forged T N (oraOf g) D.table.pk msg) w) P) :
      Sure g ((lifted F T N (requested F T N D.table.pk t I msg l.toList) >>= fun _ => falls F T N C.toList >>= fun _ =>
        lifted F T N (breaker F T N D.table.pk msg)).serve (model F T N).answer (start F T N (D.table, D.state _ T N)))
        fun r => Sure g ((model F T N).forged 4 (Unsigned F T N .opened) r.1 r.2) P := by
    rw [← relay_requested (prf := prfOf g)]
    refine sure_serve_bind.2 ((plays_lifted (down_start D ▸ plays_some D (fun _ => passes ..) one many good any has sub)).mono ?_)
    rintro r ⟨sh, view, did⟩
    refine sure_serve_bind.2 ((real_falls few sh).mono fun r' ⟨f, _⟩ => (sure_breaker ..).mono ?_)
    rintro _ ⟨e, e'⟩; rw [e, e']
    refine sure_forged unsigned_down (h _ view _ (f.shape sh) fun j m => ?_)
    have up {e} (m : e ∈ (downLog (prfOf g) r.2.log).events) : e ∈ (downLog (prfOf g) r'.2.log).events := by
      simp only [downLog, f.events, List.map_append]; exact List.mem_append_right _ m
    obtain ⟨i, e, n, ⟨_, _, s⟩, _, _, _, u, u'⟩ := did j m
    exact ⟨i, e, n, ⟨_, _, up s⟩, _, _, _, up u, u'⟩
  have signed (g : (z : Query) → z.Ans) (D : Dealt) {l C : Finset Party} (sub : l ⊆ t.signers) (all : t.signers ⊆ l ∪ C) (rid view)
      (w : Graupel.Control.Conf (keyed F (prfOf g)) T N) (sh : Shape D.table C 896 (Asked T N D.table.pk t rid I msg l) w.log)
      (did : ∀ j ∈ l, w.log.Released view j (request T N D.table.pk t rid I msg)) :
      Sure (oraOf g) ((Graupel.model _ T N).unreleased 4 (forged T N (oraOf g) D.table.pk msg) w) Not := by
    refine sure_map.2 (sure_all _ fun _ u => u.2 view _ .first ⟨request T N D.table.pk t rid I msg, ⟨rfl, rfl⟩,
      many.trans (card_le_card fun i n => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, good i n⟩,
        (mem_union.1 (all n)).imp (did i) fun c => (honest_iff sh ..).not.2 (not_not.2 c)⟩),
      fun i n h => did i ((mem_union.1 (all n)).resolve_right ((honest_iff sh ..).1 h)), fun _ c _ ⟨_, i, e, _, s, _⟩ => ⟨?_, nofun⟩⟩)
    rcases sh.started _ _ _ s with ⟨-, u⟩ | ⟨m, -⟩
    exacts [(nomatch u), e ▸ sub m]
  refine ⟨chance_zero _ fun g => sure_game fun D _ => run g D (C := ∅) Subset.rfl one (signed g D Subset.rfl subset_union_left), fun j m =>
    ⟨chance_one _ fun g => sure_game fun D opens => run g D (C := ∅) (erase_subset ..) one fun rid _ w sh _ => ?_, fun two =>
      chance_zero _ fun g => sure_game fun D _ => run g D (C := {j}) (erase_subset ..) two (signed g D (erase_subset ..) fun i n => by
        by_cases e : i = j <;> simp [e, n])⟩⟩
  refine sure_wins sh one opens (by rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u) ?_
  rintro _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u
  exact ⟨j, m, notMem_empty j, fun _ u => u.elim (fun u => by cases u.2) fun u => notMem_erase _ _ u.1⟩
end Graupel.Adaptive.Control
