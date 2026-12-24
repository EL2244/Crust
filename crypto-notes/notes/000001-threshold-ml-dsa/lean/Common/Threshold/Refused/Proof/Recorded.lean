import Common.Threshold.Refused.Proof.Exact
/-! # The sieve from any first state, and in a game that keeps a record beside the log -/
noncomputable section
namespace Common.Threshold.Refused.Proof
open Classical Function Common Common.Threshold
variable {τ : Types} {O α β L : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S} {R : Refusal S} {C : Finset τ.Id}
  {I : Config S → Prop}
/-- The sieve over the game is in step with the game, under a property of states that each answer keeps. -/
theorem inStepOn (keep : ∀ x g, I g → Leaves (fun r => I r.2) (M.answer x g)) (fore : ∀ g, I g → M.ForetoldAt R g) :
    InStep M.answer (joined M R) β fun g u => I g ∧ u = (g.log, { g with log := g.log.heeded R.no }) := by
  rintro x g _ κ κ' ⟨h, rfl⟩ u
  have now := fore g h
  have next := keep x g h
  unfold joined
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩ <;> simp only [host, Model.sieve]
  · exact .right (call z) fun r => u r _ _ ⟨h, rfl⟩
  · rw [answer_step] at next ⊢
    split_ifs at next ⊢ with c t
    · obtain ⟨a, b, d, rfl⟩ : ∃ a b d, x = .inl (.reshare a b d) := by
        rcases x with (_ | _ | _ | _ | _) | _
        all_goals first | exact ⟨_, _, _, rfl⟩ | exact t.elim
      simp only [now.refuses i run a b d _ c.1 t, pure_bind, update_eq_self, LawfulMonad.bind_assoc] at next ⊢
      refine (Prog.Same.sample_const _ _).trans (u _ _ _ ⟨next S.coins.support_nonempty.some, ?_⟩)
      simp only [heeded_add, Event.Refused, and_self, if_true]
    · rw [serve_map, serve_call, bind_map_left, bind_map_left, answer_step, if_pos ⟨by simpa only [corrupt_heeded] using c.1,
        now.allows _ _ _ c.2.1, fun l t s => c.2.2 l t (started_of_heeded s)⟩]
      simp only [LawfulMonad.bind_assoc, pure_bind]
      refine same_leaves (leaves_of_bind next) fun v next => ?_
      have e : Config.step { g with log := g.log.heeded R.no } i run x v = g.step i run x v := by
        simp only [Config.step, corrupt_heeded]
      have no : Leaves (fun r => ¬ (Event.step i run x r.1.1.1 r.1.1.2).Refused R.no) (g.step i run x v) := by
        rcases x with (_ | ⟨a, b, d⟩ | _ | _ | _) | _
        case inl.reshare => exact (now.accepts i run a b d v c.1 t).mono fun r n e => n (Prod.ext e.1 e.2)
        all_goals exact Leaves.of_forall (fun _ => id) _
      rw [e]
      refine same_leaves ((leaves_of_bind next).and no) fun r ⟨a, n⟩ => u _ _ _ ⟨a, ?_⟩
      simp only [heeded_add, if_neg n, Option.elim]
    · exact u none _ _ ⟨h, rfl⟩
  · rw [Model.answer] at next ⊢
    split_ifs at next ⊢ with c
    · rw [serve_map, serve_call, bind_map_left, bind_map_left, Model.answer,
        if_pos ⟨now.corruptible _ c.1, by simpa only [corrupt_heeded] using c.2⟩]
      refine u _ _ _ ⟨next, ?_⟩
      rw [heeded_add, if_neg (show ¬ Event.Refused R.no (.corrupt i) from id)]
    · exact u none _ _ ⟨h, rfl⟩
  · rw [serve_map, serve_call, bind_map_left, bind_map_left, Model.answer, Model.answer]
    rw [Model.answer] at next
    simp only [corrupt_heeded]
    split_ifs at next ⊢ with c
    · rw [bind_map_left, bind_map_left]
      exact same_leaves (leaves_of_bind next) fun r a => u _ _ _ ⟨a, rfl⟩
    · exact u none _ _ ⟨h, rfl⟩
/-- The game's answer to a move, with the entries that ent adds to the record. -/
def noted (M : Model S) (ent : Config S → (x : Move S) → x.Reply → List L) (x : Move S) (g : Config S × List L) :
    Prog O RO (x.Reply × Config S × List L) := (fun r => (r.1, r.2, ent g.1 x r.1 ++ g.2)) <$> M.answer x g.1
/-- The entries do not read the log, and neither a move that the game refuses nor a command to reshare adds one. -/
structure Quiet (ent : Config S → (x : Move S) → x.Reply → List L) : Prop where
  log : ∀ g w x r, ent { g with log := w } x r = ent g x r
  step : ∀ g i run x, ent g (.step i run x) none = []
  corrupt : ∀ g i, ent g (.corrupt i) none = []
  reshare : ∀ g i run h new aux r, ent g (.step i run (.inl (.reshare h new aux))) r = []
variable {ent : Config S → (x : Move S) → x.Reply → List L}
theorem host_noted (q : Quiet ent) (x w g l) : (host M R x w).serve (noted M ent) (g, l) =
    (fun r => (r.1, r.2, ent g x r.1.1 ++ l)) <$> (host M R x w).serve M.answer g := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩ <;> simp only [host, Model.sieve]
  · simp only [serve_map, serve_call, noted, Functor.map_map]
  · split_ifs with c t
    · obtain ⟨a, b, d, rfl⟩ : ∃ a b d, x = .inl (.reshare a b d) := by
        rcases x with (_ | _ | _ | _ | _) | _
        all_goals first | exact ⟨_, _, _, rfl⟩ | exact t.elim
      simp only [serve_pure, map_pure, q.reshare, List.nil_append]
    · simp only [serve_map, serve_call, noted, Functor.map_map]
    · simp only [serve_pure, map_pure, q.step, List.nil_append]
  · split_ifs
    · simp only [serve_map, serve_call, noted, Functor.map_map]
    · simp only [serve_pure, map_pure, q.corrupt, List.nil_append]
  · simp only [serve_map, serve_call, noted, Functor.map_map]
/-- From any state under such a property, what follows the play reads the same values in both games. -/
theorem recordedOn (keep : ∀ x g, I g → Leaves (fun r => I r.2) (M.answer x g)) (fore : ∀ g, I g → M.ForetoldAt R g)
    (q : Quiet ent) (p : Prog (Move S) Move.Reply α) {g} (h : I g) (l) (κ : α → Config S → List L → Prog O RO β) : Prog.Same
    (p.serve (noted M ent) (g, l) >>= fun r => κ r.1 { r.2.1 with log := r.2.1.log.heeded R.no } r.2.2)
    ((p.serve (host M R) g.log).serve (noted M ent) ({ g with log := g.log.heeded R.no }, l) >>= fun r =>
      κ r.1.1 r.2.1 r.2.2) := by
  rw [serve_serve_pair, bind_map_left]
  refine InStep.serve (I := fun s u => (I s.1 ∧ (u.1, u.2.1) = (s.1.log, { s.1 with log := s.1.log.heeded R.no })) ∧ s.2 = u.2.2)
    (fun x s ⟨w, g, l⟩ κ κ' ⟨t, e⟩ u => ?_) _ ⟨⟨h, rfl⟩, rfl⟩ fun a s ⟨w, g, l⟩ ⟨t, e⟩ => .of_eq ?_
  · dsimp only at t e ⊢
    rw [e, show g = _ from (Prod.ext_iff.1 t.2).2]
  · dsimp only at t e ⊢
    rw [host_noted q, noted, bind_map_left, bind_map_left, bind_map_left]
    have eg : ent g = ent s.1 := by
      funext x r
      rw [show g = _ from (Prod.ext_iff.1 t.2).2]
      exact q.log ..
    have := inStepOn keep fore x s.1 (w, g) (fun r => κ (r.1, r.2, ent s.1 x r.1 ++ s.2))
      (fun r => κ' (r.1, r.2.1, r.2.2, ent g x r.1 ++ l)) t fun r _ _ tied => u r _ _ ⟨tied, by rw [e, eg]⟩
    rwa [joined, bind_map_left] at this
/-- From a first state under such a property, the stricter goal has the verdict of the goal behind the sieve. -/
theorem recorded (keep : ∀ x g, I g → Leaves (fun r => I r.2) (M.answer x g)) (fore : ∀ g, I g → M.ForetoldAt R g)
    (q : Quiet ent) (win : List L → Goal S α) (A : Adversary S α) (y state shared)
    (h : I ⟨⟨y.1, C.toList.map .corrupt⟩, state, shared⟩) : Prog.Same
    ((A y).serve (noted M ent) (⟨⟨y.1, C.toList.map .corrupt⟩, state, shared⟩, []) >>= fun r =>
      (win r.2.2).heeded R.no r.1 r.2.1)
    (((M.sieve R C).run A y).serve (noted M ent) (⟨⟨y.1, C.toList.map .corrupt⟩, state, shared⟩, []) >>= fun r =>
      win r.2.2 r.1 r.2.1) := by
  have := recordedOn keep fore q (A y) h [] fun a g l => win l a g
  rw [run_eq, serve_map, bind_map_left]
  simp only [heeded_start] at this
  exact this
/-- The same for the whole play, under the condition of the claims. -/
theorem recorded_play (ok : M.Foretold R C) (q : Quiet ent) (win : List L → Goal S α) (A : Adversary S α) : Prog.Same
    ((S.setup >>= fun d => (A (d.1, fun i => if i ∈ C then some (d.2.1 i) else none)).serve (noted M ent)
      (⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩, [])) >>= fun r => (win r.2.2).heeded R.no r.1 r.2.1)
    ((S.setup >>= fun d => ((M.sieve R C).run A (d.1, fun i => if i ∈ C then some (d.2.1 i) else none)).serve (noted M ent)
      (⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩, [])) >>= fun r => win r.2.2 r.1 r.2.1) := by
  simp only [LawfulMonad.bind_assoc]
  exact same_leaves (attains_start (M := M) (C := C)) fun d h => recorded attains_move ok q win A (d.1, _) _ _ h
theorem serve_asks (p : Prog O RO α) (w) :
    (p.via fun z => call (Move.oracle (S := S) z)).serve (host M R) w = (·, w) <$> p.via fun z => call (Move.oracle z) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (R := Move.Reply) (Move.oracle (S := S) x)) (funext ih)
theorem forget_answer (ent : Config S → (x : Move S) → x.Reply → List L) (x g) :
    (fun r => (r.1, r.2.1)) <$> noted M ent x g = M.answer x g.1 := by
  rw [noted, Functor.map_map]
  exact id_map _
/-- Without its record, the play is that of the game. -/
theorem forget (ent : Config S → (x : Move S) → x.Reply → List L) (p : Prog (Move S) Move.Reply α) (g l) :
    (fun r => (r.1, r.2.1)) <$> p.serve (noted M ent) (g, l) = p.serve M.answer g := by
  induction p using Prog.induction_do generalizing g l with
  | hp a => rfl
  | hs γ v k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, noted, bind_map_left, _root_.map_bind, ih]
/-- A scheme that never reshares meets the condition in each state. -/
theorem foretoldAt_of_never {no} (never : S.NeverReshares no) (g : Config S)
    (allows : ∀ i run x, M.allows g.log i run x → M.allows (g.log.heeded no) i run x)
    (corruptible : ∀ i, M.corruptible g.log i → M.corruptible (g.log.heeded no) i) : M.ForetoldAt { no } g :=
  ⟨fun i run h new aux coins _ _ => by rw [Config.step, never]; rfl, fun _ _ _ _ _ _ _ n => (n trivial).elim, allows, corruptible⟩

/-! ## Tools for the rules of models, and for quantum adversaries -/
variable {w : Log S} {no : S.Out}
theorem sublist_add (e : Event S) : ((w.heeded no).add e).events.Sublist (w.add e).events := List.filter_sublist.cons_cons e
theorem started_add_sign {e i run r} : ((w.heeded no).add e).Started i run (.sign r) ↔ (w.add e).Started i run (.sign r) := by
  simp [Log.Started, Log.add, mem_heeded, Event.Refused]
theorem mem_message {i run x o n} : .step i run (.inr x) o n ∈ (w.heeded no).events ↔ .step i run (.inr x) o n ∈ w.events :=
  mem_heeded.trans (and_iff_left id)
theorem corrupt_add_step {i j run x o n} : (w.add (.step j run x o n)).Corrupt i ↔ w.Corrupt i := by simp [Log.Corrupt, Log.add]
theorem countP_add_le (f : Event S → Bool) (e : Event S) : ((w.heeded no).add e).events.countP f ≤ (w.add e).events.countP f :=
  (sublist_add e).countP_le
/-- The plain case, read on the log without refused commands alone. -/
theorem plain_play (never : S.NeverReshares no) (tol : ∀ c B, M.tolerates c B → B.card < c.T) (A : Adversary S α) :
    Leaves (fun r => let w := r.2.log.heeded no; ∀ strict h, (M.Protects w strict h ↔ w.Born h ∧ M.Fit w h) ∧
      ∀ h', M.Line w strict h h' ↔ h' = h) (M.play C A) :=
  ((plain _ _ _ _ _ M no C never).2 A).mono fun _ a strict h =>
    ⟨((a strict h).2 tol).trans (by rw [born_heeded, fit_heeded]), (a strict h).1⟩
theorem new_released {exact level f y} (n : M.New w (w.Released y) exact level f) :
    M.New (w.heeded no) ((w.heeded no).Released y) exact level f := by
  rw [released_heeded]; exact new_heeded n
theorem findSome_heeded {γ : Type} {f : Event S → Option γ} (u : ∀ e, e.Refused no → f e = none) :
    (w.heeded no).events.findSome? f = w.events.findSome? f := by
  obtain ⟨pub, l⟩ := w
  induction l with
  | nil => rfl
  | cons e l ih =>
    show (Log.heeded (Log.add ⟨pub, l⟩ e) no).events.findSome? f = _
    rw [heeded_add]
    split_ifs with r
    · rw [List.findSome?_cons, u e r]; exact ih
    · show List.findSome? f (e :: _) = _
      rw [List.findSome?_cons, List.findSome?_cons, ih]
theorem mapM_heeded {Q γ : Type} {V : Q → Type} {f : Event S → Prog Q V (List γ)} (u : ∀ e, e.Refused no → f e = pure []) :
    List.flatten <$> (w.heeded no).events.mapM f = List.flatten <$> w.events.mapM f := by
  obtain ⟨pub, l⟩ := w
  induction l with
  | nil => rfl
  | cons e l ih =>
    show List.flatten <$> (Log.heeded (Log.add ⟨pub, l⟩ e) no).events.mapM f = _
    have step (l : List (Event S)) : List.flatten <$> (e :: l).mapM f = f e >>= fun a => (a ++ ·) <$> List.flatten <$> l.mapM f := by
      simp only [List.mapM_cons, _root_.map_bind, map_pure, List.flatten_cons, Functor.map_map, bind_pure_comp]
    rw [heeded_add, step]
    split_ifs with r
    · rw [u e r, pure_bind, ih]
      exact (id_map _).symm
    · exact (step _).trans (by rw [ih])
theorem sum_add_le (f : Event S → ℕ) (e : Event S) : ((((w.heeded no).add e).events.map f).sum) ≤ ((w.add e).events.map f).sum :=
  ((sublist_add e).map f).sum_le_sum fun _ _ => Nat.zero_le _
variable {B : Quantum.Attacker (τ.Pub × (τ.Id → Option S.State)) (Move S) Move.Reply α} {j q d n : ℕ}
theorem inside_caps (u : B.Caps Move.isOracle j q d n) : (B.inside (M.sieve R C)).Caps Move.isOracle j q d n :=
  ((counts _ _ _ _ _ M R C).2 B j q d n u).1
theorem inside_alike (u : B.Caps Move.isOracle j q d n) (x) :
    Alike ((M.sieve R C).run B.shadow x) ((B.inside (M.sieve R C)).shadow x) := ((counts _ _ _ _ _ M R C).2 B j q d n u).2.1 x
theorem inside_leaves (u : B.Caps Move.isOracle j q d n) {P} (l : ∀ x, Leaves P (B.shadow x)) (x) :
    Leaves P ((B.inside (M.sieve R C)).shadow x) := ((counts _ _ _ _ _ M R C).2 B j q d n u).2.2 P l x
theorem inside_calls (u : B.Caps Move.isOracle j q d n) {kind m x} (c : Law.Calls kind (B.shadow x) m) :
    Law.Calls kind ((B.inside (M.sieve R C)).shadow x) m :=
  ((inside_alike u x).calls_iff m).1 (((counts _ _ _ _ _ M R C).1 _ x).1 kind m c)
theorem adv_inside (u : B.Caps Move.isOracle j q d n) (E win) :
    M.adv E C win ((M.sieve R C).run B.shadow) = M.adv E C win (B.inside (M.sieve R C)).shadow :=
  Prog.Same.pr (.left (.right _ fun _ => .serve (.of_alike (inside_alike u _)) _ _) _) _
theorem exact_inside (ok : M.Foretold R C) (u : B.Caps Move.isOracle j q d n) (E win) :
    M.adv E C (win.heeded R.no) B.shadow = M.adv E C win (B.inside (M.sieve R C)).shadow :=
  (exact _ _ _ _ _ M R C ok E win _).trans (adv_inside u E win)
theorem run_law {A : Adversary S α} {kind m x} (c : Law.Calls kind (A x) m) : Law.Calls kind ((M.sieve R C).run A x) m :=
  ((counts _ _ _ _ _ M R C).1 A x).1 kind m c
theorem run_leaves {A : Adversary S α} {P x} (c : Leaves P (A x)) : Leaves P ((M.sieve R C).run A x) :=
  ((counts _ _ _ _ _ M R C).1 A x).2.2 P c
end Common.Threshold.Refused.Proof
