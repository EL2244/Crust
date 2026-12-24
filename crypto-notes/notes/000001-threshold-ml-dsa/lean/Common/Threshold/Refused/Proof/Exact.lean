import Common.Threshold.Refused.Proof.Counts
import Common.Threshold.Refused.Proof.Logs
/-! # The sieve plays the game exactly -/
noncomputable section
namespace Common.Threshold.Refused.Proof
open Classical Function Common Common.Threshold
section
variable {Q Q' α β σ σ' : Type} {R : Q → Type} {R' : Q' → Type}
/-- Two hosts give the same answers and keep a relation between their states. -/
def InStep (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (h' : (x : Q) → σ' → Prog Q' R' (R x × σ')) (β : Type)
    (I : σ → σ' → Prop) : Prop := ∀ x s s' (κ : R x × σ → Prog Q' R' β) (κ' : R x × σ' → Prog Q' R' β), I s s' →
  (∀ r t t', I t t' → (κ (r, t)).Same (κ' (r, t'))) → (h x s >>= κ).Same (h' x s' >>= κ')
theorem InStep.serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → σ' → Prog Q' R' (R x × σ')} {I}
    (e : InStep h h' β I) (p : Prog Q R α) {s s'} (i : I s s') {φ : α × σ → Prog Q' R' β} {φ' : α × σ' → Prog Q' R' β}
    (u : ∀ a t t', I t t' → (φ (a, t)).Same (φ' (a, t'))) : (p.serve h s >>= φ).Same (p.serve h' s' >>= φ') := by
  induction p using Prog.induction_do generalizing s s' with
  | hp a => exact u a s s' i
  | hs γ l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
    exact .right _ fun b => ih b i
  | hc x k ih =>
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc]
    exact e x s s' _ _ i fun r t t' j => ih r j
/-- The program can return a. -/
def Yields (p : Prog Q R α) (a : α) : Prop := ¬ Leaves (· ≠ a) p
theorem leaves_yields (p : Prog Q R α) : Leaves (Yields p) p := by
  induction p with
  | ret a => exact fun h => h rfl
  | draw q k ih => exact fun b => (ih b).mono fun a h u => h (u b)
  | ask x k ih => exact fun b => (ih b).mono fun a h u => h (u b)
/-- Continuations that agree on the results that the program can return. -/
theorem same_leaves {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) {f f' : α → Prog Q R β} (e : ∀ a, P a → (f a).Same (f' a)) :
    (p >>= f).Same (p >>= f') := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact Prog.Same.right (sample q) fun b => ih b (h b)
  | ask x k ih => exact Prog.Same.right (call x) fun b => ih b (h b)
end

variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S} {R : Refusal S} {C : Finset τ.Id}
theorem attains_start : Leaves (fun d => M.Attains C ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩) S.setup :=
  (leaves_yields S.setup).mono fun d y => ⟨fun _ => pure (), fun u => y ((leaves_of_bind u).mono fun _ a e => a (by rw [e]))⟩
theorem attains_move (x g) (h : M.Attains C g) : Leaves (fun r => M.Attains C r.2) (M.answer x g) := by
  obtain ⟨A, h⟩ := h
  refine (leaves_yields _).mono fun r y => ⟨fun v => A v >>= fun _ => (fun _ => ()) <$> call x, fun u => h ?_⟩
  refine Leaves.bind (leaves_of_bind u) fun d a => ?_
  simp only [serve_seq, serve_map, serve_call] at a
  refine (leaves_of_bind a).mono fun t b e => y ?_
  rw [e] at b
  exact (leaves_of_bind b).mono fun r' c e' => c (congrArg Prod.snd e')
/-- The step of Model.answer, through Config.step. -/
theorem answer_step (g : Config S) (i run x) : M.answer (.step i run x) g =
    if ¬ g.log.Corrupt i ∧ M.allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t) then
      sample S.coins >>= fun c => g.step i run x c >>= fun r =>
        pure (some r.1.1, ⟨g.log.add (.step i run x r.1.1.1 r.1.1.2), update g.state i r.1.2, r.2⟩)
    else pure (none, g) := rfl
variable (M R C) in
/-- The game that the adversary plays, beside the sieve's log and the game below it. -/
def Tied (g : Config S) (u : Log S × Config S) : Prop :=
  M.Attains C g ∧ u = (g.log, { g with log := g.log.heeded R.no })
variable (M R) in
/-- The sieve over the game, as one host. -/
def joined (x : Move S) (u : Log S × Config S) : Prog O RO (x.Reply × Log S × Config S) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (host M R x u.1).serve M.answer u.2
theorem inStep (ok : M.Foretold R C) : InStep M.answer (joined M R) β (Tied M R C) := by
  rintro x g _ κ κ' ⟨h, rfl⟩ u
  have now := ok g h
  have next := attains_move x g h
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
    · rw [serve_map, serve_call, bind_map_left, bind_map_left, answer_step, if_pos ⟨by rw [corrupt_heeded]; exact c.1,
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
        if_pos ⟨now.corruptible _ c.1, by rw [corrupt_heeded]; exact c.2⟩]
      refine u _ _ _ ⟨next, ?_⟩
      rw [heeded_add, if_neg (show ¬ (Event.corrupt i).Refused R.no from id)]
    · exact u none _ _ ⟨h, rfl⟩
  · rw [serve_map, serve_call, bind_map_left, bind_map_left, Model.answer, Model.answer]
    rw [Model.answer] at next
    simp only [corrupt_heeded]
    split_ifs at next ⊢ with c
    · rw [bind_map_left, bind_map_left]
      exact same_leaves (leaves_of_bind next) fun r a => u _ _ _ ⟨a, rfl⟩
    · exact u none _ _ ⟨h, rfl⟩
theorem oneMove : OneMove := fun τ O α RO S M R C g x now => by
  show ((host M R x g.log).serve M.answer _).Same ((fun r => ((r.1, r.2.log), { r.2 with log := r.2.log.heeded R.no })) <$> M.answer x g)
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩ <;> simp only [host, Model.sieve]
  · exact .refl _
  · rw [answer_step]
    split_ifs with c t
    · obtain ⟨a, b, d, rfl⟩ : ∃ a b d, x = .inl (.reshare a b d) := by
        rcases x with (_ | _ | _ | _ | _) | _
        all_goals first | exact ⟨_, _, _, rfl⟩ | exact t.elim
      simp only [now.refuses i run a b d _ c.1 t, pure_bind, update_eq_self, _root_.map_bind, map_pure]
      refine .trans (.of_eq ?_) (Prog.Same.sample_const _ _).symm
      simp only [heeded_add, Event.Refused, and_self, if_true]; rfl
    · rw [serve_map, serve_call, answer_step, if_pos ⟨by rw [corrupt_heeded]; exact c.1,
        now.allows _ _ _ c.2.1, fun l t s => c.2.2 l t (started_of_heeded s)⟩]
      simp only [_root_.map_bind, map_pure]
      refine .right _ fun v => ?_
      have e : Config.step { g with log := g.log.heeded R.no } i run x v = g.step i run x v := by
        simp only [Config.step, corrupt_heeded]
      have no : Leaves (fun r => ¬ (Event.step i run x r.1.1.1 r.1.1.2).Refused R.no) (g.step i run x v) := by
        rcases x with (_ | ⟨a, b, d⟩ | _ | _ | _) | _
        case inl.reshare => exact (now.accepts i run a b d v c.1 t).mono fun r n e => n (Prod.ext e.1 e.2)
        all_goals exact Leaves.of_forall (fun _ => id) _
      rw [e]
      refine same_leaves no fun r n => .of_eq ?_
      simp only [heeded_add, if_neg n, Option.elim]
    · exact .refl _
  · rw [Model.answer]
    split_ifs with c
    · rw [serve_map, serve_call, Model.answer, if_pos ⟨now.corruptible _ c.1, by rw [corrupt_heeded]; exact c.2⟩]
      refine .of_eq ?_
      simp only [map_pure]
      rw [heeded_add, if_neg (show ¬ (Event.corrupt i).Refused R.no from id)]
    · exact .refl _
  · rw [serve_map, serve_call, Model.answer, Model.answer]
    simp only [corrupt_heeded]
    split_ifs with c
    · simp only [Functor.map_map]; exact .refl _
    · exact .refl _
theorem heeded_start (pub : τ.Pub) (l : List τ.Id) (no) : (⟨pub, l.map .corrupt⟩ : Log S).heeded no = ⟨pub, l.map .corrupt⟩ :=
  congrArg (Log.mk pub) (List.filter_eq_self.2 fun e m => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
    exact decide_eq_true id)
theorem exact : Exact := fun τ O α RO S M R C ok E win A => by
  refine Prog.Same.pr ?_ E
  unfold Model.game Model.play
  simp only [LawfulMonad.bind_assoc]
  refine same_leaves (attains_start (M := M) (C := C)) fun d h => ?_
  rw [run_eq, serve_map, serve_serve_pair, bind_map_left, bind_map_left]
  refine (inStep ok).serve _ ⟨h, ?_⟩ fun a g _ ⟨_, e⟩ => e ▸ .refl _
  rw [heeded_start]
end Common.Threshold.Refused.Proof
