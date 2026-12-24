import Common.Channels.Quantum.Proof.CoreFix
import Common.Channels.Proof.GlueIdeal
/-! # The game over the board at fixed functions is the program around the ideal host -/
noncomputable section
namespace Common.Channels.Fixed
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {O α β : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ} (g : Whole Γ)
  {bad : τ.Id → Prop} {i : τ.Id}

theorem hear_phaseX (e : Γ.Proof) (s : Sim Γ) {b b' : Board ρ} (l : b.Like b') (t : Tied s.loc b) (so : b.Sound) :
    Cp (fun r r' => r.1 = r'.1 ∧ Ready bad i (verdict bad r.2 e r.1.1) e r'.2 ∧ r.2.Like r'.2 ∧ r.2.offer i = r'.2.offer i ∧
        r.2.leave i = r'.2.leave i ∧ r'.2.heads = b'.heads ∧ Tied r.1.2.loc r.2 ∧ r.2.Sound ∧
        (r.1.1 → ∀ a ∈ e.releases, (r.1.2.loc i).got a = none))
      (lawWith (lookH bad) (hearX g bad i e s) b) (lawWith (lookH bad) (hearX g bad i e s) b') := by
  rw [hearX, lawWith_seq, lawWith_seq]
  refine ((run_phase s i _ b b').left (lawWith_leaves (leaves_run bad s _ (leaves_hear i (s.loc i) e)) b)).bind ?_
  rintro ⟨⟨⟨ok, lo⟩, s'⟩, b⟩ ⟨_, b'⟩ ⟨⟨rfl, e1, e2⟩, ⟨h1, h2, h3, h4⟩, h5⟩
  dsimp only at h1 h2 h3 h4 h5 e1 e2
  subst e1 e2
  show Cp _ (PMF.bind (PMF.pure _) _) (PMF.bind (PMF.pure _) _)
  rw [PMF.pure_bind, PMF.pure_bind]
  have so' : Board.Sound _ := fun a j => l.2.2.1 ▸ l.2.1 ▸ l.2.2.2 ▸ so a j
  refine Coupled.pure ⟨rfl, ⟨so', fun a => ?_, fun v a ha => ?_, fun a => ?_, fun a a' => ?_⟩, l, ?_, ?_, rfl, ?_, so, fun v a ha => ?_⟩
  · simp only [Board.look, update_self, verdict]
    cases e <;> by_cases ok <;> simp [*, offerX, Proof.releases, Proof.passes, Prod.ext_iff]
  · have := h4 v.1 a ha
    exact ⟨l.2.1 ▸ ((t i).1 a).1 this.1, l.2.2.1 ▸ (t i).2.1 a this.2⟩
  · have p (x y x' y') : Board.Passes bad { b' with offer := x, leave := y } a ↔ Board.Passes bad { b with offer := x', leave := y' } a :=
      l.passes.symm
    simp only [Board.look, update_self, verdict]
    refine ⟨fun ⟨c, d⟩ => ?_, fun ⟨⟨c, d⟩, f⟩ => ⟨by rw [if_pos c, f], (p _ _ _ _).2 (d a f)⟩⟩
    split_ifs at c with k
    exact ⟨⟨k, fun a' f => by obtain rfl : a = a' := Option.some.inj (c.symm.trans f); exact (p _ _ _ _).1 d⟩, c⟩
  · simp only [Board.look, update_self]
    cases e <;> by_cases ok <;> simp [*, offerX, Proof.passes]
  · simp only [Board.look, update_self]
  · simp only [Board.look, update_self]
  · show Tied (update s'.loc i lo) _
    rw [h5]; exact (t.set ⟨h1, h2, h3⟩).like ⟨rfl, rfl, rfl⟩
  · show (update s'.loc i lo i).got a = none
    rw [update_self, h2]; exact (h4 v a ha).2
variable {P : Protocol τ O RO ρ} (M : Model P.onBoard) (E : Env O RO)
theorem law_noHear {p : Around O RO Γ β} (hp : Only (isHear · = false) p) (s : E.σ × IdealSt Γ) :
    lawWith (beside E (idealX g bad)) p s = lawWith (beside E (idealCore bad)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b (hp b) s)
  | ask x k ih =>
    have : beside E (idealX g bad) x s = beside E (idealCore bad) x s := by
      rcases x with x | _ | _ | _
      · rfl
      · exact nomatch hp.1
      · rfl
      · rfl
    rw [lawWith, lawWith, this]
    exact congrArg _ (funext fun r => ih r.1 (hp.2 r.1) r.2)
theorem emit_phaseX (hi : ¬ bad i) (n : ℕ) (e : Γ.Proof) (u : E.σ) (bR : Board ρ) :
    ∀ (t : List (Act ρ ρ.V ρ.D)) (s : IdealSt Γ), Fine (s.cur i) e (s.sim.loc i) t → Tied s.sim.loc s.board → s.board.Sound →
      (s.board.acts bad i t).Like bR →
      Cp (fun r r' => r.1 = r'.1.1 ∧ r.2.1 = u ∧ r.2.2.sim = r'.1.2 ∧ r'.2 = bR ∧ r.2.2.board.Like bR ∧
          Tied r.2.2.sim.loc r.2.2.board ∧ r.2.2.board.Sound)
        (lawWith (beside E (idealX g bad)) (t.mapM fun a => (.ask (.inr (.emit i n a)) .ret : Around O RO Γ Γ.Msg)) (u, s))
        (lawWith (lookH bad) (emitAll (Sim.emit bad i n e) (t.map (Act.head ρ)) s.sim) bR) := fun t s h1 h2 h3 h4 => by
  rw [law_noHear g E (only_mapM (fun _ => by exact ⟨rfl, fun _ => trivial⟩) t)]
  exact emit_phase E hi n e u bR t s h1 h2 h3 h4
theorem step_phaseX (hi : ¬ bad i) {v : Prop} {e : Γ.Proof} {b : Board ρ} (r : Ready bad i v e b) (hb : b.heads = [])
    (p : Prog ((O ⊕ P.Ask) ⊕ Act ρ ρ.V ρ.D) (Two (Two RO P.Ans) (Act.Ans ρ)) β) (z : P.Shared) (u : E.σ) (s : IdealSt Γ) :
    Cp (fun x y => x.1.1 = y.1.1 ∧ x.2 = (y.2, s) ∧ x.1.2.2 = y.1.2.1 ∧ y.1.2.2 = b.acts bad i x.1.2.1 ∧
        Listed' bad i v e b x.1.2.1)
      (lawWith (beside E (idealX g bad)) (p.serve (inner bad P i v e) ([], z)) (u, s))
      (lawWith E.answer ((p.via P.route).serve (P.onBoard.link bad i) (z, b)) u) := by
  rw [law_noHear g E (Only.serve (fun y t => ?_) p _)]
  · exact step_phase E hi r hb p z u s
  rcases y with (y | y) | y
  · exact ⟨rfl, fun _ => trivial⟩
  · exact (Only.via (fun _ _ => by exact ⟨rfl, fun _ => trivial⟩) (Only.all _)).map _
  · trivial
theorem step_moveX {m : ℕ} (hm : ∀ i k x c s, (P.step i k x c s).Calls Sum.isRight m) (i n x) (o : Outer P) (u : E.σ) (s : IdealSt Γ) (b : Board ρ)
    (f : Fit E bad (o, u, s) (s.sim, ⟨o.log, o.state, o.shared, b⟩, u)) :
    Cp (fun r r' => r.1.1 = r'.1.1 ∧ Fit E bad (r.1.2, r.2) (r'.1.2, r'.2))
      (lawWith (beside E (idealX g bad)) (outer bad M (.step i n x) o) (u, s))
      (lawWith (under E.answer M.answer) (answerX g bad m (.step i n x) s.sim) (⟨o.log, o.state, o.shared, b⟩, u)) := by
  have hc : o.log.Corrupt = bad := f.corrupt
  have left : (x.map id (·.1)).isLeft = x.isLeft := by cases x <;> rfl
  simp only [outer, answerX, lawWith_seq, law_looking M E _ ⟨o.log, o.state, o.shared, b⟩ u hc, PMF.bind_map, comp_def, ask_law]
  split_ifs with go
  · have hi := go.1
    simp only [lawWith_seq, lawWith_sample, PMF.bind_map, comp_def, ask_law]
    rw [PMF.bind_comm, beside, idealX, if_neg hi, law_onBoard, PMF.map_comp, PMF.bind_map]
    refine (hear_phaseX g _ s.sim f.like f.tied f.sound).bind ?_
    rintro ⟨⟨ok, s'⟩, b1⟩ ⟨_, b2⟩ ⟨rfl, rd, lk, ho, hl, hh, td, so, gt⟩
    dsimp only at rd lk ho hl hh td so gt
    simp only [comp_def, under, Model.answer, hc, left, if_pos go, lawWith_seq, lawWith_sample, PMF.bind_map, PMF.map_bind,
      PMF.bind_bind]
    refine Cp.same _ fun c => ((step_phaseX g E hi rd (hh.trans f.heads) _ _ u _).left
      (lawWith_leaves (inner_length _ i _ _ (hm ..) _) _)).bind ?_
    rintro ⟨⟨⟨y, st⟩, t, z⟩, w⟩ ⟨⟨y', z', b3⟩, u'⟩ ⟨⟨e1, e2, e3, e4, ls⟩, len⟩
    dsimp only at ls e1 e2 e3 e4 len
    subst e1 e2 e3 e4
    obtain ⟨out, notes⟩ := y
    have pu {Q σ γ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (a : γ) (s : σ) :
      lawWith h (pure a) s = PMF.pure (a, s) := rfl
    simp only [pu, PMF.pure_bind, lawWith_seq]
    rw [law_looking M E (bad := bad) _ _ u' ((corrupt_add ..).trans hc), PMF.bind_map, lawWith_seq, look, ask_law, lookH,
      PMF.pure_bind]
    simp only [Board.look, ls.heads]
    rw [List.take_of_length_le (by simpa using len)]
    refine (emit_phaseX g E hi n _ u' _ t _ ⟨fun a k => ?_, fun a k => ?_, ls.once⟩ td so (lk.acts t ho hl)).bind ?_
    · have := ls.release a k
      exact ⟨by simp only [update_self, if_pos this.1], this.2.1, gt this.1.1 a this.2.1⟩
    · have := ls.passes a k
      exact ⟨by simp only [update_self, if_pos this.1], this.2⟩
    · rintro ⟨ms, _, s''⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, rfl, rfl, rfl, k1, k2, k3⟩
      exact Coupled.pure ⟨rfl, rfl, rfl, by dsimp only; congr!, rfl, rfl, k1, rfl, k2, k3, (corrupt_add ..).trans hc⟩
  · refine Cp.drop _ fun r hr => ?_
    have k := look_keeps f.heads _ r hr
    simp only [under, Model.answer, hc, left, if_neg go]
    show Cp _ (PMF.pure _) (PMF.bind (PMF.map _ (PMF.pure _)) _)
    rw [PMF.pure_map, PMF.pure_bind]
    exact Coupled.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, f.like.trans k.1, k.2, f.tied, f.sound, hc⟩
theorem moveX {m : ℕ} (hm : ∀ i k x c s, (P.step i k x c s).Calls Sum.isRight m) (x : Move (Real P Γ)) (l : Outer P × E.σ × IdealSt Γ) (r : Sim Γ × Config P.onBoard × E.σ) (f : Fit E bad l r) :
    Cp (fun a a' => a.1 = a'.1 ∧ Fit E bad a.2 a'.2) (under (beside E (idealX g bad)) (outer bad M) x l)
      (under (under E.answer M.answer) (answerX g bad m) x r) := by
  obtain ⟨o, u, s⟩ := l
  obtain ⟨_, ⟨_, _, _, b⟩, _⟩ := r
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := id f
  have hc : o.log.Corrupt = bad := f.corrupt
  refine Coupled.map ?_
  rcases x with x | ⟨i, n, x⟩ | i | ⟨c, y | y⟩
  · show Cp _ (PMF.bind (PMF.map _ _) _) (PMF.bind (PMF.map _ (lawWith _ (_ <$> call x) _)) _)
    rw [lawWith_map, lawWith_call, PMF.map_comp, PMF.bind_map, PMF.bind_map]
    exact Cp.same _ fun r => Coupled.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, f.like, f.heads, f.tied, f.sound, hc⟩
  · exact step_moveX g M E hm i n x o u s b f
  · exact Coupled.pure ⟨rfl, f⟩
  · simp only [outer, answerX, Sim.answer, lawWith, under, Model.answer, hc]
    split_ifs
    · rw [lawWith_map, law_lift, lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.bind_map,
        ← PMF.bind_pure_comp]
      exact Cp.same _ fun r => Coupled.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, f.like, f.heads, f.tied, f.sound, hc⟩
    · show Cp _ (PMF.pure _) (PMF.bind (PMF.map _ (PMF.pure _)) _)
      rw [PMF.pure_map, PMF.pure_bind]
      exact Coupled.pure ⟨rfl, f⟩
  · simp only [outer, answerX, Sim.answer]
    split_ifs with k
    · show Cp _ (PMF.bind (beside _ _ _ _) _) _
      rw [beside, show idealX g bad (.prim c y) s = idealCore bad (.prim c y) s from rfl, idealCore, if_pos k, law_onBoard, lawWith_map, law_looking M E _ _ u hc, PMF.map_comp, PMF.map_comp,
        PMF.bind_map, ← PMF.bind_pure_comp]
      refine ((run_phase s.sim c _ s.board b).left (lawWith_leaves (leaves_run bad s.sim c (leaves_true _)) _)).bind ?_
      rintro ⟨⟨a, s'⟩, _⟩ ⟨_, _⟩ ⟨⟨rfl, rfl, rfl⟩, -, e⟩
      exact Coupled.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, f.like, f.heads, (show s'.loc = _ from e) ▸ f.tied, f.sound, hc⟩
    · exact Coupled.pure ⟨rfl, f⟩

/-- The simulator at fixed functions. -/
def simX (b : ℕ) (A : Adversary (Real P Γ) α) : Adversary P.onBoard α := fun w =>
  Prod.fst <$> (A (w.1, fun i => (w.2 i).map (·, .init Γ))).serve (answerX g (fun i => (w.2 i).isSome) b)
    (toSim g (.init fun i => (w.2 i).isSome))
theorem glueX (C : Finset τ.Id) (win : LogGoal P α) (A : Adversary (Real P Γ) α) (m : ℕ)
    (hm : ∀ i k x c s, (P.step i k x c s).Calls Sum.isRight m) (u : E.σ) :
    mean (lawWith (beside E (idealX g (· ∈ C))) (around M C win A) (u, initX g (· ∈ C))) (fun r => ind r.1) ≤
      mean (lawWith E.answer (M.game C win.onBoard (simX g m A)) u) fun r => ind r.1 := by
  simp only [around, Model.game, Model.play, bind_assoc, mean_lawWith_seq, law_lift, mean_map, mean_lawWith_map]
  refine mean_mono _ fun ⟨⟨pub, state, shared⟩, u'⟩ _ => ?_
  have bd : (fun i => (if i ∈ C then some (state i) else none).isSome = true) = (· ∈ C) := funext fun i => by
    split_ifs <;> simp [*]
  have ar : (fun i => (if i ∈ C then some (state i) else none).map (·, Local.init Γ)) =
      fun i => if i ∈ C then some (state i, Local.init Γ) else none := funext fun i => by split_ifs <;> rfl
  simp only [simX, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_pure, bd, ar]
  refine (Cp.run (G := fun _ => True) (I := Fit E (· ∈ C)) (fun x l r _ f => moveX g M E hm x l r f) (Only.all _) ?_ _ _
    (fun _ => mean_le_one _ fun _ => ind_le_one _) fun a a' k => ?_).trans_eq (by rw [one_mul, add_zero])
  · refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, fun j => ⟨fun _ => Iff.rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩,
      fun _ _ => ⟨nofun, nofun⟩, funext fun j => by simp [Log.Corrupt]⟩
  · obtain ⟨a, o, u, s⟩ := a
    have e1 : u = _ := k.2.env
    have e2 : o.log = _ := k.2.log
    rw [LogGoal.onBoard, law_lift, mean_map, ← k.1, ← e1, ← e2]
end Common.Channels.Fixed
