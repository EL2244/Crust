import Common.Channels.Proof.GlueBudget
import Common.Channels.Proof.IdealStep
/-! # The game over the board with the simulator is the program around the ideal host -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {O α β : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ} {bad : τ.Id → Prop}
  {i : τ.Id}

/-- Code on the simulator's tables does not look. -/
theorem run_phase (s : Sim Γ) (c : Option τ.Id) (p : Γ.Code β) (b b' : Board ρ) :
    Cp (fun r r' => r.1 = r'.1 ∧ r.2 = b ∧ r'.2 = b') (lawWith (lookH bad) (s.run bad c p) b) (lawWith (lookH bad) (s.run bad c p) b') :=
  Cp.run (G := fun _ => False) (I := fun x y => x = b ∧ y = b') (fun _ _ _ h => h.elim) (only_run bad s c p) ⟨rfl, rfl⟩
theorem hear_phase (e : Γ.Proof) (s : Sim Γ) {b b' : Board ρ} (l : b.Like b') (t : Tied s.loc b) (so : b.Sound) :
    Cp (fun r r' => r.1 = r'.1 ∧ Ready bad i (verdict bad r.2 e r.1.1) e r'.2 ∧ r.2.Like r'.2 ∧ r.2.offer i = r'.2.offer i ∧
        r.2.leave i = r'.2.leave i ∧ r'.2.heads = b'.heads ∧ Tied r.1.2.loc r.2 ∧ r.2.Sound ∧
        (r.1.1 → ∀ a ∈ e.releases, (r.1.2.loc i).got a = none))
      (lawWith (lookH bad) (s.hear bad i e) b) (lawWith (lookH bad) (s.hear bad i e) b') := by
  rw [Sim.hear, lawWith_seq, lawWith_seq]
  refine ((run_phase s i _ b b').left (lawWith_leaves (leaves_run bad s _ (leaves_hear i (s.loc i) e)) b)).bind ?_
  rintro ⟨⟨⟨ok, lo⟩, s'⟩, b⟩ ⟨_, b'⟩ ⟨⟨rfl, e1, e2⟩, ⟨h1, h2, h3, h4⟩, h5⟩
  dsimp only at h1 h2 h3 h4 h5 e1 e2
  subst e1 e2
  show Cp _ (PMF.bind (PMF.pure _) _) (PMF.bind (PMF.pure _) _)
  rw [PMF.pure_bind, PMF.pure_bind]
  have so' : Board.Sound _ := fun a j => l.2.2.1 ▸ l.2.1 ▸ l.2.2.2 ▸ so a j
  refine Coupled.pure ⟨rfl, ⟨so', fun a => ?_, fun v a ha => ?_, fun a => ?_, fun a a' => ?_⟩, l, ?_, ?_, rfl, ?_, so, fun v a ha => ?_⟩
  · simp only [Board.look, update_self, verdict]
    cases e <;> by_cases ok <;> simp [*, Sim.offer, Proof.releases, Proof.passes, Prod.ext_iff]
  · have := h4 v.1 a ha
    exact ⟨l.2.1 ▸ ((t i).1 a).1 this.1, l.2.2.1 ▸ (t i).2.1 a this.2⟩
  · have p (x y x' y') : Board.Passes bad { b' with offer := x, leave := y } a ↔ Board.Passes bad { b with offer := x', leave := y' } a :=
      l.passes.symm
    simp only [Board.look, update_self, verdict]
    refine ⟨fun ⟨c, d⟩ => ?_, fun ⟨⟨c, d⟩, f⟩ => ⟨by rw [if_pos c, f], (p _ _ _ _).2 (d a f)⟩⟩
    split_ifs at c with k
    exact ⟨⟨k, fun a' f => by obtain rfl : a = a' := Option.some.inj (c.symm.trans f); exact (p _ _ _ _).1 d⟩, c⟩
  · simp only [Board.look, update_self]
    cases e <;> by_cases ok <;> simp [*, Sim.offer, Proof.passes]
  · simp only [Board.look, update_self]
  · simp only [Board.look, update_self]
  · show Tied (update s'.loc i lo) _
    rw [h5]; exact (t.set ⟨h1, h2, h3⟩).like ⟨rfl, rfl, rfl⟩
  · show (update s'.loc i lo i).got a = none
    rw [update_self, h2]; exact (h4 v a ha).2
theorem look_keeps {b : Board ρ} (hb : b.heads = []) (p : Looks ρ β) :
    ∀ r ∈ (lawWith (lookH bad) p b).support, b.Like r.2 ∧ r.2.heads = [] :=
  lawWith_inv (Inv := fun b' => b.Like b' ∧ b'.heads = []) (fun x s h r hr => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    cases x <;> first | exact h | exact ⟨h.1, rfl⟩) p ⟨⟨rfl, rfl, rfl, rfl⟩, hb⟩

variable {P : Protocol τ O RO ρ} (M : Model P.onBoard) (E : Env O RO)
theorem law_looking (p : Looks ρ β) (g : Config P.onBoard) (u : E.σ) (hg : g.log.Corrupt = bad) :
    lawWith (under E.answer M.answer) (looking p) (g, u) =
      (lawWith (lookH bad) p g.shared.2).map fun r => (r.1, { g with shared := (g.shared.1, r.2) }, u) := by
  induction p generalizing g with
  | ret a => show PMF.pure _ = PMF.map _ (PMF.pure _); rw [PMF.pure_map]
  | draw p k ih => rw [lawWith, PMF.map_bind]; exact congrArg _ (funext fun a => ih a g hg)
  | ask x k ih =>
    have one : under E.answer M.answer (.ideal none (.inr (.inr x))) (g, u) = PMF.pure (some (g.shared.2.look bad x).1,
        { g with shared := (g.shared.1, (g.shared.2.look bad x).2) }, u) := by
      rw [under, Model.answer, if_pos (by simp), hg]
      show PMF.map _ (PMF.pure _) = _
      rw [PMF.pure_map]
    show PMF.bind (under _ _ _ _) _ = PMF.map _ (PMF.bind (PMF.pure _) _)
    rw [one, PMF.pure_bind, PMF.pure_bind]
    exact ih _ _ hg
/-- The states of the two games fit. -/
structure Fit (bad : τ.Id → Prop) (x : Outer P × E.σ × IdealSt Γ) (y : Sim Γ × Config P.onBoard × E.σ) : Prop where
  env : x.2.1 = y.2.2
  log : x.1.log = y.2.1.log
  state : x.1.state = y.2.1.state
  shared : x.1.shared = y.2.1.shared.1
  sim : x.2.2.sim = y.1
  like : x.2.2.board.Like y.2.1.shared.2
  heads : y.2.1.shared.2.heads = []
  tied : Tied x.2.2.sim.loc x.2.2.board
  sound : x.2.2.board.Sound
  corrupt : y.2.1.log.Corrupt = bad
theorem Board.Like.trans {a b c : Board ρ} (h : a.Like b) (k : b.Like c) : a.Like c :=
  ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.1.trans k.2.2.1, h.2.2.2.trans k.2.2.2⟩
theorem corrupt_add (w : Log P.onBoard) (i n x o t) : (w.add (.step i n x o t)).Corrupt = w.Corrupt :=
  funext fun j => by simp [Log.Corrupt, Log.add]
theorem ask_law {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (x : Q) (s : σ) :
    lawWith h (.ask x .ret) s = h x s := lawWith_call h x s

theorem step_move {m : ℕ} (hm : ∀ i k x c s, (P.step i k x c s).Calls Sum.isRight m) (i n x) (g : Outer P) (u : E.σ) (s : IdealSt Γ) (b : Board ρ)
    (f : Fit E bad (g, u, s) (s.sim, ⟨g.log, g.state, g.shared, b⟩, u)) :
    Cp (fun r r' => r.1.1 = r'.1.1 ∧ Fit E bad (r.1.2, r.2) (r'.1.2, r'.2))
      (lawWith (beside E (idealCore bad)) (outer bad M (.step i n x) g) (u, s))
      (lawWith (under E.answer M.answer) (Sim.answer bad m (.step i n x) s.sim) (⟨g.log, g.state, g.shared, b⟩, u)) := by
  have hc : g.log.Corrupt = bad := f.corrupt
  have left : (x.map id (·.1)).isLeft = x.isLeft := by cases x <;> rfl
  simp only [outer, Sim.answer, lawWith_seq, law_looking M E _ ⟨g.log, g.state, g.shared, b⟩ u hc, PMF.bind_map, comp_def, ask_law]
  split_ifs with go
  · have hi := go.1
    simp only [lawWith_seq, lawWith_sample, PMF.bind_map, comp_def, ask_law]
    rw [PMF.bind_comm, beside, idealCore, if_neg hi, law_onBoard, PMF.map_comp, PMF.bind_map]
    refine (hear_phase _ s.sim f.like f.tied f.sound).bind ?_
    rintro ⟨⟨ok, s'⟩, b1⟩ ⟨_, b2⟩ ⟨rfl, rd, lk, ho, hl, hh, td, so, gt⟩
    dsimp only at rd lk ho hl hh td so gt
    simp only [comp_def, under, Model.answer, hc, left, if_pos go, lawWith_seq, lawWith_sample, PMF.bind_map, PMF.map_bind,
      PMF.bind_bind]
    refine Cp.same _ fun c => ((step_phase E hi rd (hh.trans f.heads) _ _ u _).left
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
    refine (emit_phase E hi n _ u' _ t _ ⟨fun a k => ?_, fun a k => ?_, ls.once⟩ td so (lk.acts t ho hl)).bind ?_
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
theorem move {m : ℕ} (hm : ∀ i k x c s, (P.step i k x c s).Calls Sum.isRight m) (x : Move (Real P Γ)) (l : Outer P × E.σ × IdealSt Γ) (r : Sim Γ × Config P.onBoard × E.σ) (f : Fit E bad l r) :
    Cp (fun a a' => a.1 = a'.1 ∧ Fit E bad a.2 a'.2) (under (beside E (idealCore bad)) (outer bad M) x l)
      (under (under E.answer M.answer) (Sim.answer bad m) x r) := by
  obtain ⟨g, u, s⟩ := l
  obtain ⟨_, ⟨_, _, _, b⟩, _⟩ := r
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := id f
  have hc : g.log.Corrupt = bad := f.corrupt
  refine Coupled.map ?_
  rcases x with x | ⟨i, n, x⟩ | i | ⟨c, y | y⟩
  · show Cp _ (PMF.bind (PMF.map _ _) _) (PMF.bind (PMF.map _ (lawWith _ (_ <$> call x) _)) _)
    rw [lawWith_map, lawWith_call, PMF.map_comp, PMF.bind_map, PMF.bind_map]
    exact Cp.same _ fun r => Coupled.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, f.like, f.heads, f.tied, f.sound, hc⟩
  · exact step_move M E hm i n x g u s b f
  · exact Coupled.pure ⟨rfl, f⟩
  · simp only [outer, Sim.answer, lawWith, under, Model.answer, hc]
    split_ifs
    · rw [lawWith_map, law_lift, lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.bind_map,
        ← PMF.bind_pure_comp]
      exact Cp.same _ fun r => Coupled.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, f.like, f.heads, f.tied, f.sound, hc⟩
    · show Cp _ (PMF.pure _) (PMF.bind (PMF.map _ (PMF.pure _)) _)
      rw [PMF.pure_map, PMF.pure_bind]
      exact Coupled.pure ⟨rfl, f⟩
  · simp only [outer, Sim.answer]
    split_ifs with k
    · show Cp _ (PMF.bind (beside _ _ _ _) _) _
      rw [beside, idealCore, if_pos k, law_onBoard, lawWith_map, law_looking M E _ _ u hc, PMF.map_comp, PMF.map_comp,
        PMF.bind_map, ← PMF.bind_pure_comp]
      refine ((run_phase s.sim c _ s.board b).left (lawWith_leaves (leaves_run bad s.sim c (leaves_true _)) _)).bind ?_
      rintro ⟨⟨a, s'⟩, _⟩ ⟨_, _⟩ ⟨⟨rfl, rfl, rfl⟩, -, e⟩
      exact Coupled.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, f.like, f.heads, (show s'.loc = _ from e) ▸ f.tied, f.sound, hc⟩
    · exact Coupled.pure ⟨rfl, f⟩

theorem glueIdeal (C : Finset τ.Id) (win : LogGoal P α) (A : Adversary (Real P Γ) α) : GlueIdeal M E C win A := by
  intro m hm
  rw [chance, Env.law_true]
  refine mean_mono _ fun u _ => ?_
  simp only [around, Model.game, Model.play, bind_assoc, mean_lawWith_seq, law_lift, mean_map, mean_lawWith_map]
  refine mean_mono _ fun ⟨⟨pub, state, shared⟩, u'⟩ _ => ?_
  have bd : (fun i => (if i ∈ C then some (state i) else none).isSome = true) = (· ∈ C) := funext fun i => by
    split_ifs <;> simp [*]
  have ar : (fun i => (if i ∈ C then some (state i) else none).map (·, Local.init Γ)) =
      fun i => if i ∈ C then some (state i, Local.init Γ) else none := funext fun i => by split_ifs <;> rfl
  simp only [simulator, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_pure, bd, ar]
  refine (Cp.run (G := fun _ => True) (I := Fit E (· ∈ C)) (fun x l r _ f => move M E hm x l r f) (Only.all _) ?_ _ _
    (fun _ => mean_le_one _ fun _ => ind_le_one _) fun a a' k => ?_).trans_eq (by rw [one_mul, add_zero])
  · refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, fun j => ⟨fun _ => Iff.rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩,
      fun _ _ => ⟨nofun, nofun⟩, funext fun j => by simp [Log.Corrupt]⟩
  · obtain ⟨a, g, u, s⟩ := a
    have e1 : u = _ := k.2.env
    have e2 : g.log = _ := k.2.log
    rw [LogGoal.onBoard, law_lift, mean_map, ← k.1, ← e1, ← e2]
end Common.Channels
