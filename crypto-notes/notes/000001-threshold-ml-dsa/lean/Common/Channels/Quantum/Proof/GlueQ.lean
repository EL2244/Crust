import Common.Channels.Quantum.Proof.GlueX
/-! # The game over the board on the simulator of the statement -/
noncomputable section
namespace Common.Channels.Fixed
open Classical Finset Function Common.Threshold Suite Prog
open _root_.Common.Channels.Quantum (Priv gOf QSim SimProg priv)
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {O α β : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ} (g : Whole Γ)
  {P : Protocol τ O RO ρ}

theorem looking_sim (p : SimProg ρ Γ β) : (Quantum.looking (P := P) p).via (pinH g) = looking (p.via (pinH g)) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih =>
    cases x with
    | inl x => exact congrArg (Prog.ask _) (funext fun r => ih _)
    | inr z => exact ih _
theorem emitAll_sim (i n e) : ∀ (l : List (Act ρ Unit Unit)) (q : QSim Γ), Leafwise (Sims g q.bad)
    ((emitAll (fun s x => QSim.emit s i n e x) l q).via (pinH g)) (emitAll (Sim.emit q.bad i n e) l (toSim g q))
  | [], _ => .ret ⟨rfl, rfl, rfl⟩
  | x :: l, q => by
    rw [emitAll, emitAll, via_bind]
    refine (emit_sim g q i n e x).bind ?_
    rintro ⟨m, q'⟩ ⟨_, _⟩ ⟨e1, e2, e3⟩
    dsimp only at e1 e2 e3 ⊢
    subst e1 e3
    rw [via_bind, ← e2]
    exact (emitAll_sim i n e l q').bind fun r r' k => .ret ⟨congrArg _ k.1, k.2⟩
theorem answer_sim (b : ℕ) (x : Move (Real P Γ)) (q : QSim Γ) :
    Leafwise (Sims g q.bad) ((QSim.answer b x q).via (pinH g)) (answerX g q.bad b x (toSim g q)) := by
  have prim (c) (y : Γ.Prim) : Leafwise (Sims g q.bad)
      (((fun r => (some r.1, r.2)) <$> Quantum.looking (P := P) (q.run c (.ask y .ret))).via (pinH g))
      ((fun r => (some r.1, r.2)) <$> looking ((toSim g q).run q.bad c (.ask y .ret))) := by
    rw [via_map, looking_sim]
    exact ((run_sim g q c _).via _).map fun r r' ⟨e1, e2, _, _, e3⟩ => ⟨congrArg _ e1, by rw [e3], e2⟩
  rcases x with x | ⟨i, n, x⟩ | i | ⟨c, y | y⟩
  · exact .ask _ fun _ => .ret ⟨rfl, rfl, rfl⟩
  · simp only [QSim.answer, answerX]
    rw [via_bind, looking_sim]
    refine ((hear_sim g q i _).via _).bind ?_
    rintro ⟨ok, q'⟩ ⟨_, _⟩ ⟨e1, e2, e3⟩
    dsimp only at e1 e2 e3 ⊢
    subst e1 e3
    refine .ask _ ?_
    rintro (_ | ⟨out, notes⟩)
    · exact .ret ⟨rfl, rfl, rfl⟩
    show Leafwise _ (Prog.via _ (Quantum.looking _ >>= _)) (looking _ >>= _)
    rw [via_bind, looking_sim, ← e2]
    refine (Leafwise.via (Rel := Sims g q'.bad) (.ask _ fun hs => emitAll_sim g i n _ _ q') _).bind fun r r' k => ?_
    exact .ret ⟨by rw [k.1], k.2⟩
  · exact .ret ⟨rfl, rfl, rfl⟩
  · exact .ask _ fun _ => .ret ⟨rfl, rfl, rfl⟩
  · by_cases k : ∀ i ∈ c, q.bad i
    swap
    · cases y <;> simp only [QSim.answer, answerX, Sim.answer, if_neg k] <;> exact .ret ⟨rfl, rfl, rfl⟩
    cases y with
    | G a j r =>
      have : (fun y => (some y, q)) <$> Quantum.looking (P := P) (priv (gOf q.written (a, j, r))) =
          (fun r => (some r.1, r.2)) <$> Quantum.looking (q.run c (.ask (.G a j r) .ret)) := by
        simp only [QSim.run, Prog.serve, QSim.prim, gOf]
        cases q.written (a, j, r) <;> rfl
      simp only [QSim.answer, answerX, Sim.answer, if_pos k]
      erw [this]
      exact prim c (.G a j r)
    | stream j x => simp only [QSim.answer, answerX, Sim.answer, if_pos k]; exact prim c (.stream j x)
    | key n i j y => simp only [QSim.answer, answerX, Sim.answer, if_pos k]; exact prim c (.key n i j y)
/-- The simulator of the statement, with its private calls left open. -/
def simO (b : ℕ) (A : Adversary (Real P Γ) α) (w : τ.Pub × (τ.Id → Option P.State)) : Quantum.Moves P Γ α :=
  (A (w.1, fun i => (w.2 i).map (·, .init Γ))).serve (QSim.answer b) (.init fun i => (w.2 i).isSome) >>= fun r => pure r.1
theorem simX_simO (b : ℕ) (A : Adversary (Real P Γ) α) (w) : Leafwise Eq (simX g b A w) ((simO b A w).via (pinH g)) := by
  rw [simO, via_bind, via_serve]
  refine (Leafwise.serve (G := fun _ => True) (I := fun s (q : QSim Γ) => q.bad = (fun i => (w.2 i).isSome = true) ∧ s = toSim g q)
    ?_ (Only.all _) ⟨rfl, rfl⟩).bind fun r r' k => .ret k.1
  rintro x _ q - ⟨e, rfl⟩
  rw [← e]
  exact (answer_sim g b x q).symm.imp fun r r' k => ⟨k.1.symm, k.2⟩
variable (M : Model P.onBoard) (E : Env O RO) (C : Finset τ.Id) (win : LogGoal P α)
theorem game_eq (B : Adversary P.onBoard α) (u : E.σ) : mean (lawWith E.answer (M.game C win.onBoard B) u) (fun r => ind r.1) =
    mean (lawWith E.answer P.onBoard.setup u) fun r => mean (lawWith (under E.answer M.answer)
      (B (r.1.1, fun i => if i ∈ C then some (r.1.2.1 i) else none)) (⟨⟨r.1.1, C.toList.map .corrupt⟩, r.1.2.1, r.1.2.2⟩, r.2))
      fun y => mean (lawWith E.answer (win.onBoard y.1 y.2.1) y.2.2) fun r => ind r.1 := by
  simp only [Model.game, Model.play, bind_assoc, mean_lawWith_seq, mean_lawWith_serve]
theorem glue : Quantum.GlueIdealQ (O := O) (α := α) (RO := RO) (Γ := Γ) := fun P M E C goal A b hb => by
  rw [chance, Env.law_true]
  refine mean_mono _ fun u _ => ?_
  change win (beside E (Quantum.idealCoreQ _)) (around M C goal A) _ ≤ _
  rw [win_inside, ideal_open, win_lz, game_eq]
  let c : Opened Γ (α × Config P.onBoard × E.σ) := .draw (lawWith E.answer P.onBoard.setup u) fun r =>
    inline (under E.answer M.answer) (simO b A (r.1.1, fun i => if i ∈ C then some (r.1.2.1 i) else none))
      (⟨⟨r.1.1, C.toList.map .corrupt⟩, r.1.2.1, r.1.2.2⟩, r.2)
  refine (lazy_le_of_fixed _ _ c _ (fun y => mean (lawWith E.answer (goal.onBoard y.1 y.2.1) y.2.2) fun r => ind r.1) 0
    fun g => ?_).trans_eq ?_
  · rw [← win_pin, ideal_fixed, ← win_inside, add_zero]
    refine (glueX g M E C goal A b hb u).trans ?_
    rw [game_eq, fixed, mean_bind]
    refine mean_mono _ fun r _ => ?_
    rw [fixed_inline]
    refine ((simX_simO g b A _).cp _ _ _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _) fun y y' k => ?_).trans_eq
      (by rw [one_mul, add_zero])
    rw [k.1, k.2]
  · rw [add_zero, lazy, mean_bind]
    refine mean_congr _ fun r _ => ?_
    rw [lazy_inline, mean_map]
    rw [show Quantum.simulator b A _ = Prod.fst <$> (simO b A _).serve (keeps Priv.law) (fun _ => none) from rfl, mean_lawWith_map]
end Common.Channels.Fixed
