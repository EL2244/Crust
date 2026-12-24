import Common.Channels.Quantum.Proof.CoreOpen
/-! # The simulator at fixed functions is the classical one on a full table, with another offer

At fixed functions `f` and `g` the table of `G` is full from the start. The simulator of the statement then runs as the
classical one on that table, but for the offer, which it computes from `g`. -/
noncomputable section
namespace Common.Channels.Fixed
open Classical Finset Function Common.Threshold Suite Prog
open _root_.Common.Channels.Quantum (Priv gOf QSim SimProg priv)
open scoped ENNReal
section
variable {Q Q' α β β' σ : Type} {R : Q → Type} {R' : Q' → Type} {Rel : α → β → Prop} {p : Prog Q R α} {p' : Prog Q R β}
theorem Leafwise.right {Rel' : α → β' → Prop} (h : Leafwise Rel p p') {f : β → β'} (k : ∀ a b, Rel a b → Rel' a (f b)) :
    Leafwise Rel' p (f <$> p') := by
  rw [← id_map p]; exact h.map k
theorem Leafwise.served (h : Leafwise Rel p p') (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leafwise (fun r r' => Rel r.1 r'.1 ∧ r.2 = r'.2) (p.serve k s) (p'.serve k s) := by
  induction h generalizing s with
  | ret h => exact .ret ⟨h, rfl⟩
  | draw p _ ih => exact .draw p fun c => ih c s
  | ask x _ ih => exact .both (k x s) fun r => ih r.1 r.2
end
variable {τ : Types} [LinearOrder τ.Id] {O α : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ} {β : Type}

/-- The private functions, as whole tables. -/
abbrev Whole (Γ : Suite ρ) := (z : Priv Γ) → z.Ans
variable (g : Whole Γ) (bad : τ.Id → Prop)
def gval (x : ρ.Cx × τ.Id × Γ.Rnd) : Γ.Com := (g (.fp x.1 x.2.1 x.2.2), g (.pad x.1 x.2.1 (g (.fp x.1 x.2.1 x.2.2))))
/-- The table of `G`. -/
def tableOf (W : Written Γ) : GTable Γ := fun x => some ((W x).getD (gval g x))
/-- What a commitment holds. -/
def held (a : ρ.At) (j : τ.Id) (c : Γ.Com) : ρ.D := (Γ.dec (c.2 - g (.pad (ρ.ctx a.1) j c.1))).getD 0
def offerX (s : Sim Γ) : Γ.Proof → Option (ρ.At × ρ.D)
  | .commitments a L _ => some (a, ∑ j ∈ a.2.filter bad, held g a j (L j) + ∑ j ∈ honest bad a.2, s.side a j)
  | _ => none
def hearX (i : τ.Id) (e : Γ.Proof) (s : Sim Γ) : Looks ρ (Prop × Sim Γ) := do
  let ((ok, l), s) ← s.run bad i (Suite.hear i (s.loc i) e)
  look (.offer i (if ok then offerX g bad s e else none) (if ok then e.passes else none))
  pure (ok, { s with loc := update s.loc i l })
def idealX : (x : Core Γ) → IdealSt Γ → Draws (x.Ans × IdealSt Γ)
  | .hear i e, s => if bad i then pure (False, s) else (fun r => (verdict bad r.2 e r.1.1,
      ⟨r.1.2, update s.cur i (if verdict bad r.2 e r.1.1 then some e else none), r.2⟩)) <$> onBoard bad (hearX g bad i e s.sim) s.board
  | x, s => idealCore bad x s
def trustX : (x : Core Γ) → IdealSt Γ → Draws (x.Ans × IdealSt Γ)
  | .hear i e, s => if bad i then pure (False, s) else (fun r => (r.1.1,
      ⟨r.1.2, update s.cur i (if r.1.1 then some e else none), r.2⟩)) <$> onBoard bad (hearX g bad i e s.sim) s.board
  | x, s => idealCore bad x s
def toSim (q : QSim Γ) : Sim Γ := ⟨q.loc, ⟨tableOf g q.written, q.named⟩, q.tags, q.shown, q.opened, q.side⟩
def initX : IdealSt Γ := ⟨toSim g (.init bad), fun _ => none, .init ρ⟩
variable {P : Protocol τ O RO ρ}
def answerX (b : ℕ) : (x : Move (Real P Γ)) → Sim Γ → Moves P (x.Reply × Sim Γ)
  | .step i n x, s => do
    let e := x.elim (fun _ => .none) (·.2)
    let (_, s') ← looking (hearX g bad i e s)
    let some (out, notes) ← (.ask (.step i n (x.map id (·.1))) .ret : Moves P _) | pure (none, s)
    let (msgs, s') ← looking do emitAll (Sim.emit bad i n e) ((← look .heads).take b) s'
    pure (some ((out, msgs), notes), s')
  | x, s => Sim.answer bad b x s

theorem tableOf_update (W : Written Γ) (x y) : tableOf g (update W x (some y)) = update (tableOf g W) x (some y) := by
  funext x'
  by_cases e : x' = x
  · subst e; simp [tableOf]
  · simp [tableOf, update_of_ne e]
omit [LinearOrder τ.Id] in
theorem via_gOf {Q : Type} {R : Q → Type} (W : Written Γ) (x) (k : (z : Priv Γ) → Prog Q R z.Ans) (hk : ∀ z, k z = pure (g z)) :
    (gOf W x).via k = pure ((W x).getD (gval g x)) := by
  unfold gOf
  cases W x with
  | some y => rfl
  | none => simp only [Prog.via, hk]; rfl
omit [LinearOrder τ.Id] in
theorem pin_priv (p : Opened Γ β) : (priv (ρ := ρ) p).via (pinH g) = p.via fun z => pure (g z) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask z k ih => exact ih _
theorem run_sim (q : QSim Γ) (c : Option τ.Id) (p : Γ.Code β) :
    Leafwise (fun r r' => r.1 = r'.1 ∧ r'.2 = toSim g r.2 ∧ ∃ k T, r.2 = { q with named := k, tags := T })
      ((q.run c p).via (pinH g)) ((toSim g q).run q.bad c p) := by
  rw [QSim.run, via_serve, Sim.run]
  refine Leafwise.right (Leafwise.serve (G := fun _ => True) (I := fun (q' : QSim Γ) (z : Γ.Net × Table Γ) =>
    q' = { q with named := z.1.named, tags := z.2 } ∧ z.1.G = tableOf g q.written) ?_ (Only.all p)
    (s := q) (t := ((toSim g q).net, (toSim g q).tags)) ⟨rfl, rfl⟩) ?_
  swap
  · rintro ⟨y, _⟩ ⟨_, ⟨G, k⟩, T⟩ ⟨e1, e2, e3⟩
    dsimp only at e1 e2 e3
    subst e1 e2 e3
    exact ⟨rfl, rfl, _, _, rfl⟩
  rintro x _ ⟨⟨G, k⟩, T⟩ - ⟨e2, e3⟩
  dsimp only at e2 e3
  subst e2 e3
  cases x with
  | stream j x =>
    cases c with
    | none => exact .ret ⟨rfl, rfl, rfl⟩
    | some i =>
      simp only [QSim.prim, Suite.serve]
      split_ifs
      · exact .ret ⟨rfl, rfl, rfl⟩
      · exact .ret ⟨rfl, rfl, rfl⟩
      · rw [via_map, lookup_via]
        exact .maps _ fun _ => ⟨rfl, rfl, rfl⟩
  | G a j r =>
    simp only [QSim.prim, Suite.serve, via_map, pin_priv, via_gOf g _ _ _ fun _ => rfl, lookup, tableOf]
    exact .ret ⟨rfl, rfl, rfl⟩
  | key => exact .ret ⟨rfl, rfl, rfl⟩
theorem run_thenS {γ γ' : Type} {Rel : γ → γ' → Prop} (q : QSim Γ) (c : Option τ.Id) (p : Γ.Code β)
    {f : β × QSim Γ → SimProg ρ Γ γ} {f' : β × Sim Γ → Looks ρ γ'} (h : ∀ y k T, Leafwise Rel
      ((f (y, { q with named := k, tags := T })).via (pinH g)) (f' (y, toSim g { q with named := k, tags := T }))) :
    Leafwise Rel ((q.run c p >>= f).via (pinH g)) ((toSim g q).run q.bad c p >>= f') := by
  rw [via_bind]
  refine (run_sim g q c p).bind ?_
  rintro ⟨y, _⟩ ⟨_, _⟩ ⟨e1, e2, k, U, e3⟩
  dsimp only at e1 e2 e3
  subst e1 e3 e2
  exact h ..
theorem part_sim {M : Type} [AddCommGroup M] [Fintype M] (q : QSim Γ) (i S) (shown : τ.Id → Option M) (y : SimProg ρ Γ (Option M)) :
    (q.part i S shown y).via (pinH g) = part q.bad i S shown (y.via (pinH g)) := by
  simp only [QSim.part, part]
  split_ifs
  · exact via_map ..
  · rfl
/-- The two simulators' states after a call. -/
abbrev Sims (bad : τ.Id → Prop) {γ : Type} (r : γ × QSim Γ) (r' : γ × Sim Γ) : Prop := r.1 = r'.1 ∧ r.2.bad = bad ∧ r'.2 = toSim g r.2
theorem emit_sim (q : QSim Γ) (i n e) (x : Act ρ Unit Unit) :
    Leafwise (Sims g q.bad) ((q.emit i n e x).via (pinH g)) ((toSim g q).emit q.bad i n e x) := by
  cases x with
  | send a y =>
    simp only [QSim.emit, Sim.emit]
    by_cases c : ρ.Member i a ∧ ¬ (q.loc i).sent a
    · erw [if_pos c, if_pos c]
      refine run_thenS g q _ _ fun z k T => ?_
      erw [via_bind, part_sim]
      exact .both _ fun m => .ret ⟨rfl, rfl, rfl⟩
    · erw [if_neg c, if_neg c]; exact .ret ⟨rfl, rfl, rfl⟩
  | commit a y =>
    simp only [QSim.emit, Sim.emit]
    by_cases c : ρ.Member i a ∧ ¬ (q.loc i).used (ρ.ctx a.1)
    · erw [if_pos c, if_pos c]
      exact run_thenS g q _ _ fun z k T => .draw _ fun cm => run_thenS g _ _ _ fun ts k T => .ret ⟨rfl, rfl, rfl⟩
    · erw [if_neg c, if_neg c]; exact .ret ⟨rfl, rfl, rfl⟩
  | release a =>
    simp only [QSim.emit, Sim.emit, show (toSim g q).loc = q.loc from rfl]
    rcases (q.loc i).own a with _ | ⟨h, c, r₀⟩
    · exact .ret ⟨rfl, rfl, rfl⟩
    dsimp only
    rw [via_bind, part_sim]
    refine .both _ fun m => .draw _ fun r => ?_
    have := run_sim g { q with
      opened := put q.opened (a, h) i m
      written := update q.written (ρ.ctx a.1, i, r) (some (c.1, c.2 - Γ.enc (m + q.side a i))) } i
      (tagsTo i (.opening r) (a, ((q.loc i).after i n e (.release a : Act ρ Unit Unit)).hist n) a.2)
    rw [toSim, tableOf_update] at this
    show Leafwise _ (Prog.via _ (QSim.run _ _ _ >>= _)) (Sim.run _ _ _ _ >>= _)
    rw [via_bind]
    refine this.bind ?_
    rintro ⟨y, _⟩ ⟨_, _⟩ ⟨e1, e2, k, U, e3⟩
    dsimp only at e1 e2 e3
    subst e1 e3 e2
    exact .ret ⟨rfl, rfl, rfl⟩
  | passes a =>
    simp only [QSim.emit, Sim.emit]
    split_ifs
    · exact run_thenS g q _ _ fun ts k T => .ret ⟨rfl, rfl, rfl⟩
    · exact .ret ⟨rfl, rfl, rfl⟩
  | follow m => exact .ret ⟨rfl, rfl, rfl⟩
theorem offer_sim (q : QSim Γ) (e : Γ.Proof) : (q.offer e).via (pinH g) = pure (offerX g q.bad (toSim g q) e) := by
  cases e with
  | commitments a L tags =>
    have (l : List τ.Id) : (l.mapM fun j => Quantum.extract a j (L j)).via (pinH g) = pure (l.map fun j => held g a j (L j)) := by
      induction l with
      | nil => rfl
      | cons j l ih =>
        rw [List.mapM_cons, via_bind]
        show Prog.via _ (_ >>= _) = _
        rw [via_bind, ih]; rfl
    rw [QSim.offer, via_map, this, map_pure, ← List.sum_toFinset _ (sort_nodup ..), sort_toFinset]; rfl
  | _ => rfl
theorem hear_sim (q : QSim Γ) (i e) : Leafwise (Sims g q.bad) ((q.hear i e).via (pinH g)) (hearX g q.bad i e (toSim g q)) := by
  refine run_thenS g q _ _ fun ⟨ok, l⟩ k T => ?_
  dsimp only
  by_cases c : ok
  · simp only [if_pos c, via_bind, offer_sim, pure_bind]
    rw [if_pos c, if_pos c]
    exact .ask _ fun _ => .ret ⟨rfl, rfl, rfl⟩
  · simp only [if_neg c, via_bind, pure_bind]
    rw [if_neg c, if_neg c]
    exact .ask _ fun _ => .ret ⟨rfl, rfl, rfl⟩
omit [LinearOrder τ.Id] in
theorem pin_board (p : SimProg ρ Γ β) (b : Board ρ) : pin g (onBoardO bad p b) = onBoard bad (p.via (pinH g)) b := by
  induction p generalizing b with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun c => ih c b)
  | ask x k ih => cases x <;> exact ih _ _
/-- The ideal host at fixed functions. -/
theorem ideal_fixed (Z : Prog (Core Γ) Core.Ans Prop) :
    win (lawOf fun x s => pin g (idealO bad x s)) Z (.init bad, fun _ => none, .init ρ) = win (lawOf (idealX g bad)) Z (initX g bad) := by
  refine win_le_of_leafwise (I := fun u s => u.1.bad = bad ∧ s = ⟨toSim g u.1, u.2.1, u.2.2⟩) ?_ Z ⟨rfl, rfl⟩
  rintro x ⟨q, cur, b⟩ _ ⟨e, rfl⟩
  dsimp only at e
  subst e
  have fin {γ : Type} {p : SimProg ρ Γ (γ × QSim Γ)} {p' : Looks ρ (γ × Sim Γ)} (h : Leafwise (Sims g q.bad) (p.via (pinH g)) p') (b) :
      Leafwise (fun r r' => r.1.1 = r'.1.1 ∧ r.1.2.bad = q.bad ∧ r' = ((r.1.1, toSim g r.1.2), r.2))
        (pin g (onBoardO q.bad p b)) (onBoard q.bad p' b) := by
    rw [pin_board]
    exact (h.served _ b).imp fun r r' e => ⟨e.1.1, e.1.2.1, Prod.ext (Prod.ext e.1.1.symm e.1.2.2) e.2.symm⟩
  cases x with
  | hear i e =>
    simp only [idealO, idealX]
    split_ifs
    · exact .ret ⟨rfl, rfl, rfl⟩
    · rw [pin, via_map]
      exact (fin (hear_sim g q i e) b).map fun r r' e => by rw [e.2.2]; exact ⟨rfl, e.2.1, rfl⟩
  | emit i n x =>
    simp only [idealO, idealX, idealCore]
    by_cases c : q.bad i ∨ ¬ Allowed (cur i) (q.loc i) x
    · erw [if_pos c, if_pos c]; exact .ret ⟨rfl, rfl, rfl⟩
    · erw [if_neg c, if_neg c]
      rw [pin, via_map]
      exact (fin (emit_sim g q i n _ _) _).map fun r r' e => by rw [e.2.2]; exact ⟨rfl, e.2.1, rfl⟩
  | prim c y =>
    simp only [idealO, idealX, idealCore]
    split_ifs
    · rw [pin, via_map]
      exact (fin ((run_sim g q c _).imp fun r r' ⟨e1, e2, _, _, e3⟩ => ⟨e1, by rw [e3], e2⟩) b).map
        fun r r' e => by rw [e.2.2]; exact ⟨rfl, e.2.1, rfl⟩
    · exact .ret ⟨rfl, rfl, rfl⟩
end Common.Channels.Fixed
