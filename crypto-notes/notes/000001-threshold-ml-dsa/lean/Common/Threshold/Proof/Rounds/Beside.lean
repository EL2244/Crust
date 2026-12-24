import Common.Threshold.Proof.Rounds.Obey
/-! # Chances beside given cheaters, and the law of one guarded move -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
open scoped ENNReal
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO}
variable {g : (x : O) → RO x} {K : Coordinator S} {s : ℕ} {M : Model S} {t : Task τ} {l : List (Record S)}
  {past : List (Frame S)}

/-! ## Code of the coordinator that only calls oracles -/
theorem value_oracles (p : Prog O RO α) (z : Place S) (φ : α → Place S → ℝ≥0∞) :
    value g K s M t l (p.via fun x => call (Act.oracle x)) z φ = mean (fixed g p) fun a => φ a z := by
  induction p with
  | ret a => exact (mean_pure a fun a => φ a z).symm
  | draw p k ih => simp only [Prog.via, value, ih, fixed_draw, mean_bind]
  | ask x k ih => exact ih _
theorem leads_oracles (p : Prog O RO α) (z : Place S) (Q : α → Place S → Prop) (h : ∀ a ∈ (fixed g p).support, Q a z) :
    Leads g K s M t l (p.via fun x => call (Act.oracle x)) z Q := by
  induction p with
  | ret a => exact h a (by simp)
  | draw p k ih => exact fun b hb => ih b fun a ha => h a ((PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ha⟩)
  | ask x k ih => exact ih _ h

/-! ## One guarded move -/
theorem guarded_bind_eq (p : Prog (Move S) Move.Reply α) (f : α → Prog (Move S) Move.Reply β) (u : Mail S) (c : Config S) :
    guarded g K s M past (p >>= f) u c = (guarded g K s M past p u c).bind fun a => guarded g K s M past (f a.1.1) a.1.2 a.2 := by
  unfold guarded
  rw [Pg.serve_bind, Pg.serve_bind, fixed_bind]
  refine Witness.bind_congr_support _ _ _ fun a ha => ?_
  rw [show a.2.log.pub = c.log.pub from (plays_of_guarded (g := g) (K := K) (s := s) (M := M) p u c a ha).pub]
theorem guarded_pure_eq (a : α) (u : Mail S) (c : Config S) : guarded g K s M past (pure a) u c = .pure ((a, u), c) := rfl
theorem mean_guarded_sample (p : PMF α) (f : α → Prog (Move S) Move.Reply β) (u : Mail S) (c : Config S) (φ) :
    mean (guarded g K s M past (sample p >>= f) u c) φ = mean p fun a => mean (guarded g K s M past (f a) u c) φ := mean_bind _ _ _
/-- The law of a step that carries an open request. -/
theorem mean_carry {i : τ.Id} {x : Input S} {u : Mail S} {c : Config S} (hl : K.link x.1 = s)
    (hu : u (S.card c.log.pub i) = some (x, none)) (hi : ¬ c.log.Corrupt i) (ha : M.allows c.log i x.1 x.2)
    (hx : x.2.isLeft → ∀ t, ¬ c.log.Started i x.1 t) (φ : (Option (S.Out × List (Note τ)) × Mail S) × Config S → ℝ≥0∞) :
    mean (fixed g ((K.guard s c.log.pub past (.step i x.1 x.2) u).serve M.answer c)) φ = mean S.coins fun k =>
      mean (fixed g ((S.step i x.1 x.2 k (c.state i)).serve (S.link c.log.Corrupt i) c.shared)) fun r =>
        φ ((some r.1.1, update u (S.card c.log.pub i) (some (x, some (some r.1.1)))),
          ⟨c.log.add (.step i x.1 x.2 r.1.1.1 r.1.1.2), update c.state i r.1.2, r.2⟩) := by
  simp only [Coordinator.guard, hl, hu, and_self, if_true]
  rw [Pg.serve_map, Pg.serve_call, fixed_map, mean_map]
  simp only [Model.answer]
  rw [if_pos ⟨hi, ha, hx⟩, sample_bind, fixed_draw, mean_bind]
  refine mean_congr _ fun k _ => ?_
  rw [fixed_bind, mean_bind]
  exact mean_congr _ fun r _ => mean_pure _ _
/-- A guarded move leaves the mail as it was, marks a request as refused, or carries an open request to a step. -/
theorem guard_cases (x : Move S) (u : Mail S) (c : Config S) :
    (∀ y ∈ (fixed g ((K.guard s c.log.pub past x u).serve M.answer c)).support, ∀ d,
      y.1.2 d = u d ∨ ∃ x, u d = some (x, none) ∧ y.1.2 d = some (x, some none)) ∨
    ∃ i, ∃ y : Input S, x = .step i y.1 y.2 ∧ K.link y.1 = s ∧ u (S.card c.log.pub i) = some (y, none) ∧ ¬ c.log.Corrupt i ∧
      M.allows c.log i y.1 y.2 ∧ (y.2.isLeft → ∀ t, ¬ c.log.Started i y.1 t) := by
  have pass : ∀ (x : Move S) (y : (x.Reply × Mail S) × Config S),
      y ∈ (fixed g (((·, u) <$> call x : Prog (Move S) Move.Reply _).serve M.answer c)).support → ∀ d,
      y.1.2 d = u d ∨ ∃ x, u d = some (x, none) ∧ y.1.2 d = some (x, some none) := by
    intro x y h d
    rw [Pg.serve_map, Pg.serve_call, fixed_map, PMF.mem_support_map_iff] at h
    obtain ⟨z, -, rfl⟩ := h; exact .inl rfl
  cases x with
  | step i run x =>
    by_cases h : K.link run = s ∧ u (S.card c.log.pub i) = some ((run, x), none) ∧ ¬ c.log.Corrupt i ∧
      M.allows c.log i run x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
    · exact .inr ⟨i, (run, x), rfl, h⟩
    · refine .inl fun y hy => ?_
      simp only [Coordinator.guard] at hy
      split_ifs at hy with h₁ h₂
      · rw [Pg.serve_map, Pg.serve_call, fixed_map, PMF.mem_support_map_iff] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        rcases answer_step hz with ⟨e, -⟩ | ⟨al, o, -, st⟩
        · intro d
          by_cases q : d = S.card c.log.pub i
          · subst q; exact .inr ⟨_, h₁.2, by simp [e]⟩
          · exact .inl (update_of_ne q _ _)
        · exact absurd ⟨h₁.1, h₁.2, st.1, al, st.2.1⟩ h
      · exact pass _ y hy
      · simp only [Pg.serve_pure, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy; exact fun _ => .inl rfl
  | oracle o => exact .inl (pass _)
  | corrupt i => exact .inl (pass _)
  | ideal who z => exact .inl (pass _)

/-! ## The mean beside given cheaters -/
variable (g K M t l) (B : Cheaters S)
/-- The mean of `φ` at the end of a program of the coordinator beside `B`. -/
def beside : Prog (Act S) Act.Reply α → B.σ → Place S → (α → B.σ → Place S → ℝ≥0∞) → ℝ≥0∞
  | .ret a, b, z, φ => φ a b z
  | .draw p k, b, z, φ => mean p fun a => beside (k a) b z φ
  | .ask (.oracle x) k, b, z, φ => beside (k (g x)) b z φ
  | .ask (.net x) k, b, z, φ => if Blind x then mean (fixed g (S.ideal z.2.2.log.Corrupt none x z.2.2.shared)) fun r =>
      beside (k (some r.1)) b (z.1, [] :: z.2.1, { z.2.2 with shared := r.2 }) φ else beside (k none) b z φ
  | .ask (.round ask) k, b, z, φ => mean (guarded g K B.name M (z.2.1.flatten ++ l.flatMap (·.frames)) (B.answer (sent K B.name t l ask z.2.1) b)
      (opened K B.name t l ask z.2.1 z.1) z.2.2) fun y =>
      beside (k (heard K B.name t l ask z.2.1 y.1.2 y.1.1.1)) y.1.1.2 (after K B.name t l ask z.2.1 y.1.2 y.1.1.1 y.2) φ
variable {g K M t l B}
theorem beside_bind (p : Prog (Act S) Act.Reply α) (f : α → Prog (Act S) Act.Reply β) (b) (z : Place S) (φ) :
    beside g K M t l B (p >>= f) b z φ = beside g K M t l B p b z fun a b z => beside g K M t l B (f a) b z φ := by
  induction p generalizing z b with
  | ret a => rfl
  | draw p k ih => simp only [Pg.draw_bind, beside, ih]
  | ask x k ih => cases x <;> simp only [Pg.ask_bind, beside, ih]
theorem beside_oracles (p : Prog O RO α) (b) (z : Place S) (φ : α → B.σ → Place S → ℝ≥0∞) :
    beside g K M t l B (p.via fun x => call (Act.oracle x)) b z φ = mean (fixed g p) fun a => φ a b z := by
  induction p with
  | ret a => exact (mean_pure a fun a => φ a b z).symm
  | draw p k ih => simp only [Prog.via, beside, ih, fixed_draw, mean_bind]
  | ask x k ih => exact ih _
theorem runs_oracles (p : Prog O RO α) (b) (z : Place S) (Q : α → B.σ → Place S → Prop) (h : ∀ a ∈ (fixed g p).support, Q a b z) :
    Runs g K M t l B (p.via fun x => call (Act.oracle x)) b z Q := by
  induction p with
  | ret a => exact h a (by simp)
  | draw p k ih => exact fun a ha => ih a fun a' ha' => h a' ((PMF.mem_support_bind_iff _ _ _).2 ⟨a, ha, ha'⟩)
  | ask x k ih => exact ih _ h
theorem Runs.beside_mono {p : Prog (Act S) Act.Reply α} {b} {z : Place S} {φ φ' : α → B.σ → Place S → ℝ≥0∞}
    (h : Runs g K M t l B p b z fun a b z => φ a b z ≤ φ' a b z) : beside g K M t l B p b z φ ≤ beside g K M t l B p b z φ' := by
  induction p generalizing z b with
  | ret a => exact h
  | draw p k ih => exact mean_mono _ fun a ha => ih a (h a ha)
  | ask x k ih =>
    cases x with
    | oracle x => exact ih _ h
    | net x =>
      simp only [Runs, beside] at h ⊢
      split_ifs at h ⊢
      exacts [mean_mono _ fun r hr => ih _ (h r hr), ih _ h]
    | round ask => exact mean_mono _ fun y hy => ih _ (h y hy)
/-- What holds at each end may be assumed of the payoff. -/
theorem Leads.beside_le {p : Prog (Act S) Act.Reply α} {b} {z : Place S} {φ : α → B.σ → Place S → ℝ≥0∞} {Q : α → Place S → Prop}
    (h : Leads g K B.name M t l p z Q) :
    beside g K M t l B p b z φ ≤ beside g K M t l B p b z fun x b z => if Q x z then φ x b z else 0 :=
  Runs.beside_mono (((runs_inv (I := fun _ _ => True) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) p b z
    trivial).and_leads h).mono fun _ _ _ q => (if_pos q.2).ge)
theorem beside_const (p : Prog (Act S) Act.Reply α) (b) (z : Place S) (e : ℝ≥0∞) :
    beside g K M t l B p b z (fun _ _ _ => e) ≤ e := by
  induction p generalizing z b with
  | ret a => exact le_rfl
  | draw p k ih => exact mean_le _ fun a _ => ih a b z
  | ask x k ih =>
    cases x with
    | oracle x => exact ih _ b z
    | net x =>
      simp only [beside]
      split_ifs
      exacts [mean_le _ fun r _ => ih _ _ _, ih _ _ _]
    | round ask => exact mean_le _ fun y _ => ih _ _ _
theorem beside_le_const (p : Prog (Act S) Act.Reply α) (b) (z : Place S) {φ : α → B.σ → Place S → ℝ≥0∞} {e : ℝ≥0∞}
    (h : ∀ a b z, φ a b z ≤ e) : beside g K M t l B p b z φ ≤ e :=
  (Runs.beside_mono ((runs_inv (I := fun _ _ => True) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) p b z
    trivial).mono fun a b z _ => h a b z)).trans (beside_const p b z e)
theorem mean_host_eq (p : Prog (Act S) Act.Reply α) (b : B.σ) (z : Place S) (φ : α → B.σ → Place S → ℝ≥0∞) :
    mean (fixed g ((p.serve (K.host B z.2.2.log.pub t l) (b, z.1, z.2.1)).serve M.answer z.2.2))
      (fun y => φ y.1.1 y.1.2.1 (y.1.2.2.1, y.1.2.2.2, y.2)) = beside g K M t l B p b z φ := by
  induction p generalizing z b with
  | ret a => exact mean_pure _ _
  | draw p k ih => exact (mean_bind _ _ _).trans (mean_congr _ fun a _ => ih a b z)
  | ask x k ih =>
    obtain ⟨u, rs, c⟩ := z
    show mean (fixed g ((K.host B c.log.pub t l x (b, u, rs) >>= fun r => (k r.1).serve _ r.2).serve _ c)) _ = _
    rw [Pg.serve_bind, fixed_bind, mean_bind]
    cases x with
    | oracle x =>
      simp only [Coordinator.host, beside]
      rw [Pg.serve_map, Pg.serve_call, fixed_map, mean_map]
      simp only [Model.answer, Pg.map_eq, call_bind, fixed_ask, fixed_ret, mean_pure]
      exact ih _ b (u, rs, c)
    | net x =>
      simp only [Coordinator.host, beside]
      split_ifs with hb
      · rw [Pg.serve_map, Pg.serve_call, fixed_map, mean_map]
        simp only [Model.answer, Option.mem_def, reduceCtorEq, false_imp_iff, implies_true, if_true, fixed_map, mean_map]
        exact mean_congr _ fun r _ => ih _ b (u, [] :: rs, { c with shared := r.2 })
      · rw [Pg.serve_pure, fixed_ret, mean_pure]; exact ih _ b (u, rs, c)
    | round ask =>
      simp only [Coordinator.host, beside, guarded]
      rw [Pg.serve_bind, fixed_bind, mean_bind]
      refine mean_congr _ fun y hy => ?_
      have e : y.2.log.pub = c.log.pub := (plays_of_guarded (g := g) (K := K) (s := B.name) (M := M) _ _ c y hy).pub
      obtain ⟨⟨⟨said, b'⟩, u'⟩, c'⟩ := y
      simp only [Pg.serve_pure, fixed_ret, mean_pure]
      have := ih (heard K B.name t l ask rs u' said) b' (after K B.name t l ask rs u' said c')
      simp only [after] at this ⊢
      rw [show c'.log.pub = c.log.pub from e] at this
      exact this
/-- **The rule for lower bounds.** `V k` bounds the chance to miss the goal when `k` sessions are left. -/
theorem adv_ge (B : Cheaters S) (C : Finset τ.Id) (n : ℕ) (win : ℕ → Goal S (List (Record S))) {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (V : ℕ → K.Mem → B.σ → Mail S → List (Record S) → Config S → ℝ≥0∞)
    (init : ∀ r ∈ (fixed g S.setup).support, V n K.fresh (B.first (r.1, fun i => if i ∈ C then some (r.2.1 i) else none))
      (fun _ => none) [] (start C r) ≤ ε)
    (zero : ∀ m b u l c, mean (fixed g (win B.name l c)) (fun a => ind (¬ a)) ≤ V 0 m b u l c)
    (succ : ∀ k m b u l c, ∀ y ∈ (guarded g K B.name M (l.flatMap (·.frames)) (B.pick l b) u c).support,
      beside g K M y.1.1.1 l B (K.lead c.log.pub B.name y.1.1.1 m) y.1.1.2 (y.1.2, [], y.2) (fun x b z =>
        V k x.2 b z.1 (closing y.1.1.1 l x.1 z) z.2.2) ≤ V (k + 1) m b u l c) :
    1 - ε.toReal ≤ K.adv B M (.fixed g) C n win := by
  have life : ∀ k m b u l (c : Config S), mean (fixed g ((K.life B c.log.pub k m b u l).serve M.answer c))
      (fun y => mean (fixed g (win B.name y.1 y.2)) fun a => ind (¬ a)) ≤ V k m b u l c := by
    intro k
    induction k with
    | zero => exact fun m b u l c => (mean_pure _ _).le.trans (zero m b u l c)
    | succ k ih =>
      intro m b u l c
      rw [Coordinator.life, Pg.serve_bind, fixed_bind, mean_bind]
      refine mean_le _ fun a ha => ?_
      have e : a.2.log.pub = c.log.pub := (plays_of_guarded (g := g) (K := K) (s := B.name) (M := M) _ _ c a ha).pub
      have r := succ k m b u l c a ha
      obtain ⟨⟨⟨t, b'⟩, u'⟩, c'⟩ := a
      dsimp only at e r ⊢
      rw [← mean_host_eq] at r
      rw [Pg.serve_bind, fixed_bind, mean_bind]
      dsimp only at r
      rw [e] at r
      refine le_trans (mean_mono _ fun y hy => ?_) r
      have e' := (Runs.support (z := (u', [], c')) (runs_inv (I := fun _ _ => True) (fun _ _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ _ _ => trivial) (K.lead c.log.pub B.name t m) b' _ trivial) y (by dsimp only; rw [e]; exact hy)).2
      obtain ⟨⟨⟨v, m'⟩, b'', u'', rs⟩, c''⟩ := y
      have q := ih m' b'' u'' (⟨t, rs, v⟩ :: l) c''
      rw [show c''.log.pub = c.log.pub from e'.trans e] at q
      exact q
  have key : fixed g (Not <$> M.game C (win B.name) (K.beside B n)) True ≤ ε := by
    rw [← mean_ind_true, fixed_map, mean_map, Model.game, Model.play, fixed_bind, fixed_bind, mean_bind, mean_bind]
    exact mean_le _ fun r hr => (life n _ _ _ _ (start C r)).trans (init r hr)
  have := ENNReal.toReal_mono hε key
  rw [← Env.Pr_fixed, Env.pr_not] at this
  unfold Coordinator.adv Model.adv
  linarith
end Common.Threshold.Rounds
