import Common.Channels.Proof.Twin
/-! # The game on random streams is the program around the parties' code -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite Prog
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {O α β : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ}
  {P : Protocol τ O RO ρ}

/-! ## The acts that a step lists -/
/-- Each release and each pass follows an accepted reply, and a release is listed once. -/
def Orderly (ok : Prop) (e : Γ.Proof) (t : List (Act ρ ρ.V ρ.D)) : Prop :=
  (∀ a, (.release a ∈ t → ok ∧ e.releases = some a) ∧ (.passes a ∈ t → ok ∧ e.passes = some a)) ∧
    t.Pairwise fun x y => ∀ a, x = .release a → y ≠ .release a
theorem Orderly.answer {ok : Prop} {e : Γ.Proof} {t} (h : Orderly ok e t) (y) : Orderly ok e (answer ok e y t).2 := by
  have add (y : Act ρ ρ.V ρ.D) (h1 : ∀ a, y = .release a → (ok ∧ e.releases = some a) ∧ .release a ∉ t)
      (h2 : ∀ a, y = .passes a → ok ∧ e.passes = some a) : Orderly ok e (t ++ [y]) := by
    refine ⟨fun a => ⟨fun m => ?_, fun m => ?_⟩, List.pairwise_append.2 ⟨h.2, List.pairwise_singleton _ _, ?_⟩⟩
    · exact (List.mem_append.1 m).elim (h.1 a).1 fun m => (h1 a (List.mem_singleton.1 m).symm).1
    · exact (List.mem_append.1 m).elim (h.1 a).2 fun m => h2 a (List.mem_singleton.1 m).symm
    · rintro x hx z hz a rfl rfl
      exact (h1 a (List.mem_singleton.1 hz).symm).2 hx
  cases y with
  | release a =>
    rw [Suite.answer]; split_ifs with c
    exacts [add _ (fun _ e => by cases e; exact ⟨⟨c.1, c.2.1⟩, c.2.2⟩) nofun, h]
  | passes a =>
    rw [Suite.answer]; split_ifs with c
    exacts [add _ nofun fun _ e => by cases e; exact c, h]
  | _ => exact add _ nofun nofun
theorem leaves_all {Q γ : Type} {R : Q → Type} (p : Prog Q R γ) : Leaves (fun _ => True) p := Leaves.of_forall (fun _ => trivial) p
theorem hear_got (i : τ.Id) (l : Γ.Local) (e : Γ.Proof) :
    Leaves (fun r => ∀ a, r.1 → e.releases = some a → r.2.got a = none) (hear i l e) := by
  cases e with
  | none => exact fun _ h => h.elim
  | commitments a L tags =>
    rw [hear]
    split
    · split_ifs with c
      · exact fun _ h => h.elim
      · exact Leaves.bind (leaves_all _) fun ok _ b _ e => by
          cases e; exact Option.not_isSome_iff_eq_none.1 fun g => c (.inr g)
    · exact fun _ h => h.elim
  | openings | passed => exact Leaves.of_forall (fun _ _ _ h => nomatch h) _
theorem emit_got (i : τ.Id) (n) (e : Γ.Proof) (l : Γ.Local) (x) (h : ∀ a, x ≠ .release a) :
    Leaves (fun r => r.2.got = l.got) (emit i n e l x) := by
  cases x with
  | send a x => rw [emit]; split_ifs; exacts [Leaves.map _ (Leaves.of_forall (fun _ => rfl) _), rfl]
  | commit a δ =>
    rw [emit]; split_ifs
    · exact Leaves.bind (leaves_all _) fun _ _ => Leaves.bind (leaves_all _) fun _ _ => Leaves.bind (leaves_all _) fun _ _ =>
        Leaves.bind (leaves_all _) fun _ _ => rfl
    · rfl
  | release a => exact absurd rfl (h a)
  | passes a =>
    have : (l.after i n e (.passes a : Act ρ ρ.V ρ.D)).got = l.got := by
      cases e <;> simp only [Local.after]
      split <;> rfl
    rw [emit]; split_ifs; exacts [Leaves.map _ (Leaves.of_forall (fun _ => this) _), this]
  | follow m => exact rfl
theorem emit_idle (i : τ.Id) (n) (e : Γ.Proof) (l : Γ.Local) (x) (h : ∀ a, x ≠ .release a ∧ x ≠ .passes a) :
    emit i n .none l x = emit i n e l x := by
  cases x with
  | release a => exact absurd rfl (h a).1
  | passes a => exact absurd rfl (h a).2
  | _ => rfl

/-! ## The three parts of a step -/
variable (E : Env O RO) (bad : τ.Id → Prop)
theorem run_law (s : RealSt Γ) (c) (p : Γ.Code β) : (s.run bad c p).law =
    (Draws.law (p.serve (onTab bad c) (s.net, s.tab))).map fun r => (r.1, { s with net := r.2.1, tab := r.2.2 }) :=
  Draws.law_map _ _
theorem emits (i : τ.Id) (hi : ¬ bad i) (n : ℕ) (ok : Prop) (e : Γ.Proof) (a : P.Shared) (u : E.σ) (acts) (s : RealSt Γ)
    (hc : s.cur i = if ok then some e else none) (hf : Orderly ok e acts) (hg : ∀ b, .release b ∈ acts → (s.loc i).got b = none) :
    Twin (fun x y => x.1.1.1 = y.1 ∧ x.1.2 = (a, y.2.2.net, y.2.2.tab) ∧ x.2 = y.2.1 ∧ y.2.2.loc = update s.loc i x.1.1.2)
      (lawWith E.answer ((P.code Γ (emitAll (emit i n e) acts (s.loc i))).serve ((On P Γ.random).link bad i) (a, s.net, s.tab)) u)
      (lawWith (beside E (realCore bad))
        (acts.mapM fun x => (.ask (.inr (.emit i n x)) .ret : Around O RO Γ Γ.Msg)) (u, s)) := by
  induction acts generalizing s with
  | nil => exact .pure ⟨rfl, rfl, rfl, (update_eq_self _ _).symm⟩
  | cons x xs ih =>
    have al : Allowed (s.cur i) (s.loc i) x := by
      cases x with
      | release b => have := (hf.1 b).1 List.mem_cons_self
                     exact ⟨⟨e, by rw [hc, if_pos this.1]; rfl, this.2⟩, hg b List.mem_cons_self⟩
      | passes b => have := (hf.1 b).2 List.mem_cons_self
                    exact ⟨e, by rw [hc, if_pos this.1]; rfl, this.2⟩
      | _ => trivial
    have ee : emit i n ((s.cur i).getD .none) (s.loc i) x = emit i n e (s.loc i) x := by
      rw [hc]; split_ifs with o
      · rfl
      · exact emit_idle i n e _ x fun b => ⟨fun c => o ((hf.1 b).1 (c ▸ List.mem_cons_self)).1,
          fun c => o ((hf.1 b).2 (c ▸ List.mem_cons_self)).1⟩
    have lv : Leaves (fun r => ∀ b, .release b ∈ xs → r.2.got b = none) (emit i n e (s.loc i) x) := by
      by_cases c : ∃ b, x = .release b
      · obtain ⟨b, rfl⟩ := c
        refine Leaves.of_forall (fun _ b' m => absurd ?_ ((List.pairwise_cons.1 hf.2).1 _ m b rfl)) _
        have := ((hf.1 b).1 List.mem_cons_self).2.symm.trans ((hf.1 b').1 (List.mem_cons_of_mem _ m)).2
        cases this; rfl
      · exact (emit_got i n e _ x fun b h => c ⟨b, h⟩).mono fun r h b m => h ▸ hg b (List.mem_cons_of_mem _ m)
    rw [emitAll, List.mapM_cons, Protocol.code, via_bind, serve_seq]
    refine Twin.seq (Rel := fun x y => x.1.1.1 = y.1 ∧ x.1.2 = (a, y.2.2.net, y.2.2.tab) ∧ x.2 = u ∧ y.2.1 = u ∧
      y.2.2.loc = update s.loc i x.1.1.2 ∧ y.2.2.cur = s.cur ∧ ∀ b, .release b ∈ xs → x.1.1.2.got b = none) ?_ ?_
    · refine Twin.congr (code_law E bad i (emit i n e (s.loc i) x) a (s.net, s.tab) u) (core_law E _ _ u s) ?_
      rw [realCore, if_neg (fun h => h.elim hi (· al)), ee, Draws.law_map, run_law,
        PMF.map_comp, PMF.map_comp]
      exact Twin.maps _ fun r hr => ⟨rfl, rfl, rfl, rfl, rfl, rfl, Draws.leaves (leaves_served lv _ _) r hr⟩
    · rintro ⟨⟨⟨m, l⟩, z⟩, u₁⟩ ⟨m', u₂, s'⟩ ⟨h1, h2, h3, h4, h5, h6, h7⟩
      dsimp only at h1 h2 h3 h4 h5 h6 h7 ⊢
      subst h1 h2 h3 h4
      have hl : s'.loc i = l := by rw [h5, update_self]
      rw [via_bind, serve_seq, ← Protocol.code, ← hl]
      refine Twin.seq (ih s' (h6 ▸ hc) ⟨fun b => ⟨fun m => (hf.1 b).1 (List.mem_cons_of_mem _ m),
        fun m => (hf.1 b).2 (List.mem_cons_of_mem _ m)⟩, (List.pairwise_cons.1 hf.2).2⟩ (hl ▸ h7)) ?_
      rintro x y ⟨k1, k2, k3, k4⟩
      exact .pure ⟨congrArg (m :: ·) k1, k2, k3, by rw [k4, h5, update_idem]⟩
theorem inners (i : τ.Id) (ok : Prop) (e : Γ.Proof) (s : RealSt Γ)
    (p : Prog ((O ⊕ P.Ask) ⊕ Act ρ ρ.V ρ.D) (Two (Two RO P.Ans) (Act.Ans ρ)) β) (a : P.Shared) (u : E.σ) :
    Twin (fun x y => x.1.1.1 = y.1.1 ∧ x.1.1.2 = y.1.2.1 ∧ Orderly ok e y.1.2.1 ∧ x.1.2 = (y.1.2.2, s.net, s.tab) ∧ y.2 = (x.2, s))
      (lawWith E.answer ((p.serve (P.inStep Γ (fun x => call x) ok e) []).serve ((On P Γ.random).link bad i) (a, s.net, s.tab)) u)
      (lawWith (beside E (realCore bad)) (p.serve (inner bad P i ok e) ([], a)) (u, s)) := by
  rw [serve_serve_pair, lawWith_map, ← PMF.map_id (lawWith (beside E (realCore bad)) _ _)]
  intro F F' hF
  rw [mean_map, mean_map]
  refine Twin.serve (Inv := fun (x : _ × (On P Γ.random).Shared) u₁ y v => x.1 = y.1 ∧ Orderly ok e y.1 ∧
    x.2 = (y.2, s.net, s.tab) ∧ v = (u₁, s)) ?_ p ⟨rfl, ⟨fun _ => ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h List.not_mem_nil⟩, .nil⟩, rfl, rfl⟩ _ _
    fun x y r => hF _ _ ⟨r.1, r.2⟩
  rintro x ⟨t, z⟩ u₁ ⟨t', a'⟩ v ⟨h1, h2, h3, rfl⟩
  dsimp only at h1 h2 h3
  subst h1 h3
  rcases x with (x | x) | x
  · refine Twin.congr (q := (E.answer x u₁).map fun r => ((r.1, t, a', s.net, s.tab), r.2))
      (q' := (E.answer x u₁).map fun r => ((r.1, t, a'), r.2, s)) ?_ ?_ (Twin.maps _ fun _ _ => ⟨rfl, rfl, h2, rfl, rfl⟩)
    · rfl
    · show ((E.answer x u₁).map _).bind _ = _
      rw [PMF.bind_map]; rfl
  · refine Twin.congr (q := (lawWith E.answer (P.ideal bad (some i) x a') u₁).map fun r => ((r.1.1, t, r.1.2, s.net, s.tab), r.2))
      (q' := (lawWith E.answer (P.ideal bad (some i) x a') u₁).map fun r => ((r.1.1, t, r.1.2), r.2, s)) ?_ ?_
      (Twin.maps _ fun _ _ => ⟨rfl, rfl, h2, rfl, rfl⟩)
    · show lawWith E.answer (_ <$> Prog.bind (_ <$> (P.ideal bad (some i) x a').via call) _) u₁ = _
      rw [via_self, Prog.bind_map', lawWith_map]
      erw [lawWith_map]
      rw [PMF.map_comp]; rfl
    · rw [inner, lawWith_map, lift_law, PMF.map_comp]; rfl
  · exact .pure ⟨rfl, rfl, h2.answer x, rfl, rfl⟩

/-! ## The whole game -/
variable (C : Finset τ.Id) (M : Model P.onBoard)
def Linked (g : Config (On P (Γ.random : Γ.Source O RO))) (u : E.σ) (o : Outer P) (v : E.σ × RealSt Γ) : Prop :=
  plain g.log = o.log ∧ g.log.Corrupt = (· ∈ C) ∧ (∀ i, g.state i = (o.state i, v.2.loc i)) ∧
    g.shared = (o.shared, v.2.net, v.2.tab) ∧ v.1 = u
theorem started_plain {O' : Type} {RO' : O' → Type} {ora : (x : O) → Prog O' RO' (RO x)} {src : Γ.Source O' RO'}
    (w : Log (P.onWire Γ ora src)) (i n t) : (plain w).Started i n t ↔ w.Started i n t := by
  simp only [Log.Started, plain, List.mem_map]
  refine ⟨fun ⟨o, m, e, h, c⟩ => ?_, fun ⟨o, m, h⟩ => ⟨_, _, _, h, rfl⟩⟩
  rcases e with ⟨_, _, _ | _, _, _⟩ | _ <;> cases c
  exact ⟨_, _, h⟩
theorem moves (x : Move (Real P Γ)) (g u o v) (h : Linked E C g u o v) :
    Twin (fun a b => a.1.1 = b.1.1 ∧ Linked E C a.1.2 a.2 b.1.2 b.2) (lawWith E.answer ((carry x).serve (wired M).answer g) u)
      (lawWith (beside E (realCore (· ∈ C))) (outer (· ∈ C) M x o) v) := by
  obtain ⟨w, st, z⟩ := g; obtain ⟨u', s⟩ := v
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  subst h4 h5
  have keep (u₁ : E.σ) : Linked E C ⟨w, st, o.shared, s.net, s.tab⟩ u₁ o (u₁, s) := ⟨h1, h2, h3, rfl, rfl⟩
  rcases x with x | ⟨i, n, x⟩ | i | ⟨c, x | x⟩
  · refine Twin.congr (q := (E.answer x u').map fun r => ((r.1, _), r.2)) (q' := (E.answer x u').map fun r => ((r.1, o), r.2, s))
      rfl ?_ (Twin.maps _ fun r _ => ⟨rfl, keep _⟩)
    show ((E.answer x u').map _).bind _ = _
    rw [PMF.bind_map]; rfl
  · rw [carry_step, Model.answer, outer]
    have c : (¬ w.Corrupt i ∧ (wired M).allows w i n x ∧ (x.isLeft → ∀ t, ¬ w.Started i n t)) ↔
        (¬ i ∈ C ∧ M.allows o.log i n (x.map id (·.1)) ∧ (x.isLeft → ∀ t, ¬ o.log.Started i n t)) := by
      simp only [h2, wired, ← h1, started_plain]
    by_cases a : ¬ i ∈ C ∧ M.allows o.log i n (x.map id (·.1)) ∧ (x.isLeft → ∀ t, ¬ o.log.Started i n t)
    swap
    · rw [if_neg (mt c.1 a), if_neg a]; exact .pure ⟨rfl, keep _⟩
    rw [if_pos (c.2 a), if_pos a, lawWith_sample_seq, lawWith_sample_seq]
    refine (Twin.same _).bind ?_
    rintro k _ rfl
    dsimp only
    rw [h2, h3 i]
    erw [serve_seq, LawfulMonad.bind_assoc]
    generalize x.elim (fun _ => Proof.none) (·.2) = e
    refine Twin.seq (Rel := fun x y => x.1.1.1 = y.1 ∧ x.1.2 = (o.shared, y.2.2.net, y.2.2.tab) ∧ x.2 = y.2.1 ∧
      y.2.2.loc = update s.loc i x.1.1.2 ∧ y.2.2.cur i = (if y.1 then some e else none) ∧
      ∀ b, y.1 → e.releases = some b → x.1.1.2.got b = none) ?_ ?_
    · refine Twin.congr (code_law E _ i (hear i (s.loc i) e) o.shared (s.net, s.tab) u') (core_law E _ _ u' s) ?_
      rw [realCore, if_neg a.1, Draws.law_map, run_law, PMF.map_comp, PMF.map_comp]
      exact Twin.maps _ fun r hr => ⟨rfl, rfl, rfl, rfl, update_self .., Draws.leaves (leaves_served (hear_got i _ e) _ _) r hr⟩
    rintro ⟨⟨⟨ok, l⟩, z⟩, u₁⟩ ⟨ok', u₂, s₁⟩ ⟨k1, k2, k3, k4, k5, k6⟩
    dsimp only at k1 k2 k3 k4 k5 k6 ⊢
    subst k1 k2 k3
    erw [serve_seq, LawfulMonad.bind_assoc]
    refine Twin.seq (inners E _ i ok e s₁ _ o.shared u₁) ?_
    rintro ⟨⟨⟨y, t⟩, z⟩, u₃⟩ ⟨⟨y', t', a'⟩, v⟩ ⟨j1, j2, j3, j4, j5⟩
    dsimp only at j1 j2 j3 j4 j5 ⊢
    subst j1 j2 j4 j5
    have hl : s₁.loc i = l := by rw [k4, update_self]
    erw [serve_seq, LawfulMonad.bind_assoc]
    rw [← hl]
    refine Twin.seq (emits E _ i a.1 n ok e a' u₃ t s₁ k5 j3 fun b m => hl ▸ k6 b (j3.1 b |>.1 m).1 (j3.1 b |>.1 m).2) ?_
    rintro ⟨⟨⟨ms, l'⟩, z⟩, u₄⟩ ⟨ms', u₅, s₂⟩ ⟨i1, i2, i3, i4⟩
    dsimp only at i1 i2 i3 i4 ⊢
    subst i1 i2 i3
    refine .pure ⟨rfl, ?_, ?_, fun j => ?_, rfl, rfl⟩
    · rw [← h1]; rfl
    · rw [← h2]; funext j; simp [Log.Corrupt, Log.add]
    · dsimp only
      rw [i4, k4, update_idem]
      by_cases e : j = i
      · subst e; simp only [update_self]
      · simp only [update_of_ne e]
        exact (@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e _ _).trans (h3 j)
  · exact .pure ⟨rfl, keep _⟩
  · rw [carry_ideal, Model.answer, outer, h2]
    split_ifs
    · refine Twin.congr (q := (lawWith E.answer (P.ideal (· ∈ C) c x o.shared) u').map fun r =>
          ((some r.1.1, ⟨w, st, r.1.2, s.net, s.tab⟩), r.2))
        (q' := (lawWith E.answer (P.ideal (· ∈ C) c x o.shared) u').map fun r => ((some r.1.1, { o with shared := r.1.2 }), r.2, s))
        ?_ ?_ (Twin.maps _ fun _ _ => ⟨rfl, h1, h2, h3, rfl, rfl⟩)
      · show lawWith E.answer (_ <$> _ <$> (P.ideal _ c x o.shared).via call) u' = _
        rw [via_self, Functor.map_map, lawWith_map]; rfl
      · rw [lawWith_map, lift_law, PMF.map_comp]; rfl
    · exact .pure ⟨rfl, keep _⟩
  · rw [carry_ideal, Model.answer, outer, h2]
    split_ifs with a
    · refine Twin.congr (q := (Draws.law (onTab (· ∈ C) c x (s.net, s.tab))).map fun r =>
          ((some r.1, ⟨w, st, o.shared, r.2⟩), u'))
        (q' := (Draws.law (onTab (· ∈ C) c x (s.net, s.tab))).map fun r =>
          ((some r.1, o), u', { s with net := r.2.1, tab := r.2.2 })) ?_ ?_ (Twin.maps _ fun _ _ => ⟨rfl, h1, h2, h3, rfl, rfl⟩)
      · show lawWith E.answer (_ <$> _ <$> Suite.serve Γ.random _ c x (s.net, s.tab)) u' = _
        erw [serve_draws, Functor.map_map, lawWith_map, draws_law, PMF.map_comp]; rfl
      · show ((realCore _ (.prim c x) s).law.map _).bind _ = _
        rw [realCore, if_pos a, run_law, show (Prog.ask x .ret : Γ.Code _).serve (onTab (· ∈ C) c) (s.net, s.tab) = _ from
            bind_pure (onTab (· ∈ C) c x (s.net, s.tab)), PMF.map_comp,
          PMF.bind_map]; rfl
    · exact .pure ⟨rfl, keep _⟩
theorem glueReal (win : LogGoal P α) (A : Adversary (Real P Γ) α) : GlueReal M E C win A := by
  have k : (keeps fun _ => unif Γ.Stream) = byHost (Γ.random : Γ.Source O RO) := by
    funext c T; rcases c with c | c
    · rfl
    · show _ = lookup T c
      unfold keeps lookup; dsimp only; cases T c <;> rfl
  rw [GlueReal, aside, k]
  refine Eq.trans (congrArg (E.law · True) (open_src Γ.random M C win A)) ?_
  rw [Env.law_true, chance]
  refine mean_congr _ fun u _ => ?_
  refine (?_ : Twin (fun a b => a.1 = b.1) _ _) _ _ fun a b e => by rw [e]
  show Twin _ (lawWith E.answer (((_ <$> P.setup.via call) >>= _) >>= _) u) (lawWith _ (lift P.setup >>= _) _)
  rw [via_self, bind_map_left, LawfulMonad.bind_assoc]
  refine Twin.seq (Rel := fun a b => b = (a.1, a.2, .init)) ?_ ?_
  · rw [lift_law, ← PMF.map_id (lawWith E.answer P.setup u), PMF.map_comp]
    exact Twin.maps _ fun _ _ => rfl
  rintro ⟨⟨pub, st, sh⟩, u₁⟩ _ rfl
  dsimp only
  rw [serve_via, show (fun i => @ite _ (i ∈ C) (@Finset.decidableMem _ (fun a b => propDecidable (a = b)) i C) (some (st i, Local.init Γ)) none) =
    fun i => if i ∈ C then some (st i, Local.init Γ) else none from funext fun _ => by congr]
  refine Twin.seq (Twin.serve (Inv := Linked E C) (moves E C M) _ ⟨?_, ?_, fun _ => rfl, rfl, rfl⟩) ?_
  · simp only [plain, List.map_map]; rfl
  · funext i; simp [Log.Corrupt]
  rintro ⟨⟨a, g⟩, u₂⟩ ⟨⟨a', o⟩, u₃, s⟩ ⟨h0, h1, -, -, -, h5⟩
  dsimp only at h0 h1 h5 ⊢
  subst h0 h5
  rw [LogGoal.onWire, h1, lift_law, show (win a o.log).via (fun x => call x) = _ from via_self _,
    ← PMF.map_id (lawWith E.answer _ u₃), PMF.map_comp]
  exact Twin.maps _ fun _ _ => rfl
end Common.Channels
