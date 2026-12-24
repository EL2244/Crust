import Common.Channels.Proof.Apart.Free
import Common.Channels.Proof.GlueIdeal
/-! # What a cut party commits to is never read -/
noncomputable section
namespace Common.Channels.Apart
open Classical Finset Function Common.Threshold Suite
variable {τ : Types} [LinearOrder τ.Id] {O β : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ} {bad : τ.Id → Prop} {i : τ.Id}
  {cut : Cut Γ} {cur : τ.Id → Option Γ.Proof} {b b' : Board ρ}

/-- The share of `j` at `a` does not count, and it never will. -/
def Hid (bad : τ.Id → Prop) (cut : Cut Γ) (cur : τ.Id → Option Γ.Proof) (b : Board ρ) (a : ρ.At) (j : τ.Id) : Prop :=
  Lonely bad cut j a ∧ b.counted a j = none ∧ ∀ e ∈ cur j, e.releases ≠ some a
/-- Two boards differ in such shares alone. -/
structure Veiled (bad : τ.Id → Prop) (cut : Cut Γ) (cur : τ.Id → Option Γ.Proof) (b b' : Board ρ) : Prop where
  rest : b' = { b with vowed := b'.vowed }
  some : ∀ a j, (b.vowed a j).isSome = (b'.vowed a j).isSome
  val : ∀ a j, b.vowed a j = b'.vowed a j ∨ Hid bad cut cur b a j
theorem Veiled.check (h : Veiled bad cut cur b b') (a) : b.check bad a = b'.check bad a := by
  rw [h.rest]
  simp only [Board.check, total]
  split_ifs with r
  · refine congrArg Option.some (sum_congr rfl fun j hj => ?_)
    rw [(h.val a j).resolve_right fun k => by have := r j hj; rw [k.2.1] at this; cases this]
  · rfl
theorem Veiled.passes (h : Veiled bad cut cur b b') (a) : b.Passes bad a ↔ b'.Passes bad a := by
  have : b'.counted = b.counted := by rw [h.rest]
  simp only [Board.Passes, h.check, this]
theorem Veiled.of (h : Veiled bad cut cur b b') {c c' : Board ρ} (e : c' = { c with vowed := c'.vowed }) (e₁ : c.vowed = b.vowed)
    (e₂ : c'.vowed = b'.vowed) (e₃ : c.counted = b.counted) : Veiled bad cut cur c c' :=
  ⟨e, by rw [e₁, e₂]; exact h.some, by rw [e₁, e₂]; simpa only [Hid, e₃] using h.val⟩
theorem Veiled.run (h : Veiled bad cut cur b b') (p : Looks ρ β) : Cp (fun r r' => r.1 = r'.1 ∧ Veiled bad cut cur r.2 r'.2 ∧ b.Like r.2)
    (lawWith (lookH bad) p b) (lawWith (lookH bad) p b') := by
  refine Cp.run (I := fun x y => Veiled bad cut cur x y ∧ b.Like x) (fun y c c' _ ⟨v, l⟩ => Coupled.pure ?_) (Only.all p) ⟨h, rfl, rfl, rfl, rfl⟩
  obtain ⟨V, rfl⟩ : ∃ V, c' = { c with vowed := V } := ⟨_, v.rest⟩
  cases y with
  | sum a => exact ⟨rfl, v, l⟩
  | check a => exact ⟨v.check a, v, l⟩
  | heads => exact ⟨rfl, v.of rfl rfl rfl rfl, l⟩
  | offer => exact ⟨rfl, v.of rfl rfl rfl rfl, l⟩
theorem Veiled.act (h : Veiled bad cut cur b b') (so : b.Sound) (us : ∀ e ∈ cur i, ∀ a ∈ e.releases, b.used i (ρ.ctx a.1)) {l : Γ.Local}
    {x x' : Act ρ ρ.V ρ.D} (al : Allowed (cur i) l x) (hx : x = x' ∨ ∃ a u δ, x = .commit a u ∧ x' = .commit a δ ∧ Lonely bad cut i a) :
    Veiled bad cut cur (b.act bad i x).2 (b'.act bad i x').2 := by
  obtain ⟨V, rfl⟩ : ∃ V, b' = { b with vowed := V } := ⟨_, h.rest⟩
  have commit (a u δ) (k : u = δ ∨ Lonely bad cut i a) :
      Veiled bad cut cur (b.act bad i (.commit a u)).2 (Board.act bad i (.commit a δ) { b with vowed := V }).2 := by
    simp only [Board.act]
    split_ifs with ok
    · refine ⟨rfl, fun a' j => ?_, fun a' j => ?_⟩ <;> dsimp only <;> by_cases c : a' = a ∧ j = i
      · rw [c.1, c.2, put_self, put_self]; rfl
      · rw [put_of_ne _ _ c, put_of_ne _ _ c]; exact h.some a' j
      · rw [c.1, c.2, put_self, put_self]
        refine k.imp (congrArg _) fun k => ⟨k, Option.not_isSome_iff_eq_none.1 fun s => ok.2 ((so a i).2 ((so a i).1 s)), fun e m r => ok.2 (us e m a r)⟩
      · rw [put_of_ne _ _ c, put_of_ne _ _ c]; exact h.val a' j
    · exact h.of rfl rfl rfl rfl
  rcases hx with rfl | ⟨a, u, δ, rfl, rfl, k⟩
  swap; · exact commit a u δ (.inr k)
  cases x with
  | send => exact h.of rfl rfl rfl rfl
  | commit a δ => exact commit a δ δ (.inl rfl)
  | follow => exact h.of rfl rfl rfl rfl
  | passes a =>
    simp only [Board.act, ← h.passes a]
    split_ifs
    exacts [h.of rfl rfl rfl rfl, h]
  | release a =>
    have s : (V a i).isSome = (b.vowed a i).isSome := (h.some a i).symm
    simp only [Board.act, s]
    split
    · split_ifs
      · refine ⟨rfl, h.some, fun a' j => (h.val a' j).imp_right fun k => ⟨k.1, (put_of_ne _ _ fun c => ?_).trans k.2.1, k.2.2⟩⟩
        obtain ⟨e, m, r⟩ := al.1
        exact k.2.2 e (c.2 ▸ m) (c.1 ▸ r)
      · exact h
    · exact h
theorem act_used (x : Act ρ ρ.V ρ.D) {j c} (h : b.used j c) : (b.act bad i x).2.used j c := by
  cases x <;> simp only [Board.act] <;> (repeat' split) <;> first | exact h | exact .inl h
theorem Board.Like.sound (l : b.Like b') (h : b.Sound) : b'.Sound := fun a j => l.2.2.1 ▸ l.2.1 ▸ l.2.2.2 ▸ h a j

variable (E : Env O RO)
/-- The states of both games. -/
structure Alike (bad : τ.Id → Prop) (x y : Wrap Γ × E.σ × IdealSt Γ) : Prop where
  wrap : x.1 = y.1
  env : x.2.1 = y.2.1
  sim : x.2.2.sim = y.2.2.sim
  cur : x.2.2.cur = y.2.2.cur
  veiled : Veiled bad x.1.1.cut x.2.2.cur x.2.2.board y.2.2.board
  tied : Tied x.2.2.sim.loc x.2.2.board
  sound : x.2.2.board.Sound
  used : ∀ j, ∀ e ∈ x.2.2.cur j, ∀ a ∈ e.releases, x.2.2.board.used j (ρ.ctx a.1)
theorem leaves_sim_hear (s : Sim Γ) (e) : Leaves (fun r => (∃ l, r.2.loc = update s.loc i l ∧ l.own = (s.loc i).own ∧ l.got = (s.loc i).got ∧
    l.used = (s.loc i).used) ∧ (r.1 → ∀ a ∈ e.releases, ((s.loc i).own a).isSome)) (s.hear bad i e) :=
  leaves_bind' (leaves_run bad s _ (leaves_hear i (s.loc i) e)) fun r h _ =>
    ⟨⟨_, congrArg (update · i _) h.2, h.1.1, h.1.2.1, h.1.2.2.1⟩, fun k a m => (h.1.2.2.2 k a m).1⟩
theorem emit_alike {n} {x x' : Act ρ ρ.V ρ.D} {h} {w : Wrap Γ} {u : E.σ} {s : IdealSt Γ} {b'} (f : Alike E bad (w, u, s) (w, u, ⟨s.sim, s.cur, b'⟩))
    (hx : x = x' ∨ ∃ a u δ, x = .commit a u ∧ x' = .commit a δ ∧ Lonely bad w.1.cut i a) : let go (x) :=
      (.ask (.inr (.emit i n x)) .ret : Channels.Around O RO Γ Γ.Msg) >>= fun m => (fun r => (r.1, r.2, w.2)) <$> remake bad i ((w.2 i).getD .none) w.1 h m
    Cp (fun r r' => r.1.1 = r'.1.1 ∧ Alike E bad (r.1.2, r.2) (r'.1.2, r'.2))
      (lawWith (beside E (idealCore bad)) (go x) (u, s)) (lawWith (beside E (idealCore bad)) (go x') (u, ⟨s.sim, s.cur, b'⟩)) := by
  intro go
  have same : (Allowed (s.cur i) (s.sim.loc i) x ↔ Allowed (s.cur i) (s.sim.loc i) x') ∧ x.head = x'.head := by
    rcases hx with rfl | ⟨a, _, _, rfl, rfl, -⟩ <;> exact ⟨Iff.rfl, rfl⟩
  have last {m s₁ b₁} (f : Alike E bad (w, u, s₁) (w, u, ⟨s₁.sim, s₁.cur, b₁⟩)) : Cp (fun r r' => r.1.1 = r'.1.1 ∧ Alike E bad (r.1.2, r.2) (r'.1.2, r'.2))
      ((remade bad i ((w.2 i).getD .none) w.1 h m).map fun z => ((z.1, z.2, w.2), u, s₁))
      ((remade bad i ((w.2 i).getD .none) w.1 h m).map fun z => ((z.1, z.2, w.2), u, (⟨s₁.sim, s₁.cur, b₁⟩ : IdealSt Γ))) :=
    Coupled.map ((Cp.left (Coupled.refl _) (remade_cut _ _ _ _)).imp fun z _ ⟨e, c⟩ => e ▸
      ⟨rfl, rfl, rfl, rfl, rfl, (show z.2.cut = _ from c) ▸ f.veiled, f.tied, f.sound, f.used⟩)
  by_cases c : bad i ∨ ¬ Allowed (s.cur i) (s.sim.loc i) x
  · simp only [go, lawWith_seq]
    erw [lawWith_call, lawWith_call]
    rw [beside, beside, idealCore, idealCore, if_pos c, if_pos (c.imp_right (mt same.1.2)), law_pure, law_pure, PMF.pure_map, PMF.pure_map, PMF.pure_bind, PMF.pure_bind]
    simp only [lawWith_map, law_remake, PMF.map_comp]
    exact last f
  obtain ⟨hi, al⟩ := not_or.1 c
  replace al := not_not.1 al
  simp only [go]
  rw [law_emit E hi n x h w u s al, law_emit E hi n x' h w u ⟨s.sim, s.cur, b'⟩ (same.1.1 al), ← same.2]
  refine ((((f.veiled.act f.sound (f.used i) al hx).run _)).left (lawWith_leaves (leaves_emit (bad := bad) (i := i) n f.tied x fun a k => ?_) _)).bind ?_
  · subst k
    obtain ⟨e, m, r⟩ := al.1
    rw [show s.cur i = some e from m]; exact r
  · rintro ⟨⟨m, s'⟩, b₁⟩ ⟨_, b₂⟩ ⟨⟨rfl, v, l⟩, t, -⟩
    exact last (s₁ := ⟨s', s.cur, b₁⟩) ⟨rfl, rfl, rfl, rfl, v, t.like l.2, Board.Like.sound l (f.sound.act x),
      fun j e m a r => l.2.2.2 ▸ act_used x (f.used j e m a r)⟩
theorem step (x : O ⊕ Call Γ) (l r) (f : Alike E bad l r) :
    Cp (fun a a' => a.1 = a'.1 ∧ Alike E bad a.2 a'.2) (layered E bad true x l) (layered E bad false x r) := by
  obtain ⟨w, u, s⟩ := l
  obtain ⟨_, _, _, _, b'⟩ := r
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := id f
  rcases x with y | (⟨i, e⟩ | ⟨i, n, x⟩ | ⟨c, y⟩) | p
  · refine Coupled.map ?_
    show Cp _ (PMF.bind (PMF.map _ _) _) (PMF.bind (PMF.map _ _) _)
    rw [PMF.bind_map, PMF.bind_map]
    exact Cp.same _ fun r => Coupled.pure ⟨rfl, rfl, rfl, rfl, rfl, f.veiled, f.tied, f.sound, f.used⟩
  · by_cases hi : bad i
    · refine Coupled.map ?_
      show Cp _ (PMF.bind (beside E (idealCore bad) (.inr (Core.hear i _)) _) _) (PMF.bind (beside E (idealCore bad) (.inr (Core.hear i _)) _) _)
      rw [beside, beside, idealCore, idealCore, if_pos hi, if_pos hi, law_pure, law_pure, PMF.pure_map, PMF.pure_map, PMF.pure_bind, PMF.pure_bind]
      exact Coupled.pure ⟨rfl, rfl, rfl, rfl, rfl, f.veiled, f.tied, f.sound, f.used⟩
    rw [layered_hear E _ hi, layered_hear E _ hi]
    refine Coupled.map (((f.veiled.run _).left (lawWith_leaves (leaves_sim_hear _ _) _)).imp ?_)
    rintro ⟨⟨ok, s'⟩, b₁⟩ ⟨_, b₂⟩ ⟨⟨rfl, v, l⟩, ⟨lo, e₁, e₂⟩, own⟩
    have ver : verdict bad b₂ (screen bad w.1.cut i e) ok = verdict bad b₁ (screen bad w.1.cut i e) ok := by simp only [verdict, v.passes]
    dsimp only at e₁ e₂ own l ⊢
    rw [ver]
    refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨v.rest, v.some, fun a j => (v.val a j).imp_right fun k => ⟨k.1, k.2.1, fun e' m r => ?_⟩⟩,
      (e₁ ▸ f.tied.set e₂).like l.2, Board.Like.sound l f.sound, fun j e' m a r => l.2.2.2 ▸ ?_⟩ <;> by_cases c : j = i
    · subst c
      simp only [update_self] at m; split_ifs at m
      · cases m; exact screen_releases r k.1
      · cases m
    · exact k.2.2 e' (by simpa only [update_of_ne c] using m) r
    · subst c
      simp only [update_self] at m; split_ifs at m with k
      · cases m; exact (f.sound a j).2 (((f.tied j).1 a).1 (own k.1 a r))
      · cases m
    · exact f.used j e' (by simpa only [update_of_ne c] using m) a r
  · refine Coupled.map ?_
    cases x with
    | commit a δ =>
      simp only [wrap, veil, Bool.false_eq_true, false_and, if_false, true_and, pure_bind]
      split_ifs with k
      · rw [bind_map_left, lawWith_sample_seq]
        exact dropL _ fun v => emit_alike E f (.inr ⟨a, v, δ, rfl, rfl, k⟩)
      · exact emit_alike E f (.inl rfl)
    | _ => exact emit_alike E f (.inl rfl)
  · refine Coupled.map ?_
    show Cp _ (PMF.bind (beside E (idealCore bad) (.inr (Core.prim c y)) _) _) (PMF.bind (beside E (idealCore bad) (.inr (Core.prim c y)) _) _)
    rw [beside, beside, idealCore, idealCore]
    split_ifs
    · rw [law_onBoard, law_onBoard, PMF.map_comp, PMF.map_comp, PMF.bind_map, PMF.bind_map]
      refine ((f.veiled.run _).left (lawWith_leaves (leaves_run bad s.sim c (leaves_true _)) _)).bind ?_
      rintro ⟨⟨a, s'⟩, b₁⟩ ⟨_, b₂⟩ ⟨⟨rfl, v, l⟩, -, e⟩
      exact Coupled.pure ⟨rfl, rfl, rfl, rfl, rfl, v, ((show s'.loc = _ from e) ▸ f.tied).like l.2, Board.Like.sound l f.sound,
        fun j e m a r => l.2.2.2 ▸ f.used j e m a r⟩
    · rw [law_pure, law_pure, PMF.pure_map, PMF.pure_map, PMF.pure_bind, PMF.pure_bind]
      exact Coupled.pure ⟨rfl, f⟩
  · exact Coupled.map (Coupled.pure ⟨rfl, rfl, rfl, rfl, rfl, ⟨f.veiled.rest, f.veiled.some, fun a j => (f.veiled.val a j).imp_right fun k =>
      ⟨k.1.mono p, k.2⟩⟩, f.tied, f.sound, f.used⟩)
theorem unseen : Unseen E Γ := fun bad Z => by
  refine mean_mono _ fun u _ => ?_
  simp only [wrapped, mean_lawWith_map, mean_lawWith_serve]
  refine (Cp.run (G := fun _ => True) (I := Alike E bad) (fun x l r _ f => step E x l r f) (Only.all Z) ?_ _ _
    (fun _ => ind_le_one _) fun a a' k => (congrArg ind k.1).le).trans_eq (by rw [one_mul, add_zero])
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, fun _ _ => rfl, fun _ _ => .inl rfl⟩, fun j => ⟨fun _ => Iff.rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩,
    fun _ _ => ⟨nofun, nofun⟩, fun _ _ => nofun⟩
end Common.Channels.Apart
