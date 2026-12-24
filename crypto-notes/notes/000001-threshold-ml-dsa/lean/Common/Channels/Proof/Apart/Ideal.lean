import Common.Channels.Proof.Apart.Free
import Common.Channels.Proof.GlueIdeal
/-! # The game over the board with the simulator for cut sides is the program around the ideal host, behind the layer -/
noncomputable section
namespace Common.Channels.Apart
open Classical Finset Function Common.Threshold Suite
variable {τ : Types} [LinearOrder τ.Id] {O α β : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ} {bad : τ.Id → Prop} {i : τ.Id}
  (E : Env O RO)

/-- The calls that the layer passes on as they are. -/
def Straight : O ⊕ Core Γ → Prop | .inr (.hear ..) | .inr (.emit ..) => False | _ => True
theorem law_raise (fresh) {p : Channels.Around O RO Γ β} (hp : Only Straight p) (w : Wrap Γ) (z : E.σ × IdealSt Γ) :
    lawWith (layered E bad fresh) (raise p) (w, z) = (lawWith (beside E (idealCore bad)) p z).map fun r => (r.1, w, r.2) := by
  induction p generalizing z with
  | ret a => exact (PMF.pure_map (fun r : β × E.σ × IdealSt Γ => (r.1, w, r.2)) (a, z)).symm
  | draw d k ih => rw [lawWith, PMF.map_bind]; exact congrArg _ (funext fun a => ih a (hp a) z)
  | ask x k ih =>
    rw [lawWith, PMF.map_bind, ← funext fun r : Two RO Core.Ans x × E.σ × IdealSt Γ => ih r.1 (hp.2 r.1) r.2]
    rcases x with y | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨c, y⟩
    rotate_left; · exact hp.1.elim
    · exact hp.1.elim
    all_goals
      show PMF.bind (PMF.map _ (PMF.bind _ _)) _ = _
      rw [PMF.bind_map, PMF.bind_bind]
      exact congrArg _ (funext fun r => PMF.pure_bind ..)
theorem straight_lift (p : Prog O RO β) : Only Straight (lift p : Channels.Around O RO Γ β) := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ⟨trivial, ih⟩
theorem emit_phase (hi : ¬ bad i) (n : ℕ) (e : Γ.Proof) (u : E.σ) (bR : Board ρ) :
    ∀ (t : List (Act ρ ρ.V ρ.D)) (w : Wrap Γ) (s : IdealSt Γ), w.2 i = s.cur i → Fine (s.cur i) e (s.sim.loc i) t → Tied s.sim.loc s.board →
      s.board.Sound → (s.board.acts bad i t).Like bR →
      Cp (fun r r' => r.1 = r'.1.1 ∧ r.2.2.1 = u ∧ (r.2.2.2.sim, r.2.1.1) = r'.1.2 ∧ r'.2 = bR ∧ r.2.2.2.board.Like bR ∧
          Tied r.2.2.2.sim.loc r.2.2.2.board ∧ r.2.2.2.board.Sound)
        (lawWith (layered E bad false) (raise (t.mapM fun a => (.ask (.inr (.emit i n a)) .ret : Channels.Around O RO Γ Γ.Msg))) (w, u, s))
        (lawWith (lookH bad) (emitAll (emit bad i n e) (t.map (Act.head ρ)) (s.sim, w.1)) bR)
  | [], w, s, _, _, ht, hs, hl => Coupled.pure ⟨rfl, rfl, rfl, rfl, hl, ht, hs⟩
  | x :: t, w, s, hw, hf, ht, hs, hl => by
    have al : Allowed (s.cur i) (s.sim.loc i) x := by
      cases x with
      | release a => exact ⟨⟨e, (hf.release a (.head _)).1, (hf.release a (.head _)).2.1⟩, (hf.release a (.head _)).2.2⟩
      | passes a => exact ⟨e, (hf.passes a (.head _)).1, (hf.passes a (.head _)).2⟩
      | _ => trivial
    have cur : (s.cur i).getD .none = e ∨ ∀ a, x ≠ .release a ∧ x ≠ .passes a := by
      by_cases c : s.cur i = some e
      · exact .inl (by rw [c]; rfl)
      · exact .inr fun a => ⟨fun k => c (hf.release a (k ▸ .head _)).1, fun k => c (hf.passes a (k ▸ .head _)).1⟩
    let b1 := (s.board.act bad i x).2
    have agree (y : Look ρ) (hy : Needs i x.head y) : b1.look bad y = ((bR.look bad y).1, b1) ∧ (bR.look bad y).2 = bR := by
      cases x with
      | send a v =>
        obtain ⟨m, rfl⟩ := hy
        have : (b1.sent a i).isSome := by
          simp only [b1, Board.act]
          split_ifs with k
          · rw [put_self]; rfl
          · exact Option.isSome_iff_ne_none.2 fun z => k ⟨m, z⟩
        exact ⟨by simp only [Board.look, ← hl.1, acts_cons, acts_sent t this, b1], rfl⟩
      | release a =>
        obtain rfl : y = .check a := hy
        have no : .release a ∉ t := fun k => (List.pairwise_cons.1 hf.once).1 _ k a rfl rfl
        refine ⟨Prod.ext ?_ rfl, rfl⟩
        show b1.check bad a = bR.check bad a
        rw [← acts_check (i := i) t (hs.act _) no]
        simp only [Board.check, ← hl.2.1, ← hl.2.2.1, acts_cons]
      | _ => exact hy.elim
    have one : Cp (fun r r' => r.1 = r'.1 ∧ r.2 = b1 ∧ r'.2 = bR) (lawWith (lookH bad) (s.sim.emit bad i n e x.head) b1)
        (lawWith (lookH bad) (s.sim.emit bad i n e x.head) bR) :=
      Cp.run (I := fun p q => p = b1 ∧ q = bR) (fun y p q hy ⟨hp, hq⟩ => by
        subst hp hq
        exact Coupled.pure ⟨by rw [(agree y hy).1], by rw [(agree y hy).1], (agree y hy).2⟩)
        (only_emit n e s.sim x.head) ⟨rfl, rfl⟩
    have two := one.left (lawWith_leaves (leaves_emit (bad := bad) (i := i) n ht x fun a k => (hf.release a (k ▸ .head _)).2.1) b1)
    have lhs : layered E bad false (.inr (.inl (.emit i n x))) (w, u, s) = (lawWith (lookH bad) (s.sim.emit bad i n e x.head) b1).bind fun r =>
        (remade bad i e w.1 x.head r.1.1).map fun z => (z.1, (z.2, w.2), u, ⟨r.1.2, s.cur, r.2⟩) := by
      have v : veil (Q := O ⊕ Core Γ) (R := Two RO Core.Ans) bad false w.1.cut i x = pure x := by cases x <;> simp [veil]
      rw [layered, under, wrap, v, pure_bind, law_emit E hi n x _ w u s al, emit_reply n _ e _ _ cur, PMF.map_bind]
      refine congrArg _ (funext fun r => ?_)
      rw [hw, remade_reply _ x _ (cur.imp_right fun k a => (k a).2), PMF.map_comp]; rfl
    rw [List.mapM_cons, List.map_cons, emitAll, raise, via_bind, lawWith_seq, lawWith_seq, emit, lawWith_seq]
    erw [lawWith_call]
    rw [lhs, PMF.bind_bind, PMF.bind_bind]
    refine two.bind fun r r' ⟨⟨e1, e2, e3⟩, e4, e5⟩ => ?_
    obtain ⟨⟨m, s'⟩, b⟩ := r
    obtain ⟨_, _⟩ := r'
    dsimp only at e1 e2 e3 e4 e5
    subst e1 e2 e3
    simp only [lawWith_map, law_remake, PMF.map_comp, PMF.bind_map]
    refine Cp.same _ fun z => ?_
    simp only [comp_apply, lawWith_seq, via_bind]
    refine (emit_phase hi n e u _ t (z.2, w.2) ⟨s', s.cur, b1⟩ hw ⟨fun a k => ?_, fun a k => hf.passes a (.tail _ k),
      (List.pairwise_cons.1 hf.once).2⟩ e4 (hs.act x) hl).bind fun r r' k => ?_
    · have := hf.release a (.tail _ k)
      exact ⟨this.1, this.2.1, (e5 a fun c => (List.pairwise_cons.1 hf.once).1 _ k a c rfl).trans this.2.2⟩
    · exact Coupled.pure ⟨congrArg _ k.1, k.2⟩

variable {P : Protocol τ O RO ρ} (M : Model P.onBoard)
/-- The states of the two games fit. -/
def Fits (bad : τ.Id → Prop) (x : Outer P × Wrap Γ × E.σ × IdealSt Γ) (y : (Sim Γ × Extra Γ) × Config P.onBoard × E.σ) : Prop :=
  Fit E bad (x.1, x.2.2) (y.1.1, y.2) ∧ x.2.1.1 = y.1.2
theorem inner_screen {v : Prop} {e e' : Γ.Proof} (h : v → e = e') : inner (RO := RO) bad P i v e = inner bad P i v e' := by
  funext y t
  rcases y with (y | y) | y
  any_goals rfl
  by_cases c : v
  · rw [h c]
  · cases y <;> simp only [inner, Suite.answer, c, false_and, if_false]
theorem straight_inner (v) (e : Γ.Proof) (p : Prog ((O ⊕ P.Ask) ⊕ Act ρ ρ.V ρ.D) (Two (Two RO P.Ans) (Act.Ans ρ)) β) (t) :
    Only Straight (p.serve (inner bad P i v e) t) := Only.serve (fun y t => by
  rcases y with (y | y) | y
  exacts [⟨trivial, fun _ => trivial⟩, (straight_lift _).map _, trivial]) p t
theorem step_move {m : ℕ} (hm : ∀ i k x c s, (P.step i k x c s).Calls Sum.isRight m) (i n x) (g : Outer P) (w : Wrap Γ) (u : E.σ) (s : IdealSt Γ)
    (b : Board ρ) (f : Fit E bad (g, u, s) (s.sim, ⟨g.log, g.state, g.shared, b⟩, u)) :
    Cp (fun r r' => r.1.1 = r'.1.1 ∧ Fits E bad (r.1.2, r.2) (r'.1.2, r'.2))
      (lawWith (layered E bad false) (outer bad M (.inl (.step i n x)) g) (w, u, s))
      (lawWith (under E.answer M.answer) (answer bad m (.inl (.step i n x)) (s.sim, w.1)) (⟨g.log, g.state, g.shared, b⟩, u)) := by
  have hc : g.log.Corrupt = bad := f.corrupt
  have left : (x.map id (·.1)).isLeft = x.isLeft := by cases x <;> rfl
  simp only [outer, Channels.outer, answer, lawWith_seq, law_looking M E _ ⟨g.log, g.state, g.shared, b⟩ u hc, PMF.bind_map, comp_def, ask_law]
  split_ifs with go
  · have hi := go.1
    simp only [raise, via_bind, via_sample, lawWith_seq, lawWith_sample, PMF.bind_map, comp_def]
    erw [lawWith_call]
    rw [PMF.bind_comm, layered_hear E _ hi, PMF.bind_map]
    generalize he : x.elim (fun _ => Proof.none) (·.2) = e
    have scr : ∀ r ∈ (lawWith (lookH bad) (s.sim.hear bad i (screen bad w.1.cut i e)) s.board).support, r.1.1 → e = screen bad w.1.cut i e := by
      rcases screen_cases (bad := bad) (i := i) w.1.cut e with k | ⟨k, -⟩ <;> rw [k]
      exacts [fun r hr ok => absurd ok (lawWith_leaves (hear_none _) _ r hr), fun _ _ _ => rfl]
    generalize screen bad w.1.cut i e = e' at scr
    refine ((hear_phase _ s.sim f.like f.tied f.sound).left scr).bind ?_
    rintro ⟨⟨ok, s'⟩, b1⟩ ⟨_, b2⟩ ⟨⟨rfl, rd, lk, ho, hl, hh, td, so, gt⟩, sc⟩
    dsimp only at rd lk ho hl hh td so gt sc
    simp only [comp_def, under, Model.answer, hc, left, if_pos go, lawWith_seq, lawWith_sample, PMF.bind_map, PMF.map_bind,
      PMF.bind_bind]
    refine Cp.same _ fun c => ?_
    rw [inner_screen (e' := e') fun v => sc v.1, ← raise, law_raise E _ (straight_inner ..), PMF.bind_map]
    refine ((step_phase E hi rd (hh.trans f.heads) _ _ u _).left (lawWith_leaves (inner_length _ i _ _ (hm ..) _) _)).bind ?_
    rintro ⟨⟨⟨y, st⟩, t, z⟩, w'⟩ ⟨⟨y', z', b3⟩, u'⟩ ⟨⟨e1, e2, e3, e4, ls⟩, len⟩
    dsimp only at ls e1 e2 e3 e4 len
    subst e1 e2 e3 e4
    obtain ⟨out, notes⟩ := y
    have pu {Q σ γ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (a : γ) (s : σ) :
      lawWith h (pure a) s = PMF.pure (a, s) := rfl
    simp only [pu, PMF.pure_bind, lawWith_seq, comp_def, via_bind]
    rw [law_looking M E (bad := bad) _ _ u' ((corrupt_add ..).trans hc), PMF.bind_map, lawWith_seq, look, ask_law, lookH,
      PMF.pure_bind]
    simp only [Board.look, ls.heads]
    rw [List.take_of_length_le (by simpa using len)]
    refine (emit_phase E hi n _ u' _ t _ _ (by simp only [update_self]) ⟨fun a k => ?_, fun a k => ?_, ls.once⟩ td so (lk.acts t ho hl)).bind ?_
    · have := ls.release a k
      exact ⟨by simp only [update_self, if_pos this.1], this.2.1, gt this.1.1 a this.2.1⟩
    · have := ls.passes a k
      exact ⟨by simp only [update_self, if_pos this.1], this.2⟩
    · rintro ⟨ms, w'', _, s''⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, rfl, rfl, rfl, k1, k2, k3⟩
      exact Coupled.pure ⟨rfl, ⟨rfl, rfl, by dsimp only; congr!, rfl, rfl, k1, rfl, k2, k3, (corrupt_add ..).trans hc⟩, rfl⟩
  · refine Cp.drop _ fun r hr => ?_
    have k := look_keeps f.heads _ r hr
    simp only [under, Model.answer, hc, left, if_neg go]
    show Cp _ (PMF.pure _) (PMF.bind (PMF.map _ (PMF.pure _)) _)
    rw [PMF.pure_map, PMF.pure_bind]
    exact Coupled.pure ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, f.like.trans k.1, k.2, f.tied, f.sound, hc⟩, rfl⟩
theorem move {m : ℕ} (hm : ∀ i k x c s, (P.step i k x c s).Calls Sum.isRight m) (x : Move (Real P Γ) ⊕ Cut Γ) (l r) (f : Fits E bad l r) :
    Cp (fun a a' => a.1 = a'.1 ∧ Fits E bad a.2 a'.2) (under (layered E bad false) (outer bad M) x l)
      (under (under E.answer M.answer) (answer bad m) x r) := by
  obtain ⟨g, w, u, s⟩ := l
  obtain ⟨⟨_, _⟩, ⟨_, _, _, b⟩, _⟩ := r
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, -⟩, rfl⟩ := id f
  have old (x : Move (Real P Γ)) (h : Only Straight (Channels.outer bad M x g))
      (e : answer bad m (.inl x) (s.sim, w.1) = (fun r => (r.1, r.2, w.1)) <$> Sim.answer bad m x s.sim) :
      Cp (fun a a' => a.1 = a'.1 ∧ Fits E bad a.2 a'.2) (under (layered E bad false) (outer bad M) (.inl x) (g, w, u, s))
        (under (under E.answer M.answer) (answer bad m) (.inl x) ((s.sim, w.1), ⟨g.log, g.state, g.shared, b⟩, u)) := by
    rw [under, under, outer, law_raise E _ h, e, lawWith_map, PMF.map_comp, PMF.map_comp]
    exact Coupled.map (Cp.imp (Channels.move M E hm x (g, u, s) (s.sim, ⟨g.log, g.state, g.shared, b⟩, u) f.1).of_map fun _ _ k => ⟨k.1, k.2, rfl⟩)
  rcases x with (x | ⟨i, n, x⟩ | i | ⟨c, y | y⟩) | p
  · exact old _ ⟨trivial, fun _ => trivial⟩ rfl
  · exact Coupled.map (step_move E M hm i n x g w u s b f.1)
  · exact old _ trivial rfl
  · refine old _ ?_ rfl
    rw [Channels.outer]; split_ifs; exacts [(straight_lift _).map _, trivial]
  · refine old _ ?_ rfl
    rw [Channels.outer]; split_ifs; exacts [⟨trivial, fun _ => trivial⟩, trivial]
  · refine Coupled.map ?_
    show Cp _ (PMF.bind (PMF.map _ (PMF.pure _)) _) (PMF.pure _)
    rw [PMF.pure_map, PMF.pure_bind]
    exact Coupled.pure ⟨rfl, f.1, rfl⟩

theorem glueIdeal (C : Finset τ.Id) (win : LogGoal P α) (A : Cutter P Γ α) : GlueIdeal M E C win A := by
  intro m hm
  rw [chance, Env.law_true]
  refine mean_mono _ fun u _ => ?_
  rw [wrapped, mean_lawWith_map, mean_lawWith_serve]
  simp only [around, Model.game, Model.play, bind_assoc, mean_lawWith_seq, law_raise E _ (straight_lift _), law_lift, mean_map, mean_lawWith_map]
  refine mean_mono _ fun ⟨⟨pub, state, shared⟩, u'⟩ _ => ?_
  have bd : (fun i => (if i ∈ C then some (state i) else none).isSome = true) = (· ∈ C) := funext fun i => by
    split_ifs <;> simp [*]
  have ar : (fun i => (if i ∈ C then some (state i) else none).map (·, Local.init Γ)) =
      fun i => if i ∈ C then some (state i, Local.init Γ) else none := funext fun i => by split_ifs <;> rfl
  simp only [simulator, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_pure, bd, ar]
  refine (Cp.run (G := fun _ => True) (I := Fits E (· ∈ C)) (fun x l r _ f => move E M hm x l r f) (Only.all _) ?_ _ _
    (fun _ => mean_le_one _ fun _ => ind_le_one _) fun a a' k => ?_).trans_eq (by rw [one_mul, add_zero])
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, fun j => ⟨fun _ => Iff.rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩,
      fun _ _ => ⟨nofun, nofun⟩, funext fun j => by simp [Log.Corrupt]⟩, rfl⟩
  · obtain ⟨a, g, w, u, s⟩ := a
    have e1 : u = _ := k.2.1.env
    have e2 : g.log = _ := k.2.1.log
    rw [LogGoal.onBoard, law_lift, mean_map, ← k.1, ← e1, ← e2]
end Common.Channels.Apart
