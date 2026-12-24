import Common.Hops.Proof.PassWeigh
import Common.OracleGames.Proof.RulePass
/-! # The relay that a layer makes between frames -/
noncomputable section
namespace Common.Hop.Pass
open Classical Function
variable {I Q α I' Q' α' G Z β γ : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} {V : Z → Type}
  {o : Q → Bool} {o' : Q' → Bool} {a c : G → Bool} {k n n₀ m : ℕ}

/-- A form of fits_comp where a routine's calls below weigh k and its private calls 1. -/
theorem fits_weigh (W₀ : Relay R R') (W : Relay R' RG) {p : Prog Q R α}
    (w : ∀ x s, o x → ∃ f, W₀.answer x s = (·, s) <$> f ∧ Weigh o' k f m)
    (u : W₀.Mine o o' p W₀.start (fun _ => none) n₀) (f : W.Fits o' a c (W₀.run p) k n) :
    (W₀.comp W).Fits o a c p m (n + k * n₀) := by
  have all (p : Prog Q R α) : ∀ s₀ s T₀ T n₀ n N, W₀.Mine o o' p s₀ T₀ n₀ → W.Mine o' c (W₀.go p s₀ T₀) s T n →
      n + k * n₀ ≤ N → (W₀.comp W).Mine o c p (s₀, s) (beside T₀ T) N := by
    induction p with
    | ret _ => exact fun _ _ _ _ _ _ _ _ _ _ => trivial
    | draw p g ih => exact fun s₀ s T₀ T n₀ n N u v l b hb => ih b s₀ s T₀ T n₀ n N (u b hb) (v b hb) l
    | ask x g ih =>
      intro s₀ s T₀ T n₀ n N u v l
      refine (Eq.to_iff (congrArg (Law.Spends _ · N _) (down_comp W W₀ x s₀ s _))).2 (Law.spends_map.2 ?_)
      refine (mine_inner W W₀.ν f.1 (!o x) _ _ u v l).imp ?_
      rintro r j ⟨T₀, T, n₀, n, e, u, v, l⟩
      exact (show (W₀.comp W).Mine o c _ (_, _) r.2 j from e ▸ ih _ _ _ T₀ T n₀ n j u v l)
  refine ⟨fun x s hx => ?_, (W₀.comp W).mine_iff.2 ?_⟩
  · obtain ⟨g, e, h⟩ := w x s.1 hx
    obtain ⟨G', e'⟩ := weigh_serve (β := R x) (o' := o') (k := k) (H := W.inner W₀.V) s.2
      (fun p n => Law.Plain (Sum.elim a fun _ => true) p n) (fun _ _ => trivial) (fun _ _ _ _ u v => u.bind v)
      (fun y hy => let ⟨g, pl, e⟩ := f.1 y s.2 hy; ⟨right g, (congrArg right e).trans (right_map ..), plain_right pl⟩)
      fun z => ⟨.ask (.inr (.inl z)) .ret, rfl, rfl, Nat.one_pos, fun _ => trivial⟩
    refine ⟨G' g, (e' g ⟨_, h⟩).2 _ h, ?_⟩
    show (fun r => (r.1.1, r.1.2, r.2)) <$> (W₀.answer x s.1).serve (W.inner W₀.V) s.2 = (·, s) <$> G' g
    rw [e, Law.map_eq _ g, Law.serve_bind, (e' g ⟨_, h⟩).1, Law.map_bind, Law.map_eq, Law.bind_assoc]; rfl
  · have := all p _ _ _ _ _ _ _ u (W₀.run_eq p ▸ W.mine_iff.1 f.2) le_rfl
    rwa [beside_none] at this

/-- The calls below, as calls inside a frame. -/
def framing : Prog (Q' ⊕ Z) (Two R' V) β → Prog (Frame Q' α' ⊕ Z) (Two (Frame.Reply R' I') V) β
  | .ret b => .ret b
  | .draw p f => .draw p fun b => framing (f b)
  | .ask (.inl x) f => .ask (.inl (.call x)) fun r => framing (f r)
  | .ask (.inr z) f => .ask (.inr z) fun r => framing (f r)
theorem framing_bind (p : Prog (Q' ⊕ Z) (Two R' V) β) (g : β → Prog (Q' ⊕ Z) (Two R' V) γ) :
    framing (α' := α') (I' := I') (p.bind g) = (framing p).bind fun b => framing (g b) := by
  induction p with
  | ret b => rfl
  | draw p f ih => exact congrArg _ (funext ih)
  | ask y f ih => rcases y with x | z <;> exact congrArg _ (funext ih)
theorem weigh_framing {p : Prog (Q' ⊕ Z) (Two R' V) β} (h : Weigh o' k p m) :
    Weigh (Frame.mark o') k (framing (α' := α') (I' := I') p) m := by
  induction p generalizing m with
  | ret b => trivial
  | draw p f ih => exact h
  | ask y f ih =>
    rcases y with x | z
    · exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem spends_framing {p : Prog (Q' ⊕ Z) (Two R' V) β} {P : β → ℕ → Prop} (h : Law.Spends (onBelow o') p m P) :
    Law.Spends (onBelow (Frame.mark o')) (framing (α' := α') (I' := I') p) m P := by
  induction p generalizing m with
  | ret b => exact h
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask y f ih => rcases y with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- The frame's host, which forwards each call. -/
abbrev forward (α' I' : Type) (x : Q') (_ : Unit) : Prog (Frame Q' α') (Frame.Reply R' I') (R' x × Unit) :=
  .ask (.call x) fun r => .ret (r, ())
theorem down_framing (ν : (z : Z) → PMF (V z)) (p : Prog (Q' ⊕ Z) (Two R' V) β) (T : Side V)
    (F : β × Side V → Prog (Frame Q' α') (Frame.Reply R' I') γ) :
    (down ν (framing p) T).bind F = ((down ν p T).serve (forward α' I') ()).bind fun r => F r.1 := by
  induction p generalizing T with
  | ret b => rfl
  | draw p f ih => exact congrArg _ (funext fun b => ih b T)
  | ask y f ih =>
    rcases y with x | z
    · exact congrArg _ (funext fun r => ih r T)
    · cases h : T z with
      | some v => rw [down_some _ f h]; exact (congrArg (Prog.bind · F) (down_some ν _ h)).trans (ih v T)
      | none =>
        rw [down_none _ f h]
        exact (congrArg (Prog.bind · F) (down_none ν _ h)).trans (congrArg _ (funext fun v => ih v _))
variable (L : Layer I R α I' R' α') (s₀ : L.σ)
def relay : Relay (Frame.Reply (α := α) R I) (Frame.Reply (α := α') R' I') :=
  ⟨L.σ, L.Z, L.V, L.ν, s₀, fun
    | .start, _ => .ask (.inl .start) fun i => framing (L.first i)
    | .call x, s => framing (L.host x s)
    | .finish b, s => (framing (L.last b s)).bind fun b' => .ask (.inl (.finish b')) fun r => .ret (r, s)⟩
theorem run_relay (A : I → Prog Q R α) : (relay L s₀).run (framed A) = framed (L.run A) := by
  have all (p : Prog Q R α) : ∀ (s : L.σ) (T : Side L.V), (relay L s₀).go ((p.serve (forward α I) ()).bind fun b => .ask (.finish b.1) .ret) s T =
      ((down L.ν ((p.serve L.host s).bind fun r => L.last r.1 r.2) T).serve (forward α' I') ()).bind
        fun r => .ask (.finish r.1.1) .ret := by
    induction p with
    | ret b =>
      intro s T
      refine (congrArg (Prog.bind · _) (down_bind ..)).trans ((Law.bind_assoc ..).trans ?_)
      exact down_framing L.ν _ T _
    | draw p f ih => exact fun s T => congrArg _ (funext fun b => ih b s T)
    | ask x f ih =>
      intro s T
      refine (down_framing L.ν _ T _).trans ?_
      rw [show (Prog.ask x f).serve L.host s = (L.host x s).bind fun r => (f r.1).serve L.host r.2 from rfl,
        Law.bind_assoc, down_bind, Law.serve_bind, Law.bind_assoc]
      exact congrArg _ (funext fun r => ih r.1.1.1 r.1.1.2 r.1.2)
  refine ((relay L s₀).run_eq _).trans (congrArg (Prog.ask Frame.start) (funext fun i => ?_))
  refine (down_framing L.ν _ _ _).trans ?_
  rw [Layer.run, aside, serve_keeps, Law.map_eq, Law.serve_bind, Law.bind_assoc]
  refine Eq.trans ?_ (congrArg (fun t => (Prog.serve _ t ()).bind _) (down_bind ..)).symm
  rw [Law.serve_bind, Law.bind_assoc]
  exact congrArg _ (funext fun r => all _ _ _)
end Common.Hop.Pass
