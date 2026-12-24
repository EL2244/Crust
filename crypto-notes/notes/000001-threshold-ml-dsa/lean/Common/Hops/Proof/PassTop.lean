import Common.Hops.Proof.PassRelay
/-! # Gains and counts of messages pass through a layer -/
noncomputable section
namespace Common.Hop.Pass
open Classical Function
variable {I Q α I' Q' α' G : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} {o : Q → Bool} {o' : Q' → Bool}
  {L : Layer I R α I' R' α'} {c : ℕ → ℕ} {A : I → Prog Q R α} {n₀ : ℕ}

theorem weigh_relay (s₀ : L.σ) (h : L.Profile o o' c) (k : ℕ) : ∀ x s, Frame.mark o x →
    ∃ f, (relay L s₀).answer x s = (·, s) <$> f ∧ Weigh (Frame.mark o') k f (c k) := by
  rintro (_ | x | b) s hx
  · exact absurd hx (by simp [Frame.mark])
  · obtain ⟨f, e, w⟩ := h x s hx
    exact ⟨framing f, (congrArg framing e).trans (framing_bind ..), weigh_framing (w k)⟩
  · exact absurd hx (by simp [Frame.mark])
theorem mine_relay (s₀ : L.σ) (h : L.Profile o o' c) (u : L.Own o (onBelow o') A n₀) :
    (relay L s₀).Mine (Frame.mark o) (Frame.mark o') (framed A) s₀ (fun _ => none) n₀ := by
  have all (p : Prog Q R α) : ∀ (s : L.σ) n, L.Mine o (onBelow o') p s n → Law.Own (Frame.mark o) (onBelow (Frame.mark o'))
      (relay L s₀).answer ((p.serve (forward α I) ()).bind fun b => .ask (.finish b.1) .ret) s n := by
    induction p with
    | ret b =>
      intro s n u
      exact Law.spends_bind.2 ((spends_framing (Law.calls_iff.1 u)).imp fun _ _ _ => ⟨Nat.zero_le _, fun _ => trivial⟩)
    | draw p f ih => exact fun s n u b hb => ih b s n (u b hb)
    | ask x f ih =>
      intro s n u
      unfold Layer.Mine at u
      show (if o x then _ else _)
      split_ifs at u ⊢
      · exact fun r => ih r s n (u r)
      · exact (spends_framing u).imp fun r m e => ih _ _ _ e
  refine (relay L s₀).mine_iff.1 (fits_of_own (a := Frame.mark o') (k := c 1) (relay L s₀) (fun x s hx => ?_) ?_).2
  · obtain ⟨f, e, w⟩ := weigh_relay s₀ h 1 x s hx
    exact ⟨f, weigh_plain w, e⟩
  · exact ⟨Nat.zero_le _, fun i => (spends_framing (u i)).imp fun r m e => all _ _ _ e⟩
theorem fits_layer (s₀ : L.σ) (h : L.Profile o o' c) (u : L.Own o (onBelow o') A n₀) (W : Relay (Frame.Reply R' I') RG)
    {a b : G → Bool} {k n : ℕ} (f : W.Fits (Frame.mark o') a b (framed (L.run A)) k n) :
    ((relay L s₀).comp W).Fits (Frame.mark o) a b (framed A) (c k) (n + k * n₀) :=
  fits_weigh _ W (weigh_relay s₀ h k) (mine_relay s₀ h u) (run_relay L s₀ A ▸ f)
theorem bounds_layer (s₀ : L.σ) (h : L.Profile o o' c) (u : L.Own o (onBelow o') A n₀) {v : Gains} (hv : v.Bounds o A) :
    (v.under c n₀).Bounds o' (L.run A) := by
  intro k n
  have e (G : Type) (RG : G → Type) (W : Relay (Frame.Reply R' I') RG) :
      W.run (framed (L.run A)) = ((relay L s₀).comp W).run (framed A) := by rw [run_comp, run_relay]
  obtain ⟨h1, h2⟩ := hv (c k) (n + k * n₀)
  refine ⟨fun μ hμ => ?_, fun M hM X P Y Z _ _ _ _ s W l f => ?_⟩
  · obtain ⟨hide, search, collide, fresh⟩ := h1 μ hμ
    refine ⟨fun Q'' X R'' Y W f => ?_, fun W X Z Y V Γ ε' H ok mean f => ?_, fun W X T Y ω ν g H spread f => ?_,
      fun m X S Y _ _ W f sets => ?_⟩
    · rw [e]; exact hide Q'' X R'' Y _ (fits_layer s₀ h u W f)
    · simp only [e]; exact search W X Z Y V Γ ε' _ ok mean fun w => fits_layer s₀ h u _ (f w)
    · simp only [e]; exact collide W X T Y ω ν g _ spread fun w => fits_layer s₀ h u _ (f w)
    · rw [e] at sets ⊢; exact fresh m X S Y _ (fits_layer s₀ h u W f) sets
  · rw [e]; exact h2 M hM X P Y Z s _ l (fits_layer s₀ h u W f)
theorem sends_layer (h : L.Profile o o' c) {m : ℕ} (u : L.Own o (onBelow (!o' ·)) A m) : Sends o' (L.run A) m := by
  have all (p : Prog Q R α) : ∀ (s : L.σ) n, L.Mine o (onBelow (!o' ·)) p s n →
      Law.Calls (onBelow (!o' ·)) ((p.serve L.host s).bind fun r => L.last r.1 r.2) n := by
    induction p with
    | ret b => exact fun _ _ u => u
    | draw p f ih => exact fun s n u b hb => ih b s n (u b hb)
    | ask x f ih =>
      intro s n u
      unfold Layer.Mine at u
      rw [show (Prog.ask x f).serve L.host s = (L.host x s).bind fun r => (f r.1).serve L.host r.2 from rfl,
        Law.bind_assoc, Law.calls_bind]
      split_ifs at u with hx
      · obtain ⟨g, e, w⟩ := h x s hx
        rw [e, Law.spends_map]
        exact Law.spends_of_calls (weigh_silent (w 0)) (Nat.zero_le _) fun r m l => Law.calls_mono (ih r s n (u r)) l
      · exact u.imp fun r m e => ih _ _ _ e
  intro i
  rw [Layer.run, aside, serve_keeps, Law.calls_map, Law.calls_iff]
  exact spends_down L.ν (Law.calls_iff.1 (Law.calls_bind.2 ((u i).imp fun y m e => all _ _ _ e))) _
theorem profile_comp (h : L.Profile o o' c) {I'' Q'' α'' : Type} {R'' : Q'' → Type} {L' : Layer I' R' α' I'' R'' α''}
    {o'' : Q'' → Bool} {c' : ℕ → ℕ} (h' : L'.Profile o' o'' c') : (L.comp L').Profile o o'' fun k => c (c' k) := by
  intro x s hx
  obtain ⟨f, e, w⟩ := h x s.1 hx
  have one (k : ℕ) : ∃ g, f.serve (L'.inner L.V) s.2 = (·, s.2) <$> g ∧ Weigh o'' k g (c (c' k)) := by
    obtain ⟨g, e⟩ := weigh_serve (β := R x) (o' := o') (k := c' k) (H := L'.inner L.V) s.2 (fun p n => Weigh o'' k p n)
      (fun _ _ => trivial) (fun _ _ _ _ => weigh_bind)
      (fun y hy => let ⟨g, e, w⟩ := h' y s.2 hy; ⟨right g, (congrArg right e).trans (right_map ..), weigh_right (w k)⟩)
      fun z => ⟨.ask (.inr (.inl z)) .ret, rfl, le_rfl, fun _ => trivial⟩
    exact ⟨g f, (e f ⟨_, w _⟩).1, (e f ⟨_, w _⟩).2 _ (w _)⟩
  choose g e' w' using one
  have same (k : ℕ) : g k = g 0 := by
    have back (p : Prog (Q'' ⊕ L.Z ⊕ L'.Z) (Two R'' (Two L.V L'.V)) (R x)) : Prod.fst <$> (·, s.2) <$> p = p := by
      induction p with
      | ret b => rfl
      | draw p f ih => exact congrArg _ (funext ih)
      | ask y f ih => exact congrArg _ (funext ih)
    exact (back _).symm.trans ((congrArg (Prod.fst <$> ·) ((e' k).symm.trans (e' 0))).trans (back _))
  refine ⟨g 0, ?_, fun k => same k ▸ w' k⟩
  show (fun r => (r.1.1, r.1.2, r.2)) <$> (L.host x s.1).serve (L'.inner L.V) s.2 = (·, s) <$> g 0
  rw [e, Law.map_eq _ f, Law.serve_bind, e' 0, Law.map_bind, Law.map_eq, Law.bind_assoc]; rfl
theorem passes : Passes := fun _ _ _ _ _ _ _ _ _ _ _ _ h =>
  ⟨fun ⟨s₀⟩ _ _ _ u hv => bounds_layer s₀ h u hv, fun _ _ => sends_layer h, fun _ _ _ _ _ _ _ h' => profile_comp h h'⟩
end Common.Hop.Pass
