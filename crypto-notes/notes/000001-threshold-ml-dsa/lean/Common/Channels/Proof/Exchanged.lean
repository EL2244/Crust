import Common.Channels.Statement.Exchanged
import Common.Channels.Proof.KeysOrigin
import Common.Channels.Proof.Open
/-! # Keys by origin are the ideal keys of the compiled scheme -/
noncomputable section
namespace Common.Channels
open Classical Function Suite Common.Threshold
open scoped ENNReal
attribute [-instance] instDecidableEqProd instDecidableEqSum
variable {O K₀ X : Type} {RO : O → Type} {κ : Capsule K₀} {σ : Slots} {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id}
  {Γ : Suite ρ} [AddCommGroup Γ.K] (F₀ : K₀ → Half κ σ X → Γ.K) {slot : Γ.Handle → Option (Fin σ.n)} (E : Env O RO)

theorem underKeys_inl {Q H K Z Y : Type} {R : Q → Type} [Fintype K] [Nonempty K] (E : Env Q R) (F : K → Z → Y) (y : Q)
    (T : H → Option K) (e : E.σ) : under E.answer (underKeys F) (.inl y) (T, e) = (E.answer y e).map fun r => (r.1, T, r.2) := by
  simp only [under, underKeys, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem underKeys_inr {Q H K Z Y : Type} {R : Q → Type} [Fintype K] [Nonempty K] (E : Env Q R) (F : K → Z → Y) (y : H × Z)
    (T : H → Option K) (e : E.σ) : under E.answer (underKeys F) (.inr y) (T, e) = (peek T y.1).map fun r => (F r.1 y.2, r.2, e) := by
  simp only [under, underKeys, lawWith_map, lawWith_lookup, PMF.map_comp]; rfl
/-- The calls of the open game, with each view hashed. -/
def hashing : (y : (O ⊕ Public κ σ X) ⊕ Γ.Handle × Γ.Input) →
    Prog ((O ⊕ Public κ σ X) ⊕ Γ.Handle × Label Γ.Fp Γ.W Γ.Rnd × τ.Id × τ.Id × Γ.Dig)
      (Two (Two RO (Public.Ans κ σ Γ.K)) fun _ => Γ.Stream) (Two (Two RO (Public.Ans κ σ Γ.K)) (fun _ => Γ.Stream) y)
  | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (y.1, Γ.hashed y.2)) .ret
variable (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀))
def Matches (slot : Γ.Handle → Option (Fin σ.n)) (u : (Γ.Handle → Option Γ.K) × Origins κ σ X Γ.K × E.σ)
    (u' : (Γ.Handle → Option Γ.K) × (besideKeys F₀ E).σ) : Prop :=
  u'.2.1 = w ∧ u.2.2 = u'.2.2.2 ∧ (∀ z, u.2.1 (.inr z) = u'.2.2.1 (.inr z)) ∧ ∀ h, u'.1 h = (slot h).elim (u.1 h) fun s =>
    u.2.1 (.inl (min s (σ.back s), context (fun s => (w.2 s).1) s (w.2 (σ.back s)).1))
theorem exchange_step (inj : ∀ h h', ∀ s ∈ slot h, ∀ s' ∈ slot h', min s (σ.back s) = min s' (σ.back s') → h = h') (y u u')
    (m : Matches F₀ E w slot u u') : Joint (Matches F₀ E w slot)
      (under (under E.answer (byOrigin F₀ (fun s => (w.2 s).1) fun j => (w.1 j).2)) (onExchange slot fun j => (w.1 j).1) y u)
      (under (besideKeys F₀ E).answer (fun x T => (hashing x).serve (underKeys Γ.F) T) y u') := by
  obtain ⟨T, U, e⟩ := u; obtain ⟨T', w', U', e'⟩ := u'; obtain ⟨h1, h2, h3, h4⟩ := m
  dsimp only at h1 h2 h3 h4
  subst h1 h2
  have right (y) : under (besideKeys F₀ E).answer (fun x T => (hashing x).serve (underKeys Γ.F) T) (.inl y) (T', w', U', e) =
      ((besideKeys F₀ E).answer y (w', U', e)).map fun r => (r.1, T', r.2) := by
    exact (congrArg (PMF.map _ <| lawWith (besideKeys F₀ E).answer · _) (bind_pure (m := Prog _ _) _)).trans
      (underKeys_inl (besideKeys F₀ E) Γ.F y T' (w', U', e))
  have left (y : O ⊕ Exchange κ σ X) {β : Type} (f : Two RO (Exchange.Ans κ σ Γ.K) y → β) :
      lawWith (under E.answer (byOrigin F₀ (fun s => (w'.2 s).1) fun j => (w'.1 j).2)) (.ask y fun r => .ret (f r)) (U, e) =
        (lawWith E.answer (byOrigin F₀ (fun s => (w'.2 s).1) (fun j => (w'.1 j).2) y U) e).map fun r => (f r.1.1, r.1.2, r.2) := by
    simp only [lawWith, under, PMF.bind_map]; rfl
  rcases y with (y | _ | s | ⟨j, c, x⟩) | y
  · rw [right, under, onExchange, left]
    simp only [byOrigin, besideKeys, lawWith_map, lawWith_call, PMF.map_comp]
    exact .map _ fun _ _ => ⟨rfl, rfl, h3, h4⟩
  · rw [right]; simp only [under, onExchange, besideKeys, PMF.pure_map]
    exact (PMF.pure_map _ _).symm ▸ .pure ⟨rfl, rfl, h3, h4⟩
  · rw [right, under, onExchange, left]; simp only [besideKeys, PMF.pure_map, PMF.map_comp]
    exact (PMF.pure_map _ _).symm ▸ .pure ⟨rfl, rfl, h3, h4⟩
  · rw [right, under, onExchange, left]
    simp only [besideKeys, byOrigin, PMF.map_comp]
    cases slotOf (fun s => (w'.2 s).1) j c none with
    | none => exact (PMF.pure_map _ _).symm ▸ (PMF.pure_map _ _).symm ▸ .pure ⟨rfl, rfl, h3, h4⟩
    | some s =>
      simp only [Option.elim, lawWith_lookup, PMF.map_comp]
      refine .peek (h3 (s, x)) id (f := fun U => (T, U, e)) (g := fun U => (T', w', U, e)) fun v _ => ⟨rfl, rfl, fun z => ?_, ?_⟩
      · by_cases q : z = (s, x)
        · simp only [q, update_self]
        · dsimp only; rw [update_of_ne fun a => q (Sum.inr.inj a), update_of_ne fun a => q (Sum.inr.inj a), h3]
      · simpa only [update_of_ne Sum.inl_ne_inr] using h4
  · have r : under (besideKeys F₀ E).answer (fun x T => (hashing x).serve (underKeys Γ.F) T) (.inr y) (T', w', U', e) =
        (peek T' y.1).map fun r => (Γ.F r.1 (Γ.hashed y.2), r.2, w', U', e) := by
      exact (congrArg (PMF.map _ <| lawWith (besideKeys F₀ E).answer · _) (bind_pure (m := Prog _ _) _)).trans
        (underKeys_inr (besideKeys F₀ E) Γ.F (y.1, Γ.hashed y.2) T' (w', U', e))
    rw [r]
    have h5 := h4 y.1
    simp only [under, onExchange]
    cases hs : slot y.1 with
    | none =>
      rw [hs, Option.elim] at h5
      simp only [lawWith_map, lawWith_lookup, PMF.map_comp]
      refine .peek h5.symm (Γ.F · (Γ.hashed y.2)) (f := fun T => (T, U, e)) (g := fun T' => (T', w', U', e))
        fun v _ => ⟨rfl, rfl, h3, fun h => ?_⟩
      by_cases q : h = y.1
      · simp only [q, update_self, hs, Option.elim]
      · dsimp only; rw [update_of_ne q, update_of_ne q, h4]
    | some s =>
      rw [hs, Option.elim] at h5
      have : lawWith (under E.answer (byOrigin F₀ (fun s => (w'.2 s).1) fun j => (w'.1 j).2))
          (.ask (.inr (.send (σ.back s))) fun c => .ask (.inr (.derive s c)) fun k => .ret (Γ.F k (Γ.hashed y.2), T)) (U, e) =
          (peek U (.inl (min s (σ.back s), context (fun s => (w'.2 s).1) s (w'.2 (σ.back s)).1))).map
            fun r => ((Γ.F r.1 (Γ.hashed y.2), T), r.2, e) := by
        rw [lawWith, show under E.answer (byOrigin F₀ (fun s => (w'.2 s).1) fun j => (w'.1 j).2) (.inr (.send (σ.back s))) (U, e) =
          .pure ((w'.2 (σ.back s)).1, U, e) from PMF.pure_map _ _, PMF.pure_bind, left]
        simp only [byOrigin, lawWith_lookup, PMF.map_comp]; rfl
      rw [this, PMF.map_comp]
      refine .peek h5.symm (Γ.F · (Γ.hashed y.2)) (f := fun U => (T, U, e)) (g := fun T' => (T', w', U', e))
        fun v _ => ⟨rfl, rfl, fun z => (update_of_ne Sum.inr_ne_inl ..).trans (h3 z), fun h => ?_⟩
      by_cases q : h = y.1
      · simp only [q, update_self, hs, Option.elim]
      · dsimp only
        rw [update_of_ne q, h4]
        cases hh : slot h with
        | none => rfl
        | some s' => exact (update_of_ne (fun a => q (inj _ _ _ hh _ hs (Prod.ext_iff.1 (Sum.inl.inj a)).1)) ..).symm
theorem origin_keys [Fintype K₀] [Inhabited K₀]
    (inj : ∀ h h', ∀ s ∈ slot h, ∀ s' ∈ slot h', min s (σ.back s) = min s' (σ.back s') → h = h') (D : OpenGame O RO κ σ X Γ) :
    E.law (idealKeys F₀ (exchanged slot D)) True =
      (besideKeys F₀ E).law (Prod.fst <$> (toPrf D).serve (underKeys Γ.F) fun _ => none) True := by
  have e : toPrf D = D.via hashing := congrArg D.via (funext fun | .inl _ => rfl | .inr _ => rfl)
  rw [Env.law_true, Env.law_true, e]
  refine Eq.trans ?_ (mean_bind drawAll _ _).symm
  simp only [idealKeys, exchanged, mean_lawWith_sample_seq, mean_lawWith_map, serve_map, serve_via, mean_lawWith_serve, mean_map]
  rw [mean_comm]
  refine mean_congr _ fun w _ => Eq.trans (mean_congr _ fun e _ => ?_) (mean_map _ _ _).symm
  exact wins_eq (exchange_step F₀ E w inj) D ⟨rfl, rfl, fun _ => rfl, fun h => by cases slot h <;> rfl⟩
theorem exchanged_of (h : Realizes) : Exchanged := by
  intro τ _ O K₀ X α RO _ _ κ σ ρ Γ _ F₀ slot P M E C win A n q b v₀ hB inj D N E'
  have a := pairKeys O K₀ Γ.K X RO κ σ E F₀ N
  have c := h τ _ α _ ρ P Γ M E' C win A n q b v₀ hB
  have g : (wired M).adv E' C win.onWire A = _ := glueKeys M E' C win A
  have o : E.Pr (idealKeys F₀ N) = E'.Pr (Prod.fst <$> (toPrf D).serve (underKeys Γ.F) fun _ => none) :=
    congrArg ENNReal.toReal (origin_keys F₀ E inj D)
  dsimp only at c
  linarith
end Common.Channels
