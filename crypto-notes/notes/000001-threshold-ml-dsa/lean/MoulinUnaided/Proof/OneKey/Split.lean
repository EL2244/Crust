import MoulinUnaided.Proof.EngineWire.Outer
import Common.Channels.Main
/-! # One random function under two labels is two random functions -/
noncomputable section
namespace MoulinUnaided.OneKey
open Common Common.Threshold Common.Channels Classical Function Suite
open EngineWire (wide wide_le Halves)
open scoped ENNReal

section
variable {O H H₁ X X' X₂ Y Y' α : Type} {RO : O → Type} [Fintype Y] [Nonempty Y] [Fintype Y'] [Nonempty Y'] (E : Env O RO)
/-- The environment that also holds a random function. -/
abbrev tabled (X Y : Type) [Fintype Y] [Nonempty Y] : Env (O ⊕ X) (Two RO fun _ => Y) := E.served (keeps fun _ => unif Y) fun _ => none
theorem law_tabled (p : Prog (O ⊕ X) (Two RO fun _ => Y) α) : (tabled E X Y).law p = E.law (aside (fun _ => unif Y) p) := (E.law_serve ..).symm
theorem pr_tabled (p : Prog (O ⊕ X) (Two RO fun _ => Y) Prop) : (tabled E X Y).Pr p = E.Pr (aside (fun _ => unif Y) p) := by
  rw [Env.Pr, law_tabled]; rfl
theorem pr_map_tabled (p : Prog (O ⊕ X) (Two RO fun _ => Y) α) (f : α → Prop) :
    (tabled E X Y).Pr (f <$> p) = E.Pr (f <$> aside (fun _ => unif Y) p) := by rw [Env.Pr, Env.Pr, Env.law_map, Env.law_map, law_tabled]
def mix : (y : (O ⊕ H × X) ⊕ H × X') → Prog (O ⊕ H × (X ⊕ X')) (Two RO fun _ => Y × Y') (Two (Two RO fun _ => Y) (fun _ => Y') y)
  | .inl (.inl z) => .ask (.inl z) .ret
  | .inl (.inr y) => .ask (.inr (y.1, .inl y.2)) fun r => .ret r.1
  | .inr y => .ask (.inr (y.1, .inr y.2)) fun r => .ret r.2
theorem mix_le (q : Prog ((O ⊕ H × X) ⊕ H × X') (Two (Two RO fun _ => Y) fun _ => Y') Prop) :
    E.Pr (aside (fun _ => unif (Y × Y')) (q.via mix)) ≤ E.Pr (aside (fun _ => unif Y) (aside (fun _ => unif Y') q)) := by
  rw [Env.pr_eq_mean, Env.pr_eq_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun e _ => ?_)
  have := wide_le E (fun x (_ : Unit) => (·, ()) <$> call x) q (fun r => pure r.1) () (T := fun _ => none) (T₁ := fun _ => none)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ e
  rw [show wide (H := H) (X' := X') (Y' := Y') (fun (x : O ⊕ H × X) (_ : Unit) => (·, ()) <$> call (R := Two RO fun _ => Y) x) =
    fun x s => (·, s) <$> mix x from funext₂ fun x _ => by rcases x with (_ | _) | _ <;> rfl, serve_still, serve_still,
    via_self, bind_map_left, bind_map_left] at this
  simp only [via_pure, bind_pure] at this
  generalize aside (fun _ => unif Y') q = q' at this ⊢
  rw [aside, aside, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
  exact this
/-- Handles of the first kind are renamed by `ι`, and calls of the second kind pass through `ψ`. -/
def renamed (ι : H₁ → H) (ψ : X₂ → H × X') : (y : (O ⊕ H₁ × X) ⊕ X₂) →
    Prog ((O ⊕ H × X) ⊕ H × X') (Two (Two RO fun _ => Y) fun _ => Y') (Two (Two RO fun _ => Y) (fun _ => Y') y)
  | .inl (.inl z) => .ask (.inl (.inl z)) .ret
  | .inl (.inr y) => .ask (.inl (.inr (ι y.1, y.2))) .ret
  | .inr y => .ask (.inr (ψ y)) .ret
theorem renamed_le {ι : H₁ → H} (hι : Injective ι) (ψ : X₂ → H × X') (D : Prog ((O ⊕ H₁ × X) ⊕ X₂) (Two (Two RO fun _ => Y) fun _ => Y') Prop) :
    E.Pr (aside (fun _ => unif Y) (aside (fun _ => unif Y') (D.via (renamed ι ψ)))) ≤
      (tabled E (H₁ × X) Y).Pr (aside (fun _ => unif Y') (D.via (through ψ))) := by
  have e : aside (fun _ => unif Y') (D.via (renamed (RO := RO) (Y := Y) ι ψ)) =
      (aside (fun _ => unif Y') (D.via (through ψ))).via (through (Prod.map ι id)) := by
    rw [aside, aside, via_map, serve_via, serve_via, via_serve]
    refine congrArg (fun h => _ <$> D.serve h _) (funext₂ fun y T => ?_)
    rcases y with (_ | _) | y
    · rfl
    · rfl
    · simp only [renamed, through, Prog.serve, keeps]; split <;> rfl
  rw [e, pr_tabled, Env.pr_eq_mean, Env.pr_eq_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun s _ => (through_le E _ _ s).trans ?_)
  generalize aside (fun _ => unif Y') (D.via (through ψ)) = q
  rw [aside, mean_lawWith_map]
  exact mean_mono _ fun r _ => ind_mono fun c => c.resolve_right fun ⟨_, _, _, _, ne, e⟩ => ne (hι.prodMap injective_id e)
theorem kept_good {bad : O ⊕ X → Bool} {D : Prog (O ⊕ X) (Two RO fun _ => Y) α} (h : D.Calls bad 0) {T : X → Option Y}
    (hT : ∀ x, T x ≠ none → ¬ bad (.inr x)) : Leaves (fun r => ∀ x, r.2 x ≠ none → ¬ bad (.inr x)) (D.serve (keeps fun _ => unif Y) T) := by
  induction D generalizing T with
  | ret => exact hT
  | draw d k ih => exact fun b => ih b (h b) hT
  | ask y k ih =>
    have more (r) : (k r).Calls bad 0 := by simpa using h.2 r
    rcases y with y | y
    · exact fun r => ih r (more r) hT
    · simp only [Prog.serve, keeps]
      split
      · exact ih _ (more _) hT
      · refine fun v => ih v (more v) fun x hx => ?_
        by_cases c : x = y
        · have := h.1; subst c; revert this; cases bad (.inr x) <;> simp
        · exact hT x fun e => hx ((update_of_ne c ..).trans e)
theorem collision_eq {A B : Type} (h : A → B) (p : Prog O RO (A × A)) :
    collision E (fun x => pure (h x)) p = E.Pr ((fun x => x.1 ≠ x.2 ∧ h x.1 = h x.2) <$> p) := rfl
theorem collision_map {A A' B : Type} (h : A' → B) {ι : A → A'} (hι : Injective ι) (p : Prog O RO (A × A)) :
    collision E (fun x => pure (h (ι x))) p ≤ collision E (fun x => pure (h x)) (Prod.map ι ι <$> p) := by
  rw [collision_eq, collision_eq, Functor.map_map]
  exact E.pr_mono_map _ fun p _ c => ⟨fun q => c.1 (hι q), c.2⟩
end

variable {τ : Types} [LinearOrder τ.Id] {O α W : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ} (E : Env O RO)
/-- A stream whose handle is not that of its place, in the order of the pair. -/
def stray : O ⊕ Γ.Handle × Γ.Input → Bool
  | .inr y => decide ¬ (y.1.1 = Γ.keyOf y.2.2.2.2.1.1 ∧ y.1.2.1 ≤ y.1.2.2)
  | _ => false
theorem open_stray (M : Model P.onBoard) (C win) (A : Adversary (Real P Γ) α) : (openGame M C win A).Calls stray 0 := by
  have left {β : Type} (p : Prog O RO β) : (p.via (oraL (Γ := Γ))).Calls stray 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)
  have ideal (bad c y z) : ((OpenS P Γ).ideal bad c y z).Calls stray 0 := by
    rcases y with y | ⟨j, x⟩ | ⟨a, j, r⟩ | _
    · exact (left _).map
    · cases c with
      | none => trivial
      | some i =>
        simp only [Suite.serve]; split_ifs
        exacts [trivial, trivial, ⟨by simp [stray, Suite.handle], fun _ => trivial⟩]
    · refine Prog.Calls.map (Prog.Calls.map ?_)
      unfold lookup; split; exacts [trivial, fun _ => trivial]
    · trivial
  let o : Move (OpenS P Γ) → Bool := fun | .oracle (.inr _) => true | _ => false
  let o' : Opened O Γ ⊕ P.Ask ⊕ Γ.Prim → Bool := fun | .inl (.inr _) => true | _ => false
  have code {β : Type} (p : Γ.Code β) : (P.code Γ (RO' := OpenedAns RO Γ) p).Calls o' 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)
  refine Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.bind (a := 0) (b := 0) (left _).map fun _ =>
    Prog.Calls.serve (o := o) (k := 1) (m := 0) (fun x g => ?_) (Prog.Calls.via (o := fun _ => false) (k := 0) (fun x => ?_) (.none _ 0)) _) fun _ => left _
  · rcases x with (x | x) | ⟨i, n, x⟩ | i | ⟨c, x⟩
    · exact ⟨Nat.zero_le _, fun _ => trivial⟩
    · exact (Prog.Calls.call_one _).map
    · rw [Model.answer]; split_ifs
      swap; · trivial
      refine .sample_bind fun c => Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.serve (o := o') (k := 1) (m := 0) (fun y z => ?_)
        (Prog.Calls.bind (a := 0) (b := 0) (code _) fun _ => Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.serve (o := fun _ => false) (k := 0)
          (fun y _ => ?_) (.none _ 0) _) fun _ => Prog.Calls.bind (a := 0) (b := 0) (code _) fun _ => .pure _ 0) _) fun _ => .pure _ 0
      · rcases y with (y | y) | y
        exacts [⟨Nat.zero_le _, fun _ => trivial⟩, (Prog.Calls.call_one _).map, ideal ..]
      · rcases y with (y | y) | y
        exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, trivial]
    · trivial
    · rw [Model.answer]; split_ifs
      exacts [(ideal ..).map, trivial]
  · rcases x with _ | _ | _ | _
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩]
/-- Hashed views under renamed handles differ from plain views on a collision alone. -/
theorem digests_le (φ : Γ.Handle → W) (hφ : ∀ k a b a' b', a ≤ b → a' ≤ b' → φ (k, a, b) = φ (k, a', b') → a = a' ∧ b = b')
    {D : Prog (O ⊕ Γ.Handle × Γ.Input) (Two RO fun _ => Γ.Stream) Prop} (hD : D.Calls stray 0) (v₀ : Γ.View) :
    E.Pr (aside (fun _ => unif Γ.Stream) (D.via (through fun y => (φ y.1, Γ.hashed y.2)))) ≤ E.Pr (aside (fun _ => unif Γ.Stream) D) +
      collision E (fun v => pure (Γ.digest v)) (toCollision D v₀) := by
  rw [collision, Env.pr_eq_mean, Env.pr_eq_mean, Env.pr_eq_mean]
  refine toReal_le_add (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_ne_top _ fun _ => mean_ind_le_one _ _) ?_
  rw [← mean_add]
  refine mean_mono _ fun s _ => (through_le E _ D s).trans ((mean_ind_or_le _ _ _).trans (add_le_add ?_ ?_))
  · rw [aside, mean_lawWith_map]
  · simp only [toCollision, bind_assoc, pure_bind, mean_lawWith_seq, mean_lawWith_pure]
    refine mean_mono _ fun r hr => ind_mono ?_
    have good := lawWith_leaves (kept_good hD (T := fun _ => none) fun _ h => absurd rfl h) s r hr
    rintro ⟨x, x', hx, hx', ne, c⟩
    have ex : ∃ p : Γ.View × Γ.View, (∃ x, r.1.2 x ≠ none ∧ x.2.2.2.2 = p.1) ∧ (∃ x, r.1.2 x ≠ none ∧ x.2.2.2.2 = p.2) ∧
        p.1 ≠ p.2 ∧ Γ.digest p.1 = Γ.digest p.2 := by
      have g := good x hx; have g' := good x' hx'
      obtain ⟨⟨k, i, j⟩, l, a, b, v⟩ := x; obtain ⟨⟨k', i', j'⟩, l', a', b', v'⟩ := x'
      simp only [Suite.hashed, Prod.mk.injEq] at c
      simp only [stray, decide_eq_true_eq, not_not] at g g'
      obtain ⟨c₀, rfl, rfl, rfl, c⟩ := c
      refine ⟨(v, v'), ⟨_, hx, rfl⟩, ⟨_, hx', rfl⟩, fun e => ne ?_, c⟩
      obtain rfl : v = v' := e
      obtain rfl : k = k' := g.1.trans g'.1.symm
      obtain ⟨rfl, rfl⟩ := hφ _ _ _ _ _ g.2 g'.2 c₀
      rfl
    rw [dif_pos ex]
    exact ex.choose_spec.2.2
/-- On random streams the real game is below the game over the board, but for the guesses. -/
theorem core_le (M : Model P.onBoard) (C win) {A : Adversary (Real P Γ) α} {n q b} (B : Budget P Γ A n q b) :
    E.Pr (aside (fun _ => unif Γ.Stream) (openGame M C win A)) ≤ M.adv E C win.onBoard (simulator b A) + guesses Γ n q b := by
  have bud := glueBudget M C win A n q b B
  have core := (glueReal E C M win A).trans_le ((coreBound E _ _ _ n bud.1 bud.2).trans (add_le_add_left (glueIdeal M E C win A b B.acts) _))
  have fin (x : ℝ≥0∞) (hx : x ≠ ⊤) (X : Type) [Fintype X] [Nonempty X] : x / Fintype.card X ≠ ⊤ := ENNReal.div_ne_top hx (by simp)
  have f1 := fin (n * ρ.N) (by finiteness) Γ.Tag
  have f2 := fin (2 * ((q + n * (b + ρ.N) : ℕ) : ℝ≥0∞) ^ 2) (by finiteness) Γ.Rnd
  have f3 := fin (2 * ((q + n * (b + ρ.N) : ℕ) : ℝ≥0∞) ^ 2) (by finiteness) Γ.Fp
  have r := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, by finiteness⟩) core
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (by finiteness), ENNReal.toReal_add (by finiteness) f3, ENNReal.toReal_add f1 f2] at r
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at r
  rw [guesses]
  push_cast at r
  exact r
end MoulinUnaided.OneKey
