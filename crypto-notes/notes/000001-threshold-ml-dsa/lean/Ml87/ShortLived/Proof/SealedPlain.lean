import Ml87.Common.Hops.Main
-- A copy of `ShortLived.Proof.SealedPlain` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Layers with no oracles of their own -/
noncomputable section
namespace ShortLived.Sealed
open Common Common.Hop Classical Function
open scoped ENNReal
variable {Q Q' Z α α' β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- A program on the calls below, as code of a layer. -/
def up (p : Prog Q' R' β) : Prog (Q' ⊕ Empty) (Two R' Nothing) β := p.via fun y => call (R := Two R' Nothing) (.inl y)
/-- The layer with the start `s₀`, the host `h` and the output `l`. -/
def plain (s₀ : σ) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (l : α → σ → α') : Layer Unit R α Unit R' α' :=
  ⟨σ, Empty, Nothing, fun e => e.elim, fun _ => pure ((), s₀), fun x s => up (h x s), fun a s => pure (l a s)⟩
theorem aside_up (ν : (e : Empty) → PMF (Nothing e)) (p : Prog Q' R' β) : aside ν (up p) = p := by
  have all (T) : (up p).serve (keeps ν) T = (·, T) <$> p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg _ (funext ih)
    | ask y k ih => exact congrArg (Prog.ask y) (funext ih)
  rw [aside, all, Law.map_eq, Law.map_bind]; exact bind_ret p
theorem run_plain (s₀ : σ) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (l : α → σ → α') (A : Unit → Prog Q R α) :
    (plain s₀ h l).run A () = (fun r => l r.1 r.2) <$> (A ()).serve h s₀ := by
  rw [← aside_up (fun e => e.elim) ((fun r => l r.1 r.2) <$> (A ()).serve h s₀), up, via_map, via_serve]; rfl
variable (ν : (z : Z) → PMF (V z)) (s₀ : σ) (h : (x : Q) → σ → Prog Q' R' (R x × σ))
/-- Over a game, such a layer is one game. -/
theorem chance_plain (l : α → σ → α') (t₀ : τ) (H : (y : Q') → τ → Prog Z V (R' y × τ)) (L : α' → τ → Prog Z V Bool)
    (A : Unit → Prog Q R α) : (Game.on ν (pure ((), t₀)) H L).chance ((plain s₀ h l).run A) =
      (Game.on ν (pure ((), s₀, t₀)) (Law.nest h H) fun a s => L (l a s.1) s.2).chance A := by
  rw [chance_on, chance_on]
  congr 3
  show ((plain s₀ h l).run A ()).serve H t₀ >>= _ = (A ()).serve (Law.nest h H) (s₀, t₀) >>= _
  rw [run_plain, Law.serve_serve, Law.map_eq, Law.serve_bind, bind_eq, bind_eq, Law.bind_assoc, Law.map_bind]; rfl
/-- Over a box with no state, it is the game that reads the box's route. -/
theorem chance_route (l : α → σ → Bool) (g : (y : Q') → Prog Z V (R' y)) (A : Unit → Prog Q R α) :
    (box ν () (fun x u => (·, u) <$> g x) fun _ => True).chance ((plain s₀ h l).run A) =
      (Game.on ν (pure ((), s₀)) (fun x s => (h x s).via g) fun a s => pure (l a s)).chance A := by
  rw [Hop.box, chance_on, chance_on, Rule.play_route g _ _ (by simp), run_plain, via_map, via_serve, Law.map_bind]; rfl

/-! ## Counts -/
variable {c : Q' → Bool} {n k : ℕ}
theorem calls_up {p : Prog Q' R' β} (e : Law.Calls c p n) : Law.Calls (onBelow c) (up p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (e b hb)
  | ask y f ih => exact ⟨e.1, fun r => ih r (e.2 r)⟩
theorem calls_lower {c : Z → Bool} {p : Prog Z V β} (e : Law.Calls c p n) : Law.Calls (onSide c) (lower p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (e b hb)
  | ask y f ih => exact ⟨e.1, fun r => ih r (e.2 r)⟩
theorem calls_fewer {c' : Q' → Bool} (le : ∀ x, c x → c' x) {p : Prog Q' R' β} (e : Law.Calls c' p n) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (e b hb)
  | ask y f ih =>
    have : (c y).toNat ≤ (c' y).toNat := by have := le y; revert this; cases c y <;> cases c' y <;> simp
    exact ⟨this.trans e.1, fun r => Law.calls_mono (ih r (e.2 r)) (by omega)⟩
/-- The game whose last step also reads the points that `pts` names. -/
theorem ending_on {I : Type} (f : Prog Z V (I × σ)) (H : (x : Q) → σ → Prog Z V (R x × σ)) (L : α → σ → Prog Z V Bool)
    (watch : Z → Bool) (pts : α → σ → List Z) (fin : Bool → Seen V → Prop) :
    (Game.on ν f H L).ending watch pts fin = Game.on ν f H fun a s =>
      L a s >>= fun b => (fun l => decide (fin b l)) <$> reads ((pts a s).filter watch) := by
  unfold Game.ending Game.on
  congr 1; funext a s
  exact ((via_bind _ _ _).trans (congrArg _ (funext fun b => via_map ..))).symm
theorem le_pure {a : α} {a' : β} {F : α → ℝ≥0∞} {F' : β → ℝ≥0∞} (e : F a ≤ F' a') : avg (.pure a) F ≤ avg (.pure a') F' :=
  (avg_pure _ _).trans_le (e.trans (Eq.ge (avg_pure _ _)))
theorem le_draw {γ : Type} (p : PMF γ) {k : γ → PMF α} {k' : γ → PMF β} {F : α → ℝ≥0∞} {F' : β → ℝ≥0∞}
    (e : ∀ b, avg (k b) F ≤ avg (k' b) F') : avg (p.bind k) F ≤ avg (p.bind k') F' := by
  rw [avg_bind, avg_bind]; exact avg_le_avg fun b _ => e b
end ShortLived.Sealed
