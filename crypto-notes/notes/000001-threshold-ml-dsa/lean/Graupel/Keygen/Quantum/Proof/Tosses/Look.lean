import Graupel.Keygen.Quantum.Proof.Tosses.Tools
/-! # The values of G from the values of two operations -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses.Lifted.Halves
open Common Common.Hop Classical Function
open scoped ENNReal
variable {P : Plan} {Φ : Strings P} {Q Q' τ τ' : Type} {R : Q → Type} {R' : Q' → Type}

instance countable_basic : (z : Spot P ⊕ Pt P) → Countable (Basic Φ z) | .inl _ | .inr _ => inferInstance
def values (Φ : Strings P) (B : Pt P → P.Fp × P.W) (C : Spot P → Φ.Y) (z : State P) : (x : Hash P) → x.Ans
  | .commit s j r => (z.com (s, j, r)).getD (B ((s, j), r))
  | .toss s m => Φ.a (C (.inl (s, m)))
  | .crs m => Φ.b (C (.inr m))
theorem gives_look {o : Ops Φ R} {h : (y : Q) → τ → PMF (R y × τ)} {t : τ} {B : Pt P → P.Fp × P.W} {C : Spot P → Φ.Y}
    (base : ∀ p, lawWith h (o.base p) t = .pure (B p, t))
    (cell : ∀ x, lawWith h (o.cell x) t = .pure (C x, t)) (z : State P) : Gives h t (o.look z) (values Φ B C z)
  | .commit s j r => by
    simp only [Ops.look, values]
    cases z.com (s, j, r)
    exacts [base _, rfl]
  | .toss s m => (lawWith_map ..).trans (by rw [cell, PMF.pure_map]; rfl)
  | .crs m => (lawWith_map ..).trans (by rw [cell, PMF.pure_map]; rfl)
theorem avg_one {β : Type} (h : (y : Q) → τ → PMF (R y × τ)) (μ : PMF β) (t : τ) (F : β × τ → ℝ≥0∞) :
    avg (lawWith h (sample μ) t) F = avg μ fun b => F (b, t) :=
  (avg_bind ..).trans (congrArg (avg μ) (funext fun _ => avg_pure ..))
theorem avg_two {β γ : Type} (h : (y : Q) → τ → PMF (R y × τ)) (μ : PMF β) (ν : PMF γ) (t : τ) (F : (β × γ) × τ → ℝ≥0∞) :
    avg (lawWith h (.draw μ fun b => .draw ν fun c => .ret (b, c)) t) F = avg μ fun b => avg ν fun c => F ((b, c), t) :=
  (avg_bind ..).trans (congrArg (avg μ) (funext fun _ => (avg_bind ..).trans (congrArg (avg ν) (funext fun _ => avg_pure ..))))
/-- Two games that draw both parts of a late commitment, on hosts with no state, follow each other if base and cell give the same values. -/
theorem follows_drawn {o : Ops Φ R} {o' : Ops Φ R'} {h : (y : Q) → Unit → PMF (R y × Unit)} {h' : (y : Q') → Unit → PMF (R' y × Unit)}
    {B : Pt P → P.Fp × P.W} {C : Spot P → Φ.Y}
    (base : ∀ p, lawWith h (o.base p) () = .pure (B p, ())) (cell : ∀ x, lawWith h (o.cell x) () = .pure (C x, ()))
    (base' : ∀ p, lawWith h' (o'.base p) () = .pure (B p, ())) (cell' : ∀ x, lawWith h' (o'.cell x) () = .pure (C x, ()))
    (first : ∀ l, o.first l = sample (unif _)) (first' : ∀ l, o'.first l = sample (unif _))
    (opens : ∀ s j k c z, o.opens s j k c z = .draw (unif P.Rnd) fun r => .draw (unif P.W) fun y => .ret (r, y))
    (opens' : ∀ s j k c z, o'.opens s j k c z = .draw (unif P.Rnd) fun r => .draw (unif P.W) fun y => .ret (r, y)) :
    Follows o h o' h' fun _ _ _ => True where
  look z _ _ _ := ⟨_, gives_look base cell z, gives_look base' cell' z⟩
  early _ _ _ _ _ _ _ _ _ _ := trivial
  first _ _ _ _ _ F F' _ _ _ e := by
    rw [first, first', avg_one, avg_one]
    exact avg_le_avg fun f _ => e f _ _ fun _ => trivial
  opens _ _ _ _ _ _ _ F F' _ _ e := by
    rw [opens, opens', avg_two, avg_two]
    exact avg_le_avg fun r _ => avg_le_avg fun y _ => e _ _ _ trivial
end MoulinUnaided.EngineWire.Tosses.Lifted.Halves
