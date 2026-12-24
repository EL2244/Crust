import Graupel.Adaptive.Quantum.Proof.StrongAfter.SignBase
open Common.Hop
/-! # After influenced keys, with the record of picked points: the three stages of a run against the ideal signer -/
noncomputable section
namespace Graupel.Adaptive.After.Uniform.Kept
open Classical Function Common Graupel.Falls Graupel.Proof Graupel.Proof.Sign Graupel.Proof.Sign.Table
open Common (Layer Nothing)
open Graupel (Key)
export Graupel.Falls.Signer.Pointed (keeping ending signingKept coringKept plantedKept)
open Graupel.Release.Marks (Points via_ending)
open Graupel.Tamper (any above mm mb bm)
open scoped ENNReal
open Graupel.IdealKeygen (serve_first early_via early_avg early_congr)
variable {D D₀ ρ τ β Z σ : Type} {V : Z → Type} (C : Sign.Caps) (E : Two.Sign.Engine)

abbrev Now := Signer.State (Holder × GeneratorSeed) E.Block Unit × Points
abbrev fresh (k : Holder × GeneratorSeed) : Now E := ((k, (Tries.start, ()), .start), .start)
abbrev verdict (o : Sign.Output) (s : Now E) : Code E Bool := ending (Sign.signing C E) (·.1.pk) o s
/-- The run from the choice on, where mv gives the holder and the seed at the change. -/
def middle (mv : D → Code E (Holder × GeneratorSeed)) : Late C E D → Code E Bool := IdealKeygen.early (waiting C E) fun d g => mv d >>= fun k =>
  (IdealKeygen.drop (fun _ => ()) (g ())).serve (signingKept C E) (fresh E k) >>= fun y => verdict C E y.1 y.2
/-- The whole run, where law gives the reply to the choice. -/
def whole (law : D₀ → Code E (ρ × τ)) (mv : τ → D → Code E (Holder × GeneratorSeed)) : Both C E D D₀ ρ → Code E Bool :=
  IdealKeygen.early (waiting' C E) fun c f => law c >>= fun r => middle C E (mv r.2) (IdealKeygen.drop (fun _ => none) (f (some r.1)))

/-- A host whose states before the choice, before the change and after it are s₀, s₁ and s₂. -/
theorem run_whole (r : (z : Top) → Prog Z V (z.Ans E)) {h : (x : (Signer.Call Top Batch ⊕ D) ⊕ D₀) → σ →
    Prog Z V (Drawn (Named (Signer.Reply C E) D) D₀ ρ x × σ)}
    {l : Sign.Output → σ → Prog Z V Bool} (law : D₀ → Code E (ρ × τ)) (mv : τ → D → Code E (Holder × GeneratorSeed))
    (s₀ : σ) (s₁ : τ → σ) (s₂ : Now E → σ) (pre₀ : ∀ x, h (.inl x) s₀ = (·, s₀) <$> (waiting' C E x).via r)
    (pre₁ : ∀ t x, h (.inl (.inl x)) (s₁ t) = (·, s₁ t) <$> (waiting C E x).via r)
    (step : ∀ x s, h (.inl (.inl x)) (s₂ s) = (fun y => (y.1, s₂ y.2)) <$> (signingKept C E x s).via r)
    (choose : ∀ c, h (.inr c) s₀ = (fun y => (some y.1, s₁ y.2)) <$> (law c).via r)
    (change : ∀ t d, h (.inl (.inr d)) (s₁ t) = (fun k => ((), s₂ (fresh E k))) <$> (mv t d).via r)
    (idle₁ : ∀ t c, h (.inr c) (s₁ t) = pure (none, s₁ t)) (idle₂ : ∀ c s, h (.inr c) (s₂ s) = pure (none, s₂ s))
    (idle₃ : ∀ d s, h (.inl (.inr d)) (s₂ s) = pure ((), s₂ s)) (last₀ : ∀ a, l a s₀ = pure false)
    (last₁ : ∀ t a, l a (s₁ t) = pure false) (last₂ : ∀ a s, l a (s₂ s) = (verdict C E a s).via r) (p : Both C E D D₀ ρ) :
    (p.serve h s₀ >>= fun y => l y.1 y.2) = (whole C E law mv p).via r := by
  have third (q : Both C E D D₀ ρ) (s) : (q.serve h (s₂ s) >>= fun y => l y.1 y.2) = ((IdealKeygen.drop (fun _ => ())
      (IdealKeygen.drop (fun _ => none) q)).serve (signingKept C E) s >>= fun y => verdict C E y.1 y.2).via r := by
    induction q generalizing s with
    | ret a => exact last₂ ..
    | draw μ f ih => exact congrArg _ (funext fun b => ih b s)
    | ask y f ih =>
      refine (Law.bind_assoc ..).trans ?_
      rcases y with (x | d) | c
      · refine (congrArg (· >>= _) (step ..)).trans ((bm ..).trans ((bind_congr fun y => ih ..).trans ?_))
        exact (Hop.via_bind ..).symm.trans (congrArg _ (Law.bind_assoc ..).symm)
      · exact (congrArg (· >>= _) (idle₃ ..)).trans (ih ..)
      · exact (congrArg (· >>= _) (idle₂ ..)).trans (ih ..)
  have second (t) (q : Both C E D D₀ ρ) : (q.serve h (s₁ t) >>= fun y => l y.1 y.2) =
      (middle C E (mv t) (IdealKeygen.drop (fun _ => none) q)).via r := by
    induction q with
    | ret a => exact last₁ ..
    | draw μ f ih => exact congrArg _ (funext ih)
    | ask y f ih =>
      refine (Law.bind_assoc ..).trans ?_
      rcases y with (x | d) | c
      · exact (congrArg (· >>= _) (pre₁ ..)).trans ((bm ..).trans ((bind_congr ih).trans (Hop.via_bind ..).symm))
      · exact (congrArg (· >>= _) (change ..)).trans ((bm ..).trans ((bind_congr fun k => third ..).trans (Hop.via_bind ..).symm))
      · exact (congrArg (· >>= _) (idle₁ ..)).trans (ih ..)
  refine (serve_first pre₀ last₀ p).trans (Eq.trans (congrArg (IdealKeygen.early _ · p) (funext₂ fun c f => ?_)) (early_via ..).symm)
  exact (congrArg (· >>= _) (choose c)).trans ((bm ..).trans ((bind_congr fun y => second ..).trans (Hop.via_bind ..).symm))
theorem signing_ora (r : (z : Top) → Prog Z V (z.Ans E)) (z) (s : Now E) :
    (signingKept C E (.ora z) s).via r = (·, s) <$> (call z).via r :=
  (Hop.via_map ..).trans ((congrArg _ (Uniform.signing_ora C E r z s.1)).trans (mm ..))
/-- A layer in three stages that plays the ideal signer on the routes r. -/
theorem run_staged {I I' Q τ₀ : Type} {R : Q → Type} {ν : (z : Z) → PMF (V z)} (r : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans E))
    {host : (x : Signer.Call Top Batch) → σ → Prog (Q ⊕ Z) (Two R V) (Signer.Reply C E x × σ)} {last} {first : I' → Prog _ _ (I × τ₀)}
    {before choose move} (φ : Now E → σ) (step : ∀ x s, host x (φ s) = (fun y => (y.1, φ y.2)) <$> (signingKept C E x s).via r)
    (ends : ∀ a s, last a (φ s) = (verdict C E a s).via r) (law : D₀ → Code E (Bodies × τ)) (mv : τ → D → Holder × GeneratorSeed)
    (t₀ : τ₀) (t₁ : τ → τ₀) (pre₀ : ∀ x, before x t₀ = (·, t₀) <$> (waiting C E x).via r)
    (pre₁ : ∀ t x, before x (t₁ t) = (·, t₁ t) <$> (waiting C E x).via r)
    (chosen : ∀ c, choose c t₀ = (fun y => (y.1, t₁ y.2)) <$> (law c).via r)
    (moved : ∀ d t, move d (t₁ t) = pure (true, φ (fresh E (mv t d)))) (p : Both C E D D₀ Bodies) :
    let L := staged ν host last false first before choose move
    (p.serve L.host (.inl (false, t₀)) >>= fun y => L.last y.1 y.2) = (whole C E law (fun t d => pure (mv t d)) p).via r := by
  intro L
  refine run_whole C E r (h := L.host) (l := L.last) law _ _ (fun t => Sum.inl (true, t₁ t)) (fun s => Sum.inr (true, φ s))
    (fun x => ?_) (fun t x => ?_) (fun x s => ?_)
    (fun c => ?_) (fun t d => ?_) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) ends p
  · rcases x with x | _
    exacts [(congrArg _ (pre₀ x)).trans (mm ..), rfl]
  · exact (congrArg _ (pre₁ t x)).trans (mm ..)
  · exact (congrArg _ (step ..)).trans (mm ..)
  · exact (congrArg _ (chosen c)).trans (mm ..)
  · exact congrArg (Functor.map _) (moved d t)

/-! ## Values -/
def after (T : Tab (Top.Ans E)) (q : Late C E D) (m : Next D) : ℝ≥0∞ := lazy (Top.dist E) (middle C E (fun d => sample (m d)) q) T true
/-- The chance of a win from the table T, where law gives the reply to the choice and the law at the change. -/
def value (T : Tab (Top.Ans E)) (p : Both C E D D₀ ρ) (law : D₀ → PMF (ρ × Next D)) : ℝ≥0∞ :=
  lazy (Top.dist E) (whole C E (fun c => sample (law c)) (fun m d => sample (m d)) p) T true
variable {C E} {T : Tab (Top.Ans E)}
theorem after_avg (q : Late C E D) (μ : PMF β) (m : β → Next D) :
    avg μ (fun b => after C E T q (m b)) = after C E T q fun d => μ.bind (m · d) :=
  early_avg _ μ (fun _ _ _ => by simp only [Table.lazy_sample, avg_then]) q T
theorem value_avg (p : Both C E D D₀ ρ) (μ : PMF β) (law : β → D₀ → PMF (ρ × Next D)) :
    avg μ (fun b => value C E T p (law b)) = value C E T p fun c => μ.bind (law · c) :=
  early_avg _ μ (fun _ _ _ => by simp only [Table.lazy_sample, avg_then]) p T
theorem value_congr (p : Both C E D D₀ ρ) {law law' : D₀ → PMF (ρ × Next D)} (e : ∀ c T (q : ρ → Late C E D),
    avg (law c) (fun r => after C E T (q r.1) r.2) = avg (law' c) fun r => after C E T (q r.1) r.2) :
    value C E T p law = value C E T p law' :=
  early_congr _ (fun c f T => (Table.lazy_sample ..).trans ((e c T fun r => IdealKeygen.drop (fun _ => none) (f (some r))).trans
    (Table.lazy_sample ..).symm)) p T
theorem whole_value (p : Both C E D D₀ ρ) {law : D₀ → Code E (ρ × τ)} {mv : τ → D → Code E (Holder × GeneratorSeed)} (μ : D₀ → PMF (ρ × τ))
    (m : τ → Next D) (e : ∀ c f T, lazy (Top.dist E) (law c >>= f) T true = avg (μ c) fun r => lazy (Top.dist E) (f r) T true)
    (e' : ∀ t d f T, lazy (Top.dist E) (mv t d >>= f) T true = avg (m t d) fun r => lazy (Top.dist E) (f r) T true) :
    lazy (Top.dist E) (whole C E law mv p) T true = value C E T p fun c => (μ c).map fun r => (r.1, m r.2) := by
  refine early_congr _ (fun c f T => (e ..).trans (Eq.symm ((Table.lazy_sample ..).trans ((avg_map ..).trans ?_)))) p T
  refine congrArg _ (funext fun r => early_congr _ (fun d g T => ?_) _ T)
  exact (Table.lazy_sample ..).trans (e' ..).symm

/-! ## Layers on a written table -/
section
variable {Q : Type} {R : Q → Type} (C E) (P : Plant E)
theorem planted_step (x) (s : Now E) : plantedKept C E R x (((P, s.1.1), s.1.2), s.2) =
    (fun y => (y.1, ((P, y.2.1.1), y.2.1.2), y.2.2)) <$> (signingKept C E x s).via (inside E P) := by
  simp only [signingKept, plantedKept, keeping]
  rw [Hop.via_map]
  refine (congrArg _ (Uniform.planted_step C E P x s.1)).trans ((mm ..).trans (Eq.symm ?_))
  exact mm ..
theorem planted_last (a) (s : Now E) : ending (planted C E (R := R)) (·.2.1.pk) a (((P, s.1.1), s.1.2), s.2) =
    (verdict C E a s).via (inside E P) := by simp only [verdict, ending, via_ending, planted_eq]
end
end Graupel.Adaptive.After.Uniform.Kept
