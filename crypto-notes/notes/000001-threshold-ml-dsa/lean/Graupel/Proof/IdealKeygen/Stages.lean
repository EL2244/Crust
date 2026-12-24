import Graupel.Proof.IdealKeygen.Early
import Graupel.Proof.IdealKeygen.Plan
import Graupel.Proof.Release.SignRows
open Common.Hop
/-! # Graupel after the ideal key generation: the three stages of a run against the ideal signer

Before the choice and before the change the caller reads oracles alone. After the change it meets the ideal signer. -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Function Common Graupel.Proof Graupel.Proof.Sign Graupel.Proof.Sign.Table
open Common (Layer)
open Graupel.Tamper (Named any late mm mb bm)
open Graupel.Release (noting Freed)
open scoped ENNReal
variable {D D₀ ρ τ β Z σ : Type} {V : Z → Type} (C : Caps) (E : Two.Sign.Engine)

abbrev Now := Table.State E × Freed
abbrev Code (α : Type) := Prog Top (Top.Ans E) α
abbrev Late (D : Type) := Prog (Sign.Call Top Sign.Batch ⊕ D) (Named (Sign.Reply E) D) Sign.Output
abbrev Both (D D₀ ρ : Type) := Prog ((Sign.Call Top Sign.Batch ⊕ D) ⊕ D₀) (Drawn (Named (Sign.Reply E) D) D₀ ρ) Sign.Output
abbrev fresh (k : Holder × GeneratorSeed) : Now E := ((k, Tries.start, ()), .start)
abbrev verdict (o : Sign.Output) (s : Now E) : Code E Bool := (Sign.signing C E s.1.1).forges s.1.1.1.pk o (Graupel.Release.read s)
/-- The answers before the change. -/
def waiting : (x : Sign.Call Top Sign.Batch) → Code E (Sign.Reply E x) | .ora z => call z | x => pure (any x)
def waiting' : (x : Sign.Call Top Sign.Batch ⊕ D) → Code E (Named (Sign.Reply E) D x) | .inl x => waiting E x | .inr _ => pure ()
/-- The run from the choice on, where mv gives the holder and the seed at the change. -/
def middle' (mv : D → Code E (Holder × GeneratorSeed)) : Late E D → Code E Bool := early (waiting E) fun d g => mv d >>= fun k =>
  (drop (fun _ => ()) (g ())).serve (noting C (Sign.signing C E) (·.1.pk)) (fresh E k) >>= fun y => verdict C E y.1 y.2
/-- The whole run, where law gives the reply to the choice. -/
def whole (law : D₀ → Code E (ρ × τ)) (mv : τ → D → Code E (Holder × GeneratorSeed)) : Both E D D₀ ρ → Code E Bool :=
  early (waiting' E) fun c f => law c >>= fun r => middle' C E (mv r.2) (drop (fun _ => none) (f (some r.1)))

/-- A host whose states before the choice, before the change and after it are s₀, s₁ and s₂. -/
theorem run_whole (r : (z : Top) → Prog Z V (z.Ans E)) {h : (x : (Sign.Call Top Sign.Batch ⊕ D) ⊕ D₀) → σ →
    Prog Z V (Drawn (Named (Sign.Reply E) D) D₀ ρ x × σ)}
    {l : Sign.Output → σ → Prog Z V Bool} (law : D₀ → Code E (ρ × τ)) (mv : τ → D → Code E (Holder × GeneratorSeed))
    (s₀ : σ) (s₁ : τ → σ) (s₂ : τ → Now E → σ) (pre₀ : ∀ x, h (.inl x) s₀ = (·, s₀) <$> (waiting' E x).via r)
    (pre₁ : ∀ t x, h (.inl (.inl x)) (s₁ t) = (·, s₁ t) <$> (waiting E x).via r)
    (step : ∀ t x s, h (.inl (.inl x)) (s₂ t s) = (fun y => (y.1, s₂ t y.2)) <$> (noting C (Sign.signing C E) (·.1.pk) x s).via r)
    (choose : ∀ c, h (.inr c) s₀ = (fun y => (some y.1, s₁ y.2)) <$> (law c).via r)
    (change : ∀ t d, h (.inl (.inr d)) (s₁ t) = (fun k => ((), s₂ t (fresh E k))) <$> (mv t d).via r)
    (idle₁ : ∀ t c, h (.inr c) (s₁ t) = pure (none, s₁ t)) (idle₂ : ∀ t c s, h (.inr c) (s₂ t s) = pure (none, s₂ t s))
    (idle₃ : ∀ t d s, h (.inl (.inr d)) (s₂ t s) = pure ((), s₂ t s)) (last₀ : ∀ a, l a s₀ = pure false)
    (last₁ : ∀ t a, l a (s₁ t) = pure false) (last₂ : ∀ t a s, l a (s₂ t s) = (verdict C E a s).via r) (p : Both E D D₀ ρ) :
    (p.serve h s₀ >>= fun y => l y.1 y.2) = (whole C E law mv p).via r := by
  have third (t) (q : Both E D D₀ ρ) (s) : (q.serve h (s₂ t s) >>= fun y => l y.1 y.2) = ((drop (fun _ => ())
      (drop (fun _ => none) q)).serve (noting C (Sign.signing C E) (·.1.pk)) s >>= fun y => verdict C E y.1 y.2).via r := by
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
  have second (t) (q : Both E D D₀ ρ) : (q.serve h (s₁ t) >>= fun y => l y.1 y.2) =
      (middle' C E (mv t) (drop (fun _ => none) q)).via r := by
    induction q with
    | ret a => exact last₁ ..
    | draw μ f ih => exact congrArg _ (funext ih)
    | ask y f ih =>
      refine (Law.bind_assoc ..).trans ?_
      rcases y with (x | d) | c
      · exact (congrArg (· >>= _) (pre₁ ..)).trans ((bm ..).trans ((bind_congr ih).trans (Hop.via_bind ..).symm))
      · exact (congrArg (· >>= _) (change ..)).trans ((bm ..).trans ((bind_congr fun k => third ..).trans (Hop.via_bind ..).symm))
      · exact (congrArg (· >>= _) (idle₁ ..)).trans (ih ..)
  refine (serve_first pre₀ last₀ p).trans (Eq.trans (congrArg (early _ · p) (funext₂ fun c f => ?_)) (early_via ..).symm)
  exact (congrArg (· >>= _) (choose c)).trans ((bm ..).trans ((bind_congr fun y => second ..).trans (Hop.via_bind ..).symm))
theorem noting_ora (r : (z : Top) → Prog Z V (z.Ans E)) (z) (s : Now E) :
    (noting C (Sign.signing C E) (·.1.pk) (.ora z) s).via r = (·, s) <$> (call z).via r :=
  (Hop.via_map ..).trans ((congrArg _ ((Hop.via_map ..).trans (congrArg _ (Hop.via_map ..)))).trans ((mm ..).trans (mm ..)))
/-- A layer that plays the ideal signer on the routes r, with the choice and the change. -/
theorem run_layer {I I' I₀ Q τ₀ : Type} {R : Q → Type} (M : Layer I (Sign.Reply E) Sign.Output I' R Bool)
    (r : (z : Top) → Prog (Q ⊕ M.Z) (Two R M.V) (z.Ans E)) (φ : Now E → M.σ)
    (step : ∀ x s, M.host x (φ s) = (fun y => (y.1, φ y.2)) <$> (noting C (Sign.signing C E) (·.1.pk) x s).via r)
    (last : ∀ a s, M.last a (φ s) = (verdict C E a s).via r) (mv : D → Holder × GeneratorSeed → Holder × GeneratorSeed) {move}
    (moved : ∀ d k, move d (φ (fresh E k)) = pure (true, φ (fresh E (mv d k)))) {first : I₀ → _} {choose}
    (law : D₀ → Code E (ρ × Holder × GeneratorSeed)) (t : τ₀) (k)
    (chosen : ∀ c, choose c t (none, φ (fresh E k)) = (fun y => (y.1, none, φ (fresh E y.2))) <$> (law c).via r) (p : Both E D D₀ ρ) :
    let L := drawn (late M Sign.Call.isOra any false move) (onBelow Sign.Call.isOra) any first choose
    (p.serve L.host (some t, none, φ (fresh E k)) >>= fun y => L.last y.1 y.2) = (whole C E law (fun k d => pure (mv d k)) p).via r := by
  have ora (z s) : M.host (.ora z) (φ s) = (·, φ s) <$> (call z).via r :=
    (step ..).trans ((congrArg _ (noting_ora ..)).trans (mm ..))
  refine run_whole C E r law _ _ (fun k => (none, none, φ (fresh E k))) (fun _ s => (none, some true, φ s)) (fun x => ?_)
    (fun k x => ?_) (fun _ x s => ?_) (fun c => ?_) (fun k d => ?_) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ a s => (id_map _).trans (last a s)) p
  · rcases x with (z | _ | _) | _
    exacts [(mm ..).trans ((congrArg _ (ora ..)).trans (mm ..)), rfl, rfl, rfl]
  · rcases x with z | _ | _
    exacts [(mm ..).trans ((congrArg _ (ora ..)).trans (mm ..)), rfl, rfl]
  · exact (mm ..).trans ((congrArg _ (step ..)).trans (mm ..))
  · exact (congrArg _ (chosen c)).trans (mm ..)
  · exact (mm ..).trans (congrArg _ (moved ..))

/-! ## Values -/
/-- The law of the holder and the seed at each change. -/
abbrev Next (D : Type) := D → PMF (Holder × GeneratorSeed)
def after (T : Tab (Top.Ans E)) (q : Late E D) (m : Next D) : ℝ≥0∞ := lazy (Top.dist E) (middle' C E (fun d => sample (m d)) q) T true
/-- The chance of a win from the table T, where law gives the reply to the choice and the law at the change. -/
def value (T : Tab (Top.Ans E)) (p : Both E D D₀ ρ) (law : D₀ → PMF (ρ × Next D)) : ℝ≥0∞ :=
  lazy (Top.dist E) (whole C E (fun c => sample (law c)) (fun m d => sample (m d)) p) T true
variable {C E} {T : Tab (Top.Ans E)}
theorem after_avg (q : Late E D) (μ : PMF β) (m : β → Next D) :
    avg μ (fun b => after C E T q (m b)) = after C E T q fun d => μ.bind (m · d) :=
  early_avg _ μ (fun _ _ _ => by simp only [Table.lazy_sample, avg_then]) q T
theorem value_avg (p : Both E D D₀ ρ) (μ : PMF β) (law : β → D₀ → PMF (ρ × Next D)) :
    avg μ (fun b => value C E T p (law b)) = value C E T p fun c => μ.bind (law · c) :=
  early_avg _ μ (fun _ _ _ => by simp only [Table.lazy_sample, avg_then]) p T
theorem value_congr (p : Both E D D₀ ρ) {law law' : D₀ → PMF (ρ × Next D)} (e : ∀ c T (q : ρ → Late E D),
    avg (law c) (fun r => after C E T (q r.1) r.2) = avg (law' c) fun r => after C E T (q r.1) r.2) :
    value C E T p law = value C E T p law' :=
  early_congr _ (fun c f T => (Table.lazy_sample ..).trans ((e c T fun r => drop (fun _ => none) (f (some r))).trans (Table.lazy_sample ..).symm)) p T
theorem whole_value (p : Both E D D₀ ρ) {law : D₀ → Code E (ρ × τ)} {mv : τ → D → Code E (Holder × GeneratorSeed)} (μ : D₀ → PMF (ρ × τ))
    (m : τ → Next D) (e : ∀ c f T, lazy (Top.dist E) (law c >>= f) T true = avg (μ c) fun r => lazy (Top.dist E) (f r) T true)
    (e' : ∀ t d f T, lazy (Top.dist E) (mv t d >>= f) T true = avg (m t d) fun r => lazy (Top.dist E) (f r) T true) :
    lazy (Top.dist E) (whole C E law mv p) T true = value C E T p fun c => (μ c).map fun r => (r.1, m r.2) := by
  refine early_congr _ (fun c f T => (e ..).trans (Eq.symm ((Table.lazy_sample ..).trans ((avg_map ..).trans ?_)))) p T
  refine congrArg _ (funext fun r => early_congr _ (fun d g T => ?_) _ T)
  exact (Table.lazy_sample ..).trans (e' ..).symm
end Graupel.IdealKeygen
