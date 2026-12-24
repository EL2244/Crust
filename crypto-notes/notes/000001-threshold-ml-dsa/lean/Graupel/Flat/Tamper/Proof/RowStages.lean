import Common.Ladder.Proof.Merge
import Graupel.Flat.Proof.Table.Rows
import Graupel.Flat.Tamper.Proof.Tools
import Graupel.Proof.IdealKeygen.Early
open Common.Hop
/-! # Flat Graupel after a choice and a change: the three stages of a run against the ideal signer

Before the choice and before the change the caller reads oracles alone. After the change it meets the ideal signer. -/
noncomputable section
namespace Graupel.Flat.Tamper.Stages
open Classical Function Common
open Graupel.Proof.Sign (Caps)
open Graupel.Tamper (Named any late mm mb bm)
open Graupel.IdealKeygen (drawn drop serve_first early_via early_avg early_congr)
open Graupel.Flat.Signer hiding late drawn Named early
open Graupel.Flat.Signer.Routes
open scoped ENNReal
variable {X τ β Z σ : Type} {V : Z → Type} (K : Caps)

abbrev Held := Holder × GeneratorSeed
abbrev Now := Routes.State
abbrev Run (α : Type) := Prog Top Top.Ans α
abbrev Late := Prog (Signer.Call Top Signer.Batch ⊕ Shift) (Named TopReply Shift) Signer.Output
abbrev Both (X : Type) := Prog ((Signer.Call Top Signer.Batch ⊕ Shift) ⊕ X) (IdealKeygen.Drawn (Named TopReply Shift) X Bodies) Signer.Output
abbrev fresh (k : Held) : Now := (k, Tries.start, ())
abbrev serving := Signer.hosting K (signing K) (·.1.pk)
abbrev verdict (o : Signer.Output) (s : Now) : Run Bool := (signing K s.1).forges s.1.1.pk o s.2
/-- The answers before the change. -/
def waiting : (x : Signer.Call Top Signer.Batch) → Run (TopReply x) | .ora z => call z | x => pure (any x)
def waiting' : (x : Signer.Call Top Signer.Batch ⊕ Shift) → Run (Named TopReply Shift x) | .inl x => waiting x | .inr _ => pure ()
/-- The run from the choice on, where mv gives the holder and the seed at the change. -/
def middle (mv : Shift → Run Held) : Late → Run Bool := IdealKeygen.early waiting fun d g => mv d >>= fun k =>
  (drop (fun _ => ()) (g ())).serve (serving K) (fresh k) >>= fun y => verdict K y.1 y.2
/-- The whole run, where law gives the reply to the choice. -/
def whole (law : X → Run (Bodies × τ)) (mv : τ → Shift → Run Held) : Both X → Run Bool :=
  IdealKeygen.early waiting' fun c f => law c >>= fun r => middle K (mv r.2) (drop (fun _ => none) (f (some r.1)))

/-- A host whose states before the choice, before the change and after it are s₀, s₁ and s₂. -/
theorem run_whole (r : (z : Top) → Prog Z V z.Ans) {h : (x : (Signer.Call Top Signer.Batch ⊕ Shift) ⊕ X) → σ →
    Prog Z V (IdealKeygen.Drawn (Named TopReply Shift) X Bodies x × σ)}
    {l : Signer.Output → σ → Prog Z V Bool} (law : X → Run (Bodies × τ)) (mv : τ → Shift → Run Held)
    (s₀ : σ) (s₁ : τ → σ) (s₂ : τ → Now → σ) (pre₀ : ∀ x, h (.inl x) s₀ = (·, s₀) <$> (waiting' x).via r)
    (pre₁ : ∀ t x, h (.inl (.inl x)) (s₁ t) = (·, s₁ t) <$> (waiting x).via r)
    (step : ∀ t x s, h (.inl (.inl x)) (s₂ t s) = (fun y => (y.1, s₂ t y.2)) <$> (serving K x s).via r)
    (choose : ∀ c, h (.inr c) s₀ = (fun y => (some y.1, s₁ y.2)) <$> (law c).via r)
    (change : ∀ t d, h (.inl (.inr d)) (s₁ t) = (fun k => ((), s₂ t (fresh k))) <$> (mv t d).via r)
    (idle₁ : ∀ t c, h (.inr c) (s₁ t) = pure (none, s₁ t)) (idle₂ : ∀ t c s, h (.inr c) (s₂ t s) = pure (none, s₂ t s))
    (idle₃ : ∀ t d s, h (.inl (.inr d)) (s₂ t s) = pure ((), s₂ t s)) (last₀ : ∀ a, l a s₀ = pure false)
    (last₁ : ∀ t a, l a (s₁ t) = pure false) (last₂ : ∀ t a s, l a (s₂ t s) = (verdict K a s).via r) (p : Both X) :
    (p.serve h s₀ >>= fun y => l y.1 y.2) = (whole K law mv p).via r := by
  have third (t) (q : Both X) (s) : (q.serve h (s₂ t s) >>= fun y => l y.1 y.2) = ((drop (fun _ => ())
      (drop (fun _ => none) q)).serve (serving K) s >>= fun y => verdict K y.1 y.2).via r := by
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
  have second (t) (q : Both X) : (q.serve h (s₁ t) >>= fun y => l y.1 y.2) = (middle K (mv t) (drop (fun _ => none) q)).via r := by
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
theorem serving_ora (r : (z : Top) → Prog Z V z.Ans) (z) (s : Now) :
    (serving K (.ora z) s).via r = (·, s) <$> (call z).via r :=
  (Hop.via_map ..).trans ((congrArg _ ((Hop.via_map ..).trans (congrArg _ (Hop.via_map ..)))).trans ((mm ..).trans (mm ..)))
/-- At the change, M_w is read and the holder moves. -/
def shifting (k : Held) (d : Shift) : Run Held := (d.move · k) <$> call (Sum.inr (Fixed.wMatrix d.place))
/-- A layer that plays the ideal signer on the routes r, with the choice and the change. -/
theorem run_layer {I I' I₀ Q τ₀ : Type} {R : Q → Type} (M : Layer I TopReply Signer.Output I' R Bool)
    (r : (z : Top) → Prog (Q ⊕ M.Z) (Two R M.V) z.Ans) (φ : Now → M.σ)
    (step : ∀ x s, M.host x (φ s) = (fun y => (y.1, φ y.2)) <$> (serving K x s).via r)
    (last : ∀ a s, M.last a (φ s) = (verdict K a s).via r) {move}
    (moved : ∀ d k, move d (φ (fresh k)) = (fun k => (true, φ (fresh k))) <$> (shifting k d).via r) {first : I₀ → _} {choose}
    (law : X → Run (Bodies × Held)) (t : τ₀) (k)
    (chosen : ∀ c, choose c t (none, φ (fresh k)) = (fun y => (y.1, none, φ (fresh y.2))) <$> (law c).via r) (p : Both X) :
    let L := drawn (late M Signer.Call.isOra any false move) (onBelow Signer.Call.isOra) any first choose
    (p.serve L.host (some t, none, φ (fresh k)) >>= fun y => L.last y.1 y.2) = (whole K law shifting p).via r := by
  have ora (z s) : M.host (.ora z) (φ s) = (·, φ s) <$> (call z).via r :=
    (step ..).trans ((congrArg _ (serving_ora ..)).trans (mm ..))
  refine run_whole K r law _ _ (fun k => (none, none, φ (fresh k))) (fun _ s => (none, some true, φ s)) (fun x => ?_)
    (fun k x => ?_) (fun _ x s => ?_) (fun c => ?_) (fun k d => ?_) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ a s => (id_map _).trans (last a s)) p
  · rcases x with (z | _ | _) | _
    exacts [(mm ..).trans ((congrArg _ (ora ..)).trans (mm ..)), rfl, rfl, rfl]
  · rcases x with z | _ | _
    exacts [(mm ..).trans ((congrArg _ (ora ..)).trans (mm ..)), rfl, rfl]
  · exact (mm ..).trans ((congrArg _ (step ..)).trans (mm ..))
  · exact (congrArg _ (chosen c)).trans (mm ..)
  · exact (mm ..).trans ((congrArg _ (moved ..)).trans (mm ..))

/-! ## Values -/
/-- The law of the holder and the seed at each change and each value of M_w. -/
abbrev Next := Shift → WMatrix → PMF Held
def reading (m : Next) (d : Shift) : Run Held := call (Sum.inr (Fixed.wMatrix d.place)) >>= fun W => sample (m d W)
def after (T : Tab Top.Ans) (q : Late) (m : Next) : ℝ≥0∞ := lazy Top.dist (middle K (reading m) q) T true
abbrev Law (X : Type) := X → PMF (Bodies × Next)
/-- The chance of a win from the table T, where law gives the reply to the choice and the law at the change. -/
def value (T : Tab Top.Ans) (p : Both X) (law : Law X) : ℝ≥0∞ := lazy Top.dist (whole K (fun c => sample (law c)) reading p) T true
variable {K} {T : Tab Top.Ans}
theorem lazy_read (ν : (z : Z) → PMF (V z)) (z : Z) (f : V z → Prog Z V Bool) (T : Tab V) :
    lazy ν (call z >>= f) T true = avg (lazyT ν (call z) T) fun r => lazy ν (f r.1) r.2 true :=
  (congrArg (· true) (lazy_bind ..)).trans (bind_true ..)
theorem lazy_reading (m : Next) (d) (f : Held → Run Bool) (T) : lazy Top.dist (reading m d >>= f) T true =
    avg (lazyT Top.dist (call (R := Top.Ans) (Sum.inr (Fixed.wMatrix d.place))) T) fun r =>
      avg (m d r.1) fun k => lazy Top.dist (f k) r.2 true :=
  (congrArg (lazy _ · T true) (Law.bind_assoc ..)).trans ((lazy_read ..).trans (congrArg _ (funext fun _ => Routes.lazy_sample ..)))
theorem after_avg (q : Late) (μ : PMF β) (m : β → Next) :
    avg μ (fun b => after K T q (m b)) = after K T q fun d W => μ.bind (m · d W) :=
  early_avg _ μ (fun _ _ _ => by simp only [lazy_reading, avg_then, avg_comm μ]) q T
theorem value_avg (p : Both X) (μ : PMF β) (law : β → Law X) :
    avg μ (fun b => value K T p (law b)) = value K T p fun c => μ.bind (law · c) :=
  early_avg _ μ (fun _ _ _ => by simp only [Routes.lazy_sample, avg_then]) p T
theorem value_congr (p : Both X) {law law' : Law X} (e : ∀ c T (q : Bodies → Late),
    avg (law c) (fun r => after K T (q r.1) r.2) = avg (law' c) fun r => after K T (q r.1) r.2) :
    value K T p law = value K T p law' :=
  early_congr _ (fun c f T => (Routes.lazy_sample ..).trans ((e c T fun r => drop (fun _ => none) (f (some r))).trans (Routes.lazy_sample ..).symm)) p T
theorem whole_value (p : Both X) {law : X → Run (Bodies × τ)} {mv : τ → Shift → Run Held} (μ : X → PMF (Bodies × τ))
    (m : τ → Next) (e : ∀ c f T, lazy Top.dist (law c >>= f) T true = avg (μ c) fun r => lazy Top.dist (f r) T true)
    (e' : ∀ t d f T, lazy Top.dist (mv t d >>= f) T true = lazy Top.dist (reading (m t) d >>= f) T true) :
    lazy Top.dist (whole K law mv p) T true = value K T p fun c => (μ c).map fun r => (r.1, m r.2) := by
  refine early_congr _ (fun c f T => (e ..).trans (Eq.symm ((Routes.lazy_sample ..).trans ((avg_map ..).trans ?_)))) p T
  exact congrArg _ (funext fun r => early_congr _ (fun d g T => (e' ..).symm) _ T)
theorem shifting_eq (k : Held) (d) (f : Held → Run Bool) (T) : lazy Top.dist (shifting k d >>= f) T true =
    lazy Top.dist (reading (fun d W => .pure (d.move W k)) d >>= f) T true := by
  rw [lazy_reading, shifting, bm, lazy_read]
  exact congrArg _ (funext fun r => (avg_pure _ fun k => lazy Top.dist (f k) r.2 true).symm)
/-- A cell that the law does not read may be left empty. -/
theorem value_put (p : Both X) (law : Law X) (z) (h : T z = none) :
    avg (Top.dist z) (fun v => value K (Routes.put T z v) p law) = value K T p law :=
  ((congrArg (· true) (Ladder.lazy_early _ _ T z h)).trans (bind_true ..)).symm
end Graupel.Flat.Tamper.Stages
