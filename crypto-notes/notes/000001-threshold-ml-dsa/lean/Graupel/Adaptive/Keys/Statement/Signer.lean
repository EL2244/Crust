import Graupel.Adaptive.Keys.Statement.Layers
import Graupel.Adaptive.Whole.Statement.Rows
/-! # Graupel under adaptive corruption, after influenced keys: the solvers below the ideal signer

The ideal signer of Adaptive/Whole takes the choice and then the moves of the generator's seed and of Γ. The two solvers on
the table differ for the two sources. After the dealer they are those of Adaptive/Whole, which here show the halves c0 at
the choice. After the ideal key generation they make the rows of IdealKeygen.Layers, for the two problems at width 3.2.
Once the table is uniform, only Γ moves, and the other solvers differ in this move alone. -/
noncomputable section
namespace Graupel.Adaptive.After
export Graupel.Falls.Signer (Holder Public Top Mid Inner Batch)
open Classical Finset Function Common Graupel.Falls Graupel.Proof
open Common (Layer)
open Graupel.Tamper (any late passing shifted)
variable {Q Q' Z σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {S : Source} (rel : Bool)

instance {γ ρ : Type} {C : Sign.Caps} [∀ z, Nonempty (V z)] (x : Signer.Call Z γ) : Nonempty (x.Reply C V ρ) := by
  rcases x with _ | _ | _ | _ | _ | _ <;> infer_instance
/-- The replies of the ideal signer in three stages, and its callers. -/
abbrev Signing (S : Source) := Staged (Signer.Reply caps engine) (GeneratorSeed × Near) S.Choice
abbrev Caller (S : Source) := Public engine → Prog _ (Signing S) Sign.Output
/-- The public data with no half c0. -/
def blank (p : Public engine) : Public engine := { p with main := 0, sub := 0 }
/-- Before the change, host answers the oracle calls alone. The state has a part beside that of host. -/
def oracles (host : (x : Signer.Call Top Batch) → σ → Prog Q' R' (Signer.Reply caps engine x × σ)) (x : Signer.Call Top Batch)
    (s : τ × σ) : Prog Q' R' (Signer.Reply caps engine x × τ × σ) :=
  if x.isOra then (fun r => (r.1, s.1, r.2)) <$> host x s.2 else pure (any x, s)

/-! ## The solvers on the table -/
/-- The layer L, which keeps its halves c0 until the choice, and whose state moves at the change. -/
def later (L : Layer (Public engine) (Signer.Reply caps engine) Sign.Output Unit R Bool) (move : GeneratorSeed × Near → L.σ → L.σ) :
    Layer (Public engine) (Signing dealer) Sign.Output Unit R Bool :=
  staged (τ := Bodies × L.σ) L.ν L.host L.last false (fun i => (fun y => (blank y.1, (y.1.main, y.1.sub), y.2)) <$> L.first i)
    (oracles L.host) (fun _ s => pure (s.1, s)) fun d s => pure (true, move d s.2)
/-- After the dealer: the solvers of ring-LWE under the opening key and of circular security move the seed and Γ. -/
def Dealt.toOpening := later (Signer.toOpening rel) fun d s => ((s.1.1, shifted d s.1.2), s.2)
def Dealt.toCircular := later (Signer.toCircular rel) fun d s => ((s.1.1, shifted d s.1.2), s.2)
/-- A solver that plays the ideal signer with planted halves c1. start gives these halves and a value t for the holder k,
and finish gives the generator's seed and the halves c0 for the choice and the holder with its new Γ. -/
def tabled (start : Holder → Prog Q R (Bodies × τ)) (finish : IdealKeygen.Choice → Holder → τ → PMF (GeneratorSeed × Bodies)) :
    Layer (Public engine) (Signing ideal) Sign.Output Unit R Bool :=
  let L := Signer.tabled caps engine rel (R := R) fun _ => pure (0, 0, 0)
  staged (τ := τ × L.σ) L.ν L.host L.last false (fun _ => do
      let (rho, seed, A) ← sample (unif (Key × Key × Mat)); let k ← sample (Two.Sign.holder engine rho A)
      let r ← (start k).via fun x => call (Sum.inl x)
      pure (⟨rho, k.T, seed, 0, 0⟩, r.2, (⟨rho, seed, A, r.1.1, r.1.2⟩, k, 0), (.start, ()), .start))
    (oracles L.host) (fun c s => do
      let k := { s.2.1.2.1 with γ := ← sample (IdealKeygen.cutGamma s.2.1.2.1.s c.centre) }; let r ← sample (finish c k s.1)
      pure (r.2, s.1, (s.2.1.1, k, r.1), s.2.2))
    fun d s => pure (true, (s.2.1.1, shifted d s.2.1.2), s.2.2)
/-- After the ideal key generation: the solver under the opening key draws sk and makes the rows under sk itself. -/
def Ideal.toOpening := tabled rel (R := fun _ : Unit => IdealKeygen.openingRows.R × IdealKeygen.openingRows.R)
  (fun k => do let S ← sample (partsOf sparseTernary); let a ← sample (unif rowsSk.R); let y ← call ()
               pure ((a, arrangeOk y.1 + payloadOkMoved k.D), S, a, y.2))
  fun c k t => do
    let x := (t.1, ← c.values); let b ← IdealKeygen.narrowSk.body t.2.1 x (payloadSk x k.s k.γ)
    pure (seedOf x, b, arrangeOk t.2.2 + (payloadOkKey x k.s.1 + payloadOkLock k.D))
/-- The solver of circular security adds the payloads that read no sk. The rows under ok are uniform. -/
def Ideal.toCircular := tabled rel (R := fun _ : Unit => IdealKeygen.circularRows.R × IdealKeygen.circularRows.R)
  (fun _ => do let y ← call (); let r ← sample (unif (rowsOk.R × rowsOk.R)); pure ((y.1, r.1), y.2, r.2))
  fun c k t => c.seeds.map fun v => (seedOf (0, v), t.1 + payloadSk (0, v) k.s k.γ, t.2)

/-! ## Below the table -/
/-- What goes below once the table is uniform: a value in Δ, made from the choice and the move of Γ. It gives the law of
the new Γ for the signing key and the old Γ, and the amount by which the forger moves the vector that stands for the rounding error of Γ. -/
structure Drift (S : Source) where
  (Δ : Type) (down : S.Choice → Near → Δ) (gamma : Δ → Pair → Gamma → PMF Gamma) (offset : Δ → Fin 128 → ℝ)
/-- After the dealer, Γ is moved. -/
abbrev dealt : Drift dealer := ⟨Near, fun _ d => d, fun d _ γ => .pure (γ + d), fun d k => d.1 k⟩
/-- After the ideal key generation, Γ is drawn on the named coset and then moved. -/
abbrev drawn : Drift ideal :=
  ⟨IdealKeygen.Drift, fun c d => (c.centre, d), fun d s _ => (IdealKeygen.cutGamma s d.1).map (· + d.2), fun d k => d.1.1 k + d.2.1 k⟩
variable (D : Drift S)
/-- The holder with the new Γ. -/
def Drift.move (d : D.Δ) (k : Holder) : PMF Holder := (D.gamma d k.s k.γ).map fun γ => { k with γ }
/-- The layer toCore shows its uniform halves c0 at the choice, and it sends the value in Δ below at the change. The moved
seed is uniform, so its move is dropped. -/
def toCore : Layer (Public engine) (Signing S) Sign.Output Sign.Given (Named (Signer.MidReply caps) D.Δ) Sign.Output :=
  let L := Tamper.wider (Signer.toCore caps engine) D.Δ
  staged (τ := (Bodies × Option S.Choice) × L.σ) L.ν L.host L.last none
    (fun i => (fun y => (blank y.1, ((y.1.main, y.1.sub), none), y.2)) <$> L.first i) (oracles L.host)
    (fun c s => pure (s.1.1, (s.1.1, some c), s.2))
    fun d s => s.1.2.elim (pure (false, s.2)) fun c => (fun _ => (true, s.2)) <$> call (Sum.inl (Sum.inr (D.down c d.2)))
/-- The layers toInner and late pass this value on. -/
def toInner := passing (Signer.toInner caps) Signer.Call.isOra any none (id : D.Δ → D.Δ) fun _ s => pure s
def toStatic := passing (Signer.late caps engine) Signer.Call.isOra any none (id : D.Δ → D.Δ) fun _ s => pure s
/-- The solvers of the generator and of the lock take the new Γ at the change. -/
def toBlocks := late (Signer.toBlocks caps engine rel) Signer.Call.isOra any false
  fun (d : D.Δ) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (D.move d s.1.1)
def toLock := late (Signer.toLock caps engine rel) Signer.Call.isOra any false
  fun (d : D.Δ) s => (fun k => (true, k, s.2)) <$> sample (D.move d s.1)
/-- The static forger that fits the count, which moves its vector r. -/
def toForger := if rel then late (LastMessage.toForger caps engine.toEngine) Sign.Call.isOra any ([], ⟨[], 0, fun _ => false⟩)
    fun (d : D.Δ) s => pure (true, { s.1 with r := fun k => s.1.r k + D.offset d k }, s.2)
  else late (Graupel.toForger caps engine.toEngine) Sign.Call.isOra any ([], ⟨[], 0, fun _ => false⟩)
    fun (d : D.Δ) s => pure (true, { s.1 with r := fun k => s.1.r k + D.offset d k }, s.2)

/-! ## The terms -/
/-- The advantages against ring-LWE under the opening key and against circular security, after the dealer. -/
def Dealt.table (B : Caller dealer) : ℝ :=
  advantage openingLwe ((Dealt.toOpening rel).run B ()) + advantage circular ((Dealt.toCircular rel).run B ())
/-- The same after the ideal key generation, for the two problems at width 3.2. -/
def Ideal.table (B : Caller ideal) : ℝ :=
  advantage IdealKeygen.openingLwe ((Ideal.toOpening rel).run B ()) + advantage IdealKeygen.circular ((Ideal.toCircular rel).run B ())
variable (B : Caller S)
/-- The caller once the table is uniform, and once the blocks are fresh. -/
def tableless := (toCore D).run B
def freshBlocks := (toInner D).run (tableless D B)
/-- The advantage against the generator. -/
def advGenerator : ℝ := advantage generator ((toBlocks rel D).run (tableless D B) ())
set_option exponentiation.threshold 500 in
/-- The five advantages against the lock's module-LWE. -/
def advLock : ℝ := ∑ m, advantage lockLwe ((Centre.reduction (Sign.setup caps engine) m).run ((toLock rel D).run (freshBlocks D B)) ())
/-- Key-only forgery against the stock verifier of ML-DSA-65, under a stock key on ideal draws, of which the forger sees
all of t. -/
def advForgery : ℝ := World.rom.nma65 true ((toForger rel D).run ((toStatic D).run (freshBlocks D B)))
end Graupel.Adaptive.After
