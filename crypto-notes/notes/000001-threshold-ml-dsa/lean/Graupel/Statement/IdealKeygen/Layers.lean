import Graupel.Statement.IdealKeygen.Game
import Graupel.Statement.Tamper.Release.Claim
open Graupel.Reductions
/-! # Graupel after the ideal key generation: the problems at width 3.2, and the layers

Each layer is one of Tamper.Release.Claim that also takes the choice. The layers above the ideal signer pass it below and
store the halves c0 of the reply. Once the table is uniform, the coset of Γ goes below together with the later move. -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Finset Function Common Common.Threshold
open Common (Layer)
open Graupel.Proof Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Tamper (Change Named Near Short any late passing wider)
open Graupel.Release (Freed noted)

/-! ## The two problems on the table, with errors of width 3.2 on all rows -/
abbrev openingRows : Rows := { Graupel.openingRows with
  noise := Seal.wrap (each 48 fun _ => (coefficientsOf (gauss 3.2)).map LockRing.element) }
/-- Ring-LWE under the opening key: the problem of Statement/Problems, with the narrower errors. -/
def openingLwe (real : Bool) : Game Unit (fun _ : Unit => openingRows.R × openingRows.R) Bool :=
  oracleGame 1 openingRows.secret fun ok _ => openingRows.samples real ok 0
abbrev circularRows : Rows := { Graupel.circularRows with
  noise := Seal.wrap ((each _ fun _ : Fin rowsUnderSk.length => partsOf (gauss 3.2)).map fun e i => RingSk.reduce _ (RingSk.element (e i))) }
/-- Circular security under sk: the problem of Statement/Problems, with the narrower errors. -/
def circular (real : Bool) : Game Unit (fun _ : Unit => circularRows.R × circularRows.R) Bool :=
  oracleGame 1 circularRows.secret fun sk _ => circularRows.samples real sk (payloadSk (sk, 0) 0 0)

/-! ## Layers that take a choice -/
section
variable {I Q α I' I'' Q' α' D Z τ ρ ρ' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (L : Layer I R α I' R' α')
/-- The layer L, with another first step that also keeps a value t. Before the choice, L answers the calls that o marks, and
each other call gets the reply no. At the first choice, move gives the reply and the new state. -/
def drawn (o : Q → Bool) (no : (x : Q) → R x) (first : I'' → Prog (Q' ⊕ L.Z) (Two R' L.V) (I × τ × L.σ))
    (move : D → τ → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) (ρ × L.σ)) : Layer I (Drawn R D ρ) α I'' R' α' where
  σ := Option τ × L.σ
  Z := L.Z
  V := L.V
  ν := L.ν
  first i := (fun y => (y.1, some y.2.1, y.2.2)) <$> first i
  host
    | .inl x, s => if s.1.isNone ∨ o x then (fun r => (r.1, s.1, r.2)) <$> L.host x s.2 else pure (no x, s)
    | .inr d, s => s.1.elim (pure (none, s)) fun t => (fun r => (some r.1, none, r.2)) <$> move d t s.2
  last a s := L.last a s.2
/-- The same call, to a game that also takes a choice. -/
def widen : (y : Q' ⊕ Z) → Prog ((Q' ⊕ D) ⊕ Z) (Two (Drawn R' D ρ') V) (Two R' V y)
  | .inl x => call (Sum.inl (Sum.inl x))
  | .inr z => call (Sum.inr z)
/-- The layer L, which shows the part shown of its view, sends the choice below, stores the reply by store and passes on up of it. -/
def relayed [Nonempty ρ'] (o : Q → Bool) (no : (x : Q) → R x) (shown : I → I) (up : ρ' → ρ) (store : ρ' → L.σ → L.σ) :
    Layer I (Drawn R D ρ) α I' (Drawn R' D ρ') α' :=
  drawn (R' := Drawn R' D ρ') ⟨L.σ, L.Z, L.V, L.ν, fun i => (L.first i).via widen, fun x s => (L.host x s).via widen, fun a s => (L.last a s).via widen⟩
    o no (fun i => (fun y => (shown y.1, (), y.2)) <$> (L.first i).via widen) fun d _ s =>
      (fun r => let r := r.getD (Classical.arbitrary _); (up r, store r s)) <$> call (Sum.inl (Sum.inr d))
instance [∀ x, Nonempty (R x)] (x : Q ⊕ D) : Nonempty (Named R D x) := by cases x <;> infer_instance
end

/-! ## Down to the ideal signer -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The halves c0 of a table, and the same table of the games below with other halves. -/
def bodies (κ : Keys) : Bodies := (κ.table.bodiesSk, κ.table.bodiesOk)
def below (b : Bodies) (t : Up.Table engine) : Up.Table engine := (fill b (.above t)).below
/-- The reduction to the PRF and the search for a collision draw the values themselves. -/
def toPrf := let L := Tamper.Release.toPrf F T N C
  drawn L (onBelow Move.isOracle) (refusal F T N) (fun i => (fun y => (hide y.1, (), y.2)) <$> L.first i) fun (c : Choice) _ s =>
    (fun κ => (bodies κ, s.1, (κ, fillConfig F T N (bodies κ) s.2.1.2.1, s.2.1.2.2), s.2.2)) <$> sample (c.draw s.2.1.1)
def toCollision := let L := Tamper.toCollision F T N C
  drawn L (onBelow Move.isOracle) (refusal F T N) (fun i => (fun y => (hide y.1, (), y.2)) <$> L.first i) fun (c : Choice) _ s =>
    (fun κ => (bodies κ, s.1, κ, fillConfig F T N (bodies κ) s.2.2.1, s.2.2.2)) <$> sample (c.draw s.2.1)
def toWide := relayed (D := Choice) (Tamper.toWide F T N C) (onBelow Move.isOracle) (refusal F T N) hide id fun (b : Bodies) s =>
  (s.1, ⟨{ s.2.log with pub := fill b s.2.log.pub }, fun i => fillState b (s.2.state i), s.2.numbers⟩)
def control := relayed (D := Choice) (Tamper.control F T N C) (onBelow Wide.Call.isOra) any id id
  fun (b : Bodies) s => (s.1, below b s.2.1, s.2.2)
def toHanded := relayed (D := Choice) (Tamper.toHanded F T N C) (onBelow Wide.Op.isOra) any id id
  fun (b : Bodies) s => (s.1, below b s.2.1, s.2.2)
variable (E)
def toHeld := relayed (D := Choice) (Tamper.toHeld E T N C) (onBelow Up.Held.Ask.isOra) any id id
  fun (b : Bodies) s => (s.1, ⟨below b s.2.T, s.2.d, s.2.y⟩)
def toSign := relayed (D := Choice) (Tamper.Release.toSign E T N C) (onBelow Up.Held.Call.isOra) any id id
  fun (b : Bodies) s => (s.1, below b s.2.1, s.2.2)

/-! ## The solvers on the table -/
/-- A solver that plays the ideal signer with planted halves c1. start gives these halves and a value t for the holder k,
and finish gives the generator's seed and the halves c0 for the choice and the holder with its new Γ. -/
def tabled {Q τ : Type} {R : Q → Type} (start : Sign.Holder → Prog Q R (Bodies × τ))
    (finish : Choice → Sign.Holder → τ → PMF (GeneratorSeed × Bodies)) :=
  let L := late (noted (Reductions.tabled caps engine (R := R) fun _ => pure (0, 0, 0)) id id) Sign.Call.isOra any false
    fun d s => pure (true, ((s.1.1.1, Tamper.shifted d s.1.1.2), s.1.2), s.2)
  drawn (I'' := Unit) L (onBelow Sign.Call.isOra) any (fun _ => do
      let (rho, seed, A) ← sample (unif (Key × Key × Mat)); let k ← sample (Two.Sign.holder engine rho A)
      let r ← (start k).via fun x => call (Sum.inl x)
      pure (⟨rho, k.T, seed, 0, 0⟩, r.2, none, ((⟨rho, seed, A, r.1.1, r.1.2⟩, k, 0), .start, ()), Freed.start))
    fun (c : Choice) t s => do
      let k := { s.2.1.1.2.1 with γ := ← sample (cutGamma s.2.1.1.2.1.s c.centre) }; let r ← sample (finish c k t)
      pure (r.2, s.1, ((s.2.1.1.1, k, r.1), s.2.1.2), s.2.2)
/-- The reduction to ring-LWE under the opening key draws sk and makes the rows under sk itself. -/
def toOpening := tabled (R := fun _ : Unit => openingRows.R × openingRows.R)
  (fun k => do let S ← sample (partsOf sparseTernary); let a ← sample (unif rowsSk.R); let y ← call ()
               pure ((a, arrangeOk y.1 + payloadOkMoved k.D), S, a, y.2))
  fun c k t => do
    let x := (t.1, ← c.values); let b ← narrowSk.body t.2.1 x (payloadSk x k.s k.γ)
    pure (seedOf x, b, arrangeOk t.2.2 + (payloadOkKey x k.s.1 + payloadOkLock k.D))
/-- The reduction to circular security adds the payloads that read no sk. The rows under ok are uniform. -/
def toCircular := tabled (R := fun _ : Unit => circularRows.R × circularRows.R)
  (fun _ => do let y ← call (); let r ← sample (unif (rowsOk.R × rowsOk.R)); pure ((y.1, r.1), y.2, r.2))
  fun c k t => c.seeds.map fun v => (seedOf (0, v), t.1 + payloadSk (0, v) k.s k.γ, t.2)

/-! ## Below the table -/
/-- The coset of Γ and its later move. -/
abbrev Drift := Coset × Near
/-- The holder with a new Γ on this coset, moved. -/
def Drift.move (d : Drift) (k : Sign.Holder) : PMF Sign.Holder := (cutGamma k.s d.1).map fun γ => { k with γ := γ + d.2 }
/-- The layer toCore shows its uniform halves c0 at the choice, keeps the coset, and sends it below with the move of Γ. -/
def toCore := let K := Reductions.toCore engine.toEngine
  let L := late (wider (Graupel.Release.recorded K (⟨0, by simp⟩ : Coset) (fun _ _ _ c => c) fun a s _ => K.last a s) Drift)
    Sign.Call.isOra any none fun (d : GeneratorSeed × Near) s => (fun _ => (true, s)) <$> call (Sum.inl (Sum.inr (s.2, d.2)))
  drawn L (onBelow Sign.Call.isOra) any (fun i => (fun y => ({ y.1 with main := 0, sub := 0 }, (y.1.main, y.1.sub), y.2)) <$> L.first i)
    fun (c : Choice) (b : Bodies) s => pure (b, s.1, s.2.1, c.centre)
def toInner := passing Reductions.toInner Sign.Call.isOra any none (id : Drift → Drift) fun _ s => pure s
/-- The solvers of the generator and of the lock draw Γ at the change. The forger moves the vector that stands for the
rounding error of Γ by the coset and the move. -/
def toBlocks := late (Graupel.Release.toBlocks caps engine) Sign.Call.isOra any false
  fun (d : Drift) s => (fun k => (true, ((k, s.1.1.2), s.1.2), s.2)) <$> sample (d.move s.1.1.1)
def toLock := late (Graupel.Release.toLock caps engine) Sign.Call.isOra any false
  fun (d : Drift) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (d.move s.1.1)
def toForger := late (LastMessage.toForger caps engine.toEngine) Sign.Call.isOra any ([], ⟨[], 0, fun _ => false⟩)
  fun (d : Drift) s => pure (true, { s.1 with r := fun k => s.1.r k + (d.1.1 k + d.2.1 k) }, s.2)
end Graupel.IdealKeygen
