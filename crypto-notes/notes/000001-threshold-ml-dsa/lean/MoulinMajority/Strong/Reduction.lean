import MoulinMajority.Model.KeyOnly
import Common.Hardness
/-! # The strong game against the ideal signer, and its two solvers

The ideal signer is that of `Model/IdealSigner`. Its caller now wins with more valid signatures on one μ than calls of release
showed a response for. Either two of the signatures share w₁, and their difference solves MSIS, or one of them lies at a point μ ‖ w₁
that no released attempt picked.

For the second case the simulator writes H as seldom as it can. It draws v and the accept bit b at the commitment. If b = 0 it shows a
uniform w and writes nothing. If b = 1 it first seeks a value of H whose challenge passes the filter, forms w from it, reads H at the 16
ranked points and writes its value over the first one that passes. Nothing shows b before the release, so a point that was not released
is unwritten with chance at least 1 - max p₀(v) ≥ 0.393. -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong
open Classical Function Shared.Games MoulinMajority.Reduction
open Moulin.Proof.Box (Ora Caps KeyState Attempts Attempt)
open Moulin.Proof.Chain (Cover rate centre width)
open Shared.Gauss (Chal Key)
open Shared.Gauss.Numbers (gaussAt coin)
variable (C : Caps)

/-! ## The game -/
/-- A message with a list of decoded signatures. -/
abbrev Many := Bytes × List Sig
/-- The signatures are distinct, Verify_internal accepts each, and they outnumber the releases, which n counts for each μ. -/
def outnumber {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (pk : PK) (n : Bytes → ℕ∞) (o : Many) : M Bool := do
  let ok ← o.2.mapM (KeyOnly.accepts hash 55 pk o.1); let mu ← digest hash pk o.1
  pure (decide ((∀ v ∈ ok, v) ∧ o.2.Nodup ∧ n mu < o.2.length))
/-- The key number and μ of an attempt whose release shows a response, read in the state before the call. -/
def shown (l : List KeyState) : (x : IdealSigner.Call) → x.Reply → List (ℕ × Bytes)
  | .under κ (.use (.release no i)), some (some _) => match (l[κ]?.bind (·.tries.get no i)).map Attempt.stage with
    | some (.gated mu ..) => [(κ, mu)]
    | _ => []
  | _, _ => []
/-- The caller names a key number with its signatures. The game keeps the list of releases beside the ideal signer's state. -/
def idealGame : Game Unit IdealSigner.Call.Reply (ℕ × Many) := .on Ora.law (pure ((), [], []))
  (fun x (σ : List KeyState × List (ℕ × Bytes)) =>
    (fun y => (y.1, y.2, shown σ.1 x y.1 ++ σ.2)) <$> IdealSigner.answer C (IdealSigner.step C) x σ.1)
  fun o σ => (σ.1[o.1]?.bind (·.live)).elim (pure false) fun k =>
    outnumber (fun y => call (Ora.h y)) k.1 (fun mu => σ.2.count (o.1, mu)) o.2
abbrev Caller := Unit → Prog IdealSigner.Call IdealSigner.Call.Reply (ℕ × Many)

/-! ## The layers of the first reduction, which now hand on the list -/
def oneKey (κ : ℕ) : Layer Unit IdealSigner.Call.Reply (ℕ × Many) Unit IdealSigner.Call.Reply (ℕ × Many) :=
  { Reduction.oneKey C κ with last := fun o _ => pure (if o.1 = κ then (0, o.2) else (1, [], [])) }
def keyFree : Layer Unit IdealSigner.Call.Reply (ℕ × Many) Mat Ask.Reply Many :=
  { Reduction.keyFree C with last := fun o _ => pure (if o.1 = 0 then o.2 else ([], [])) }
abbrev Inner := Mat → Prog Reduction.Ask Reduction.Ask.Reply Many

/-! ## The key-only forger -/
/-- The first of n fresh values whose challenge passes the filter. -/
def seek (set : Cover) : ℕ → P (Option (Out × Chal))
  | 0 => pure none
  | n + 1 => do
    let o ← sample (unif Out); let c ← sampleInBall <$> Chain.read set (take 48 o)
    if Filter c then pure (some (o, c)) else seek set n
/-- The input μ ‖ w₁ of H at an offset. -/
def point (A : Mat) (mu : Bytes) (wt : Digits) (k : Fin 8192) : Bytes := mu ++ w1Encode (bucket (moved A wt k))
/-- The calls on attempts, from t alone, with at most one write for each attempt. The fields for mask and noise hold v and b. -/
def sparse (r : Row) (pk : PK) (T : Vec 6 Fq) :
    (u : IdealSigner.Use) → Attempts × Cover → P (Option (u.Value × Attempts × Cover))
  | .commit no i m W, (t, set) => match t.get no i with
    | some τ@{ stage := .made, .. } => if t.mus.length < C.opens then do
        let mu ← digest (Chain.read set) pk m; let v ← sample (unif Moulin.Fp); let b ← sample (coin (rate r v))
        let o ← if b then seek set 4096 else pure none
        let Z ← sample (gaussAt (width r.d1) (width r.d2) (centre r τ))
        let w ← o.elim (sample (unif _)) fun o => pure (Common.image pk.A Z - scale o.2 T)
        let wt := enc' 14 (w + W); let p ← pickOffset r (Chain.read set) pk.A mu wt
        let y : Option Pick × Cover × Pair := match o, p with
          | some o, some p => (some ⟨p.k, take 48 o.1, o.2⟩, update set (point pk.A mu wt p.k) (some o.1), Z)
          | _, _ => (p, set, 0)
        pure (some (w, { t.put no i { τ with gn := b.toNat, gr := v, y := y.2.2, stage := .opened mu w y.1 } with mus := mu :: t.mus }, y.2.1))
      else pure none
    | _ => pure none
  | .test no i c, (t, set) => pure <| match t.get no i with
    | some τ@{ stage := .opened mu w p, .. } => some (τ.gr, t.put no i { τ with stage := .gated mu w p c τ.gr }, set)
    | _ => none
  | .release no i, (t, set) => pure <| match t.get no i with
    | some τ@{ stage := .gated _ _ (some p) c _, .. } => if p.c = c then
        some (if τ.gn = 1 then some (modq τ.y.1) else none, t.put no i { τ with stage := .done }, set) else none
    | _ => none
  | u, x => Reduction.simulate C r pk T u x
/-- Each signature with the point at which the verifier reads H. A list that wins may be cut to one more than the cap on attempts. -/
def marked (set : Cover) (pk : PK) (o : Many) : P (List (Sig × Bytes)) := (o.2.take (C.opens + 1)).mapM fun σ =>
  (fun x => (σ, x.1 ++ w1Encode x.2.1)) <$> recompute (Chain.read set) pk o.1 σ
/-- The message with the first signature whose point was not written. -/
def unwritten (o : Many) (s : Chain.State) : P (Bytes × Sig) := (fun l => (o.1, ((l.find? fun x => s.set x.2 = none).map (·.1)).getD
    ⟨[], 0, fun _ => false⟩)) <$> s.named.elim (pure []) fun n => marked C s.set (s.pk n.2) o
def solver : Layer Mat Ask.Reply Many (Mat × Vec 6 Fq) (fun _ : Bytes => Out) (Bytes × Sig) where
  σ := Chain.State
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i.1, .start i.1 i.2)
  host x s := Chain.upper (reply (sparse C) x s)
  last o s := Chain.upper (unwritten C o s)
/-- The forger draws the coins uniformly among those that give the problem's ρ. -/
def forger (B : Caller) (i : (Key × Mat) × Vec 6 Fq) : P (Bytes × Sig) := do
  let ω ← sample (given (unif Omega) (rhoOf · = i.1.1))
  (solver C).run (({ keyFree C with first := fun A => pure ((), A, ω, none) } : Layer ..).run B) (i.1.2, i.2)

/-! ## The solver for MSIS -/
/-- It draws a key of its own under the problem's matrix, answers as the ideal signer does, and subtracts two responses at one point. -/
def twinSolver : Layer Mat Ask.Reply Many (Rho × Mat) (fun _ : Bytes => Out) (Vec 5 Fq × Vec 6 Fq) where
  σ := Pair × Chain.State
  Z := Empty
  V := Nothing
  ν e := e.elim
  first a := (fun s => (a.2, s, .start a.2 (Common.image a.2 s))) <$> sample keyLaw
  host x σ := Chain.upper ((fun y => (y.1, σ.1, y.2)) <$> reply (fun r pk _ u z =>
    Option.map (fun y => (y.1, y.2, z.2)) <$> IdealSigner.use C (Chain.read z.2) r σ.1 pk u z.1) x σ.2)
  last o σ := Chain.upper ((fun l => let x := ((l ×ˢ l).find? fun e => e.1.2 = e.2.2 ∧ e.1.1.z ≠ e.2.1.z).elim 0 fun e => e.1.1.z - e.2.1.z
    (x, -σ.2.A.app x)) <$> σ.2.named.elim (pure []) fun n => marked C σ.2.set (σ.2.pk n.2) o)
def twin (B : Caller) : Rho × Mat → P (Vec 5 Fq × Vec 6 Fq) := (twinSolver C).run ((keyFree C).run B)

/-- The loss for one key: the hidden verdict costs the factor 2.55 on the forger's advantage x, and y is that of the solver for MSIS. -/
def keyLoss (x y : ℝ) : ℝ := 1.07 * (2.55 * x) ^ (511 / 512 : ℝ) + 1.03 * y ^ (4095 / 4096 : ℝ) + 1 / 2 ^ 133
end MoulinMajority.Strong
