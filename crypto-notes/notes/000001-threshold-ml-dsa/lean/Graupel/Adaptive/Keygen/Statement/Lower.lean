import Graupel.Adaptive.Keygen.Statement.Claim
/-! # Key generation under adaptive corruption, the way back: the layers below the ideal key generation

Part (b) of Theorem B in proofs/adaptive-graupel.md takes the guess of an uploader off the term on key-only forgery. Its
forger runs a true key generation on a dummy key. This file has the layers of Adaptive.Keys with three changes. The shares
that falls show are given. The vector r, which stands for the rounding error of Γ, is named at the change and has no draw
of its own. And the table may hold true rows on dummy secrets. From these it forms the three solvers that still read a guess. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Function Common Graupel.Falls Graupel.Proof
open Common (Layer Game)
open Graupel.Keygen.Whole (Made Place Halves phi)
open Graupel.Tamper (Named Near any late)
open Graupel.Adaptive.After (Signing Staged staged through oracles)
variable (rel : Bool)

/-! ## The vector r -/
/-- What goes below the table is the vector r. After a uniform table it is the centre plus the move. -/
abbrev exactly : After.Drift After.ideal := ⟨Fin 128 → ℝ, fun c d k => c.centre.1 k + d.1 k, fun _ _ γ => .pure γ, id⟩
/-- The static forger that fits the count, on the named r. -/
def toForger : Layer Sign.Given (Named Sign.InReply (Fin 128 → ℝ)) Sign.Output ((Rho × Mat) × Vec 6 Fq) (fun _ : Bytes => Out) (Bytes × Sig) :=
  if rel then late (LastMessage.toForger caps Graupel.engine.toEngine) Sign.Call.isOra any ([], ⟨[], 0, fun _ => false⟩)
    fun r s => pure (true, { s.1 with r }, s.2)
  else late (Graupel.toForger caps Graupel.engine.toEngine) Sign.Call.isOra any ([], ⟨[], 0, fun _ => false⟩)
    fun r s => pure (true, { s.1 with r }, s.2)
/-- The simulator of Graupel.toForger, at all counts, as a game. It draws a stock key, keeps all oracles, and says whether the caller forged on a message
that the count leaves unsigned. -/
def judge : Game Sign.Given (Named Sign.InReply (Fin 128 → ℝ)) Sign.Output :=
  let code := Sign.simulated caps Graupel.engine.toEngine (R := Sign.Inner.Ans) call
  late (Game.on Sign.Inner.dist
    (do let (ρ, A) ← sample (unif (Key × Mat)); let t := image A (← sample Stock.key)
        pure ((ρ, A, t), ((⟨⟨ρ, A, high t⟩, t, 0⟩ : Sign.Plain), Sign.Tries.start, fun _ => none), Release.Freed.start))
    (fun x s => (fun r => (r.1, r.2, s.2.next s.1.2.1 r.2.2.1 x)) <$> Sign.hosting caps code (·.pk) x s.1)
    fun o s => (code s.1.1).forges s.1.1.pk o (if rel then (Release.relisted s.1 s.2.freed).2 else s.1.2))
    Sign.Call.isOra any false fun r s => pure (true, ({ s.1.1 with r }, s.1.2), s.2)
/-- A caller below the table, on fresh blocks and on the static rules. -/
def fresh (X : Sign.Given → Prog _ (Named (Signer.MidReply caps) (Fin 128 → ℝ)) Sign.Output) :=
  (After.toStatic exactly).run ((After.toInner exactly).run X)

/-! ## Given shares -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (x : Party → RQ)
/-- The code c, where the fall of i shows x i + v i. -/
def showing (c : Sums.Code (Two (Signer.Reply caps Graupel.engine) Sums.Place.Ans) (Option (Fin P4) × Vec 5 Fq) Sums.Held) (v : Party → RQ) :=
  { c with fall := fun i s => (fun r : List Sums.Chain × _ => (x i + v i, { s with share := update s.share i (some (x i)), chains := r.1, written := r.2 })) <$>
      sample (Sums.links E i (x i) s.chains s.written) }
variable (E) in
/-- The layer After.toSign with x i in place of a uniform share. -/
def toSign : Layer (Wide.Public Graupel.engine) (Staged Sums.Call.Reply Tamper.Change IdealKeygen.Choice) Wide.Output (Wide.Public Graupel.engine)
    (Signing After.ideal) Wide.Output :=
  through (σ := (Table × (Party → RQ)) × Sums.Tries (Option (Fin P4) × Vec 5 Fq) × Sums.Held)
    (τ := Table × Sums.Tries (Option (Fin P4) × Vec 5 Fq) × Sums.Held) Sums.Place.law
    (fun y s => (fun r => (r.1, s.1, r.2)) <$> (showing (E := E) x (After.calling E s.1.2 s.1.1) s.1.2).serve E s.1.1 T y s.2) id none
    (Sums.toSign E T).first
    (fun y s => if After.isEarly y then (fun r => (r.1, s.1, r.2)) <$> (showing (E := E) x (Sums.calling E s.1) 0).serve E s.1 T y s.2
      else pure (any y, s)) (fun b s => (After.fill b s.1, s.2)) (·.shift) fun d s => ((d.table s.1, d.shares), s.2)
def central (B : After.Adversary After.ideal F T N) : After.Caller After.ideal :=
  (toSign E T x).run ((After.imitate After.ideal F T N).run ((After.front After.ideal F T N).run B))

/-! ## Rows on dummy secrets -/
/-- The vector δ moves the image of the dummy key s to t. -/
def moved (A : Mat) (t : Vec 6 Fq) (s : Pair) : Place → ℤ | .s2 i => ((t - image A s) i).valMinAbs | _ => 0
/-- A layer in the place of After.toCore, with the halves a. At the choice it draws Γ at the centre for s plus the move of the choice, takes the halves
c0 from rows, and adds the rows on δ. At the change it names r, and it gives up if an entry of the draw of Γ lies more than 52 from the point at which it is drawn. -/
def toRows (s : Pair) (a : Halves) (rows : IdealKeygen.Choice → Gamma → PMF Halves) :
    Layer (After.Public Graupel.engine) (Signing After.ideal) Sign.Output Sign.Given (Named (Signer.MidReply caps) (Fin 128 → ℝ)) Sign.Output :=
  let L := Tamper.wider (Signer.toCore caps Graupel.engine) (Fin 128 → ℝ)
  staged (τ := (Halves × Option (Fin 128 → ℝ)) × L.σ) L.ν L.host L.last none
    (fun i => (fun seed => (⟨i.1, i.2.2, seed, 0, 0⟩, (phi (moved i.2.1 i.2.2 s) ⟨⟨i.1, 0, seed, 0, 0⟩, i.2.1, a.1, a.2⟩ 0 0, none),
      ⟨i.1, seed, i.2.1, a.1, a.2⟩)) <$> sample (unif Key))
    (oracles L.host) (fun c u => do
      let Γ ← sample (each 128 fun k => gauss 2 (gammaCentre s k + c.centre.1 k)); let b ← sample (rows c Γ)
      pure (b + u.1.1, (u.1.1, if ∀ k, |Γ k - (gammaCentre s k + c.centre.1 k)| ≤ 52 then some fun k => Γ k - gammaCentre s k else none), u.2))
    fun d u => u.1.2.elim (pure (false, u.2)) fun r => (fun _ => (true, u.2)) <$> call (Sum.inl (Sum.inr fun k => r k + d.2.1 k))
/-- True rows on the secrets κ, with errors of width 3.2. -/
def trueRows (κ : Made) (a : Halves) (c : IdealKeygen.Choice) (Γ : Gamma) : PMF Halves := do
  let sk := (κ.sk, ← c.values)
  pure (← IdealKeygen.narrowSk.body a.1 sk (payloadSk sk κ.s Γ), ← IdealKeygen.narrowOk.body a.2 κ.ok (payloadOk sk κ.s.1 κ.g κ.ok))
/-- A dummy signing key whose key bit is 1. -/
def keyed : PMF Pair := given Stock.key fun s => (⟨0, 0, 0, s⟩ : Made).bit 1 = 1
variable (S : After.Caller After.ideal)
/-- A solver asks once, and then plays judge with the rows that it forms from the reply. -/
def solving {β : Type} (rows : β → PMF (Pair × Halves × (IdealKeygen.Choice → Gamma → PMF Halves))) : Prog Unit (fun _ => β) Bool := do
  let w ← sample (rows (← call ()))
  ((judge rel).run (fresh ((toRows w.1 w.2.1 w.2.2).run S)) ()).via (·.elim)
/-- Circular security, with uniform rows under ok. -/
def toCircular := solving rel S fun y : IdealKeygen.circularRows.R × IdealKeygen.circularRows.R => do
  let s ← keyed; let r ← unif (rowsOk.R × rowsOk.R)
  pure (s, (y.1, r.1), fun c Γ => c.seeds.map fun v => (y.2 + payloadSk (0, v) s Γ, r.2))
/-- Ring-LWE under the opening key, with true rows under sk. -/
def toOpening := solving rel S fun y : IdealKeygen.openingRows.R × IdealKeygen.openingRows.R => do
  let s ← keyed; let sk ← partsOf sparseTernary; let g ← each 5 fun _ => lockSecret; let a ← unif rowsSk.R
  pure (s, (a, arrangeOk y.1 + payloadOkMoved g), fun c Γ => do
    let x := (sk, ← c.values)
    pure (← IdealKeygen.narrowSk.body a x (payloadSk x s Γ), arrangeOk y.2 + (payloadOkKey x s.1 + payloadOkLock g)))
/-- The chance that the norm bit is 0, and the first of 2 ^ 20 draws of sk with this bit, if there is one. -/
def longRate : ℝ := (mean (partsOf sparseTernary) fun sk => if (⟨sk, 0, 0, 0⟩ : Made).bit 0 = 1 then 0 else 1).toReal
def longKey {Q : Type} {R : Q → Type} : Prog Q R (Option Parts) :=
  firstSome ((fun sk => if (⟨sk, 0, 0, 0⟩ : Made).bit 0 = 1 then none else some sk) <$> sample (partsOf sparseTernary)) (2 ^ 20)
/-- The key-only forger beside a norm bit 0. -/
def toLong : Ladder.KeyOnly .rom := fun i => longKey >>= (·.elim (pure ([], ⟨[], 0, fun _ => false⟩)) fun sk => do
  let κ : Made := ⟨sk, ← sample (coefficientsOf ternary), ← sample (each 5 fun _ => lockSecret), ← sample keyed⟩
  let a ← sample (unif Halves)
  (toForger rel).run (fresh ((toRows κ.s a (trueRows κ a)).run S)) i)
end Graupel.Adaptive.Keygen.Back
