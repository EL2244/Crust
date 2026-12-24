import Nunatak.Whole.Signed.Late.Statement
import Fips204.ReadsOn.Statement
/-! # Nunatak as a whole, where the last verifier reads on

The parties read SampleInBall on 256 bytes of X and go on with a lighter challenge if these run out.
The verifier of the forgery reads on (`whole` in `Fips204/ReadsOn`). The bounds then hold up to the chance that the run
ends with a commitment hash whose answer is short. -/
noncomputable section
namespace Nunatak.Whole.Signed.Late.ReadsOn
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open Fips204 (Xof)
open _root_.ReadsOn (whole RunsOut)
open Nunatak.Whole.Bytes (Both)
open Nunatak.Whole.Late (atRun firsts)
open Nunatak.Whole.Bound (pairs)
open Nunatak.Engine.Keygen.Signed (Scheme Said Plain flat)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable [EarlyRule] {G : Keygen.FieldQ} {κ : Keygen.Kem} {Γ : Scheme} {F : Field₂} {M : EtaMac} {L L' : ℕ} (c : Party)
  (code : Party → Said κ → Bytes) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
  (Fw : PairKey → Sid → Wire.Record F M L) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64)
  (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat)
  (dg : Keygen.Signed.Digest G κ Γ)

/-- How a run ends: the key, message and signature of an output with the log of signing, and whether the forger wins with no test. -/
abbrev End := Option ((PK × Bytes × Sig) × List (Bytes × Option Sig)) × Prop
/-- `Signed.outside` and `Whole.after` up to the last test. -/
def run (H : Bytes → Out) (C : Wire.Code F M L) (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) :
    Keygen.Signed.Adversary G κ Γ (Raw L) (ℕ × End) := do
  let ((k, x), _) ← B.one
  let u ← (signed G κ Γ L c).share k (c + 1)
  let v ← (signed G κ Γ L c).share k (c + 2)
  (k, ·) <$> match u, v with
  | some u, some v =>
    if Agree c expandA u v then do
      let (((m, σ), log, slip), fault) ← handed c e e' Fw H expandA C k u v (B.two k x u.key true)
      pure (some ((.of u.key.1 u.key.2, m, σ), log), slip ∨ fault)
    else pure (none, True)
  | some u, none | none, some u => do
    let (m, σ) ← alone H expandA (B.two k x u.key false)
    pure (some ((.of u.key.1 u.key.2, m, σ), []), False)
  | none, none => pure (none, False)
/-- `later`, with the parties at H and the last verifier at H'. -/
def laterAt (H H' : Bytes → Out) (C : Wire.Code F M L) (strong : Bool) (J : Set ℕ) (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) : ℝ :=
  Keygen.Signed.timed c code D nm Mac prf expandA dg (fun y past N => WinsLater c y past N ∧ y.1 ∈ J) do
    let (k, out, free) ← run c e e' Fw expandA H C B
    (k, ·) <$> out.elim (pure free) fun ((pk, m, σ), log) => do
      pure (((← accepts (fun x => pure (H' x)) 55 pk m σ) ∧ if strong then (m, some σ) ∉ log else m ∉ log.map Prod.fst) ∨ free)
/-- The chance that the end of the run meets E. -/
def ends (H : Bytes → Out) (C : Wire.Code F M L) (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) (E : End → Prop) : ℝ :=
  Keygen.Signed.timed c code D nm Mac prf expandA dg (fun y _ _ => E y.2) (run c e e' Fw expandA H C B)
/-- The chance that the run ends with a commitment hash whose answer is short. -/
def finds (X : Xof) (C : Wire.Code F M L) (B : Forger (signed G κ Γ L c) F M (.plain X.out expandA)) : ℝ :=
  ends c code e e' Fw D nm Mac prf expandA dg X.out C B fun y => ∃ o ∈ y.1, RunsOut X.out o.1.2.2.ct
omit [EarlyRule]

/-- With one hash this is the design's game, and reading on costs `finds`. -/
def Step : Prop := ∀ [EarlyRule] (expandA : Rho → Mat)
    (G : Keygen.FieldQ) (κ : Keygen.Kem) (Γ : Scheme) (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
    (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64)
    (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag) (Fw : PairKey → Sid → Wire.Record F M L)
    (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party) (code : Party → Said κ → Bytes)
    (dg : Keygen.Signed.Digest G κ Γ) (strong : Bool) (J : Set ℕ),
  (∀ H B, laterAt c code e e' Fw D nm Mac prf expandA dg H H C strong J B = later c code e e' Fw D nm Mac prf expandA dg H C strong J B) ∧
  ∀ (X : Xof) B, laterAt c code e e' Fw D nm Mac prf expandA dg X.out (whole X) C strong J B ≤
    later c code e e' Fw D nm Mac prf expandA dg X.out C strong J B + finds c code e e' Fw D nm Mac prf expandA dg X C B
/-- The bounds of `Late.Unforgeable`. -/
def Lead : Prop := ∀ (K : PairKey → Bytes × ℕ → Fin 256) [EarlyRule] (X : Xof) (expandA : Rho → Mat)
    (G : Keygen.FieldQ) (κ : Keygen.Kem) (Γ : Scheme) [Nonempty Γ.Sig] (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
    (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64)
    (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag) (ι : (Fin 11 → Fq) ≃ G.E) (c : Party)
    (code : Party → Said κ → Bytes) (dg : Keygen.Signed.Digest G κ Γ) (B : Forger (signed G κ Γ L c) F M (.plain X.out expandA))
    (J : Set ℕ) (n₁ n d q m r N P : ℕ) (b : Budget),
  Plain Γ code → (∀ ik ρ hs, (dg ik ρ hs).Calls (fun _ => true) 1) → Starts c B n₁ n → Generates c B d q → B.Counts m r →
  B.Within b → B.Requests N → 6 ≤ P →
  let H := X.out
  let W : World := .plain H expandA
  let Fw := Labels.wireDesign e e' L K
  let prf := Bytes.joint L K (Bytes.Kmac.design L' ι K)
  let A := stripped c code dg B
  let B' (j : ℕ) := toOnline W (corrupt c)
    (sim W (corrupt c) (Wire.seeds Fw) (Wire.toLink (corrupt c) C Fw (atRun c D nm Mac prf expandA flat H j A)))
  let w (T : W.Distinguisher (Vec 6 Fq)) := W.mlwe65 (Ladder.widenM widening T)
  let rare := N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * M.forgery + engineLoss F b m r
  let keygen (strong : Bool) := ∑ k ∈ pairs J n₁, Bytes.Kmac.oneKeyLoss ι K c D nm Mac expandA
      (Bytes.oneRun c e e' Fw D nm Mac prf expandA H C strong 0 (Whole.Late.onPair c D nm Mac prf expandA flat k A))
      (d + 2) (q + 302 * d) + binding c code e e' Fw D nm Mac prf expandA dg H C strong B n d q + n ^ 2 / 2 ^ 255
  laterAt c code e e' Fw D nm Mac prf expandA dg H (whole X) C false J B ≤
    ∑ j ∈ firsts J n₁, (W.euf65 true P (toStock W P (B' j)) +
      ∑ τ ∈ range N, (w (detachTest W false (B' j) τ) - w (detachTest W true (B' j) τ) + w (maskTest W P N (B' j) τ)) + rare) +
      keygen false + finds c code e e' Fw D nm Mac prf expandA dg X C B ∧
  laterAt c code e e' Fw D nm Mac prf expandA dg H (whole X) C true J B ≤
    ∑ j ∈ firsts J n₁, (W.suf65 true P (toStock W P (B' j)) +
      ∑ τ ∈ range N, (w (strongDetachTest W false (B' j) τ) - w (strongDetachTest W true (B' j) τ) +
        w (nearTest W N (B' j) τ) + w (strongMaskTest W P N (B' j) τ)) + N * Nunatak.count + N * P / 2 ^ 25600 + rare) +
      keygen true + finds c code e e' Fw D nm Mac prf expandA dg X C B
/-- The last test reads H' alone: a run is won only if its output passes the games' verifier at H', apart from the wins with no test. The term is 0 if no string of 48 bytes has a short answer. -/
def Pins : Prop := ∀ [EarlyRule] (expandA : Rho → Mat)
    (G : Keygen.FieldQ) (κ : Keygen.Kem) (Γ : Scheme) (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
    (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64)
    (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag) (Fw : PairKey → Sid → Wire.Record F M L)
    (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party) (code : Party → Said κ → Bytes)
    (dg : Keygen.Signed.Digest G κ Γ) (strong : Bool) (J : Set ℕ) (X : Xof) B,
  (∀ H', laterAt c code e e' Fw D nm Mac prf expandA dg X.out H' C strong J B ≤
    ends c code e e' Fw D nm Mac prf expandA dg X.out C B fun y => y.2 ∨ ∃ o ∈ y.1, fixed H' (accepts call 55 o.1.1 o.1.2.1 o.1.2.2) = PMF.pure True) ∧
  ((∀ x, ¬ RunsOut X.out x) → finds c code e e' Fw D nm Mac prf expandA dg X C B = 0)
end Nunatak.Whole.Signed.Late.ReadsOn
