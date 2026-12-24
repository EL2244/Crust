import Adaptive.Stmt
import Model.AN.Kem
/-! Unforgeability under adaptive corruptions that also reveal the coins of make. -/
namespace Threshold.Moulin
open Skel Classical
open E2E (Y Mat Sb Sol advMLWE succSTM bytesOf)
open E2E.AK (OQ OA advOpen)

/-- ML-KEM-768 with the seed (d, z) as secret key. -/
noncomputable def seedsK : E2E.AN.Seeds mlkem := ⟨(Orc.octets 64).map fun x => ((Kem.keyGen x).1, x), fun x => (Kem.keyGen x).2⟩
noncomputable abbrev mlkemS := seedsK.kem
variable {Q σ : Type}
/-- m, where make runs on the coins x. -/
def Machine.fix (m : Machine Q σ) (x : Bytes) : Machine Q σ := { m with exec := fun e s i => m.exec e s (if e = .make then { i with coins := x } else i) }
/-- The game st x, in which make runs on x. The coins of a party without a key are kept, and its corruption reveals them in front of the secret. -/
noncomputable def shown {C τ : Type} (cmd : C → Option (Cmd Q)) (st : Bytes → State σ τ → Adaptive C → Prog Q Y ((Ans ⊕ Loot σ) × State σ τ))
    (s : State σ τ × (Id → Bytes)) : Adaptive C → Prog Q Y ((Ans ⊕ Loot σ) × State σ τ × (Id → Bytes))
  | .base c => .coin (iid (Dist.unif (MM.univ Y)) 2) fun ys => (st (ys.flatMap bytesOf) s.1 (.base c)).map fun r =>
      (r.1, r.2, fun p => if cmd c = some (.make p) ∧ s.1.2.1.ek p = none then ys.flatMap bytesOf else s.2 p)
  | .corrupt p => (st [] s.1 (.corrupt p)).map fun r => (r.1.map id fun l => { l with secret := s.2 p ++ l.secret }, r.2, s.2)
structure RedS : Type 1 where
  dist : Mat → List Fields.Fq → Dist Bool
  solve : Sb → Mat → List Fields.Fq → Prog Bytes Y Sol
  kem : Prog (OQ mlkemS) (OA mlkemS) Unit
/-- Bounds, where an opening of ML-KEM reveals the seed. -/
def BoundsS (x : Rat) (B : RedS) (z : Size) (ν : Nat) (γ : Rat) : Prop :=
  x ≤ 21 / 20 * (z.g * (153 / 100 * (advMLWE B.dist + succSTM B.solve) + 1 / 2 ^ 195 + seeds (z.all 0) z.n) + checks z ν +
      advOpen mlkemS z.k z.r B.kem + deltaA γ (z.all 0) z.n (z.k * z.r)) ∧
    B.kem.Budget OQ.isUse (2 ^ 9 * z.n) ∧ B.kem.Budget OQ.isTest (z.all 0) ∧ ∀ sb M t, Prog.Budget (fun _ => 1) (B.solve sb M t) (z.all 0)
def SecureS (code : Entry → Lang.Proc) (red : (Num → Com) → AdvA (Cmd XQ) Forgery → Size → RedS) : Prop :=
  ∀ W A z ν γ, Within some W A z ν γ → BoundsS (chance (shown some fun x => stepA ((codeMachine code).fix x)) ((W, start _, ()), fun _ => [])
    (fun o s => won (codeMachine code) s.1.1 s.1.2.1 Fips.verify o) A) (red W A z) z ν γ
def SecureTS (code : Entry → Lang.Proc) (red : (Num → Com) → Clock → AdvA (Timed XQ) Forgery → Size → RedS) : Prop :=
  ∀ W C A z ν γ, 0 < C.per → Within Timed.cmd W A z ν γ → BoundsS (chance (shown Timed.cmd fun x => stepTA ((codeMachine code).fix x) C)
    ((W, start _, {}), fun _ => []) (fun o s => wonT (codeMachine code) s.1.1 C Fips.verify o s.1.2) A) (red W C A z) z ν γ
end Threshold.Moulin
