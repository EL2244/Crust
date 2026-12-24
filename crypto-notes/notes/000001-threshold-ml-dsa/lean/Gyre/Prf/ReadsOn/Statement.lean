import Gyre.Prf.Statement
import Gyre.Engine.ReadsOn.Statement
/-! # Gyre's engine where the last verifier reads on, for quantum adversaries

The parties read SampleInBall on 256 bytes of `X.out`. The verifier of the forged signature reads on (`Fips204/ReadsOn`). -/
noncomputable section
namespace Gyre.Prf.ReadsOn
open Common Quantum _root_.ReadsOn
open Gyre.Engine (Setup ByCircuits)
open Gyre.Engine.ReadsOn (wins finds)

/-- The bound of `Prf.Short`, on the chance of a forgery less the chance that the run ends with a short answer. -/
def Quantum : Prop := ∀ (p : Setup) (X : Fips204.Xof) E (A : Attacker Unit (Engine.Move p) (fun _ => List Fq) (Engine.Name p × Bytes × Sig))
  (F : Family (Engine.Ask.Reply (p := p))) (NG N a q d h M L : ℕ), p.Ok → A.Caps Engine.hashes 1 q d h → Law.Calls Engine.driving (A.shadow ()) a →
  Sends Engine.hashes A.shadow M → 6 ≤ L → let H := X.out
  let on g := Engine.onlineLayer (p := p) H E g N; let c := onlineCode H E; let n := Engine.perMove p * (M + 2) + h
  let e := (8 * d * q + 2 * (h + p.N * a)) * Engine.luck p + gains H E A on (fun _ => F) c NG n
  ByCircuits H E L A (fun g => keyed (on g) F) (wins H (whole X) E NG N (A.shadow ()) - finds H E (A.shadow ())) e NG N q d h
end Gyre.Prf.ReadsOn
