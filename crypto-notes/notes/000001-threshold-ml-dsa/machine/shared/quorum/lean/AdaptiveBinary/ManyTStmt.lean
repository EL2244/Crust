import Adaptive.ManyT
import AdaptiveBinary.Stmt
/-! The strong form with a clock, on machine code. -/
namespace Threshold.Moulin
open Skel Processor
open E2E (Mat Sis)

def StrongOnTA {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
    (red : (Num → Com) → Clock → AdvA (TimedOn ι) Many → Size → RedM × RedA × (Mat → List Fields.Fq → Dist Sis) × KemA) : Prop :=
  ∀ W C A z ν γ, 0 < C.per → Within (·.1.cmd) W A z ν γ → A.Budget (·.cost (offT B code) 0) 0 →
    Three (fun ok => chance (adaptive (fun c : TimedOn ι => c.1.cmd) fun W s c => stepMT (machine B code c.2) C W s c.1)
      (W, start _, {}, []) (wonMT (codeMachine code) C Fips.verify ok) A) (red W C A z) z ν γ
end Threshold.Moulin
