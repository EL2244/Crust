import Model.Stmt
import Model.LF.Layer
/-! The end of the chain for the functionality with seeds. -/
namespace E2E
open MM Fields Classical Skel

abbrev KoMap := AnaL → Nat → (Env → Adv2) → Forger
/-- The additive terms for one key, for qH calls of H and qM other calls of the functionality. -/
def AnaL.δs (H : AnaL) (n qH qM : Nat) : Rat := H.δ n (qH + 2 * qM + 2) + δ2 n qH qM
def StmtG (ko : KoMap) : Prop :=
  ∀ (H : AnaL), H.Holds → ∀ (n qH qM : Nat) (A : Env → Adv2),
    (∀ E, Prog.Budget Q2.isHash (A E) qH) → (∀ E, Prog.Budget Q2.isMsg (A E) qM) →
    H.δs n qH qM ≤ envLaw.E (fun E => succF2 E n (A E)) →
    (envLaw.E (fun E => succF2 E n (A E)) - H.δs n qH qM) ^ (H.b + 1) ≤ H.C n * succKL (ko H n A) ^ H.b
def KoAsks (ko : KoMap) : Prop := ∀ (H : AnaL) (n : Nat) (A : Env → Adv2) (a b : Nat),
  (∀ E, Prog.Budget Q2.isHash (A E) a) → (∀ E, Prog.Budget Q2.isMsg (A E) b) →
    ∀ sb M, Prog.Budget isH (ko H n A sb M) (a + 1026 * b + 2)
/-- The terms of late coins, challenges and encrypted shares of the response for one key, for qH calls of H and qM other commands of the game. -/
def seedLoss (cap : Caps) (qH qM : Nat) : Rat := δ2 cap.blk (qH + 384 * qM + 3) (8 * qM)

end E2E
