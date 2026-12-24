import Model.Stmt
import Model.LF.Layer
/-! The end of the chain for the functionality of the online phase. -/
namespace E2E
open MM Fields Classical Skel

abbrev KoMap := AnaL → Nat → (Env → AdvH) → Forger
/-- The additive terms for one key, for qH calls of H and qM other calls of the functionality. -/
def AnaL.δs (H : AnaL) (n qH qM : Nat) : Rat := H.δ n (qH + 2 * qM + 2) + δ2 n qH qM
def StmtG (ko : KoMap) : Prop :=
  ∀ (H : AnaL), H.Holds → ∀ (n qH qM : Nat) (A : Env → AdvH),
    (∀ E, Prog.Budget QH.isHash (A E) qH) → (∀ E, Prog.Budget QH.isMsg (A E) qM) →
    H.δs n qH qM ≤ envLaw.E (fun E => succFH E n (A E)) →
    (envLaw.E (fun E => succFH E n (A E)) - H.δs n qH qM) ^ (H.b + 1) ≤ H.C n * succKL (ko H n A) ^ H.b
def KoAsks (ko : KoMap) : Prop := ∀ (H : AnaL) (n : Nat) (A : Env → AdvH) (a b : Nat),
  (∀ E, Prog.Budget QH.isHash (A E) a) → (∀ E, Prog.Budget QH.isMsg (A E) b) →
    ∀ sb M, Prog.Budget isH (ko H n A sb M) (a + 1026 * b + 2)
def δ3 (n qH qM : Nat) : Rat := δ2 n qH qM + (qH + 96 * qM + 2 : Nat) / 2 ^ 437
theorem δ3_eq (x a : Rat) (n qH qM : Nat) : x + a + δ3 n qH qM = x + (a + (qH + 96 * qM + 2 : Nat) / 2 ^ 437) + δ2 n qH qM := Lighter.midH ..
theorem δ2_le (n qH qM : Nat) : δ2 n qH qM ≤ δ3 n qH qM :=
  Rat.le_trans (le_of_eq' (Rat.add_zero _).symm) (Rat.add_le_add_left.2 (div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide))))
/-- The terms of late coins, challenges and encrypted shares of the response for one key, for qH calls of H and qM other commands of the game. -/
def seedLoss (cap : Caps) (qH qM : Nat) : Rat := δ3 cap.blk (qH + 384 * qM + 3) (8 * qM)

end E2E
