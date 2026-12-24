import Sylvanite.Spec.Passwords.Claims
import Sylvanite.Spec.Uc.Data
import Sylvanite.Spec.Math.Passwords.InstBase
/-! The OPRF's terms in the classical claims: the bounds of Spec/Uc/Claims.lean for the reduction that runs the game
and its adversary as an environment (`envOf`, Spec/Math/Passwords/BridgeDefs.lean). -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Nizk

section
variable {Leak Leak' G α : Type} {RG : G → Type} {M : Model Bytes H} {fr : Bytes → Prop}
/-- The environment as the simulation theorems see it. -/
def seen (f : Leak → Leak') (h : ∀ b, free b → fr b) (Z : Env M free Leak' α) : Env M fr Leak α :=
  widen h (seeing (Call.relabel f) Z)

variable (hard : Stretch → Bytes → Bytes → Bytes)
/-- The game and its adversary as an environment, without the coins of probability zero. -/
noncomputable abbrev env (g : Game G RG α) (A : Adv M Leak G RG α) := (envOf hard g A).prune

/-- A bound on environments as the OPRF's term in a claim. -/
noncomputable def oprfOf (fits : Count → ℕ × ℕ → ℕ → Prop)
    (ε : Count → ℕ × ℕ → ℕ → Env M free Leak Bool → ℝ≥0∞) : Oprf M Leak :=
  ⟨fits, fun g A n k T => ε n k T (env hard g A)⟩

end

variable {Leak : Type} {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)]

section
variable (B : (C.suite (proofs C.hashes c k)).Setup)
  (red : (lim : ℕ∞) → (u qH m : ℕ) → Env Rom free Leak Bool → (C.suite (proofs C.hashes c k)).OmuAdv) (κ : Numbers)
  (hard : Stretch → Bytes → Bytes → Bytes)
/-- The OPRF's term without verifiability (`Simulates`); every response may have been altered. -/
noncomputable def plainOprf : Oprf Rom Leak := oprfOf hard (fun n g t => ucWork n g.1 n.finish ≤ t) fun n g t Z =>
  bound B κ (red ⊤ n.key (n.hash + g.1) n.finish Z) n t
/-- The term with verifiability (`SimulatesVerifiable`); every response may be a try. -/
noncomputable def verOprf : Oprf Rom Leak := oprfOf hard (fun n g t => ucWork n g.1 0 + n.finish ≤ t) fun n g t Z =>
  bound B κ (red n.finish n.key (n.hash + g.1) 0 Z) n t + n.finish / 2 ^ κ.e

end

section
variable {M : Model Bytes H} (f : ℕ → Leak) (hard : Stretch → Bytes → Bytes → Bytes) (D : Data C (proofs C.hashes c k))
/-- The games on the specification of the suite. -/
noncomputable abbrev _root_.Sylvanite.Final.Data.played : Played M Leak := fun g => g.play (D.spec.mapLeak f) hard
noncomputable abbrev _root_.Sylvanite.Final.Data.plainOprf (κ : Numbers) : Oprf Rom Leak :=
  Pw.plainOprf (D.setup fun _ _ => pure (Data.emptyTag, [])) (D.ucRed f) κ hard
noncomputable abbrev _root_.Sylvanite.Final.Data.verOprf (κ : Numbers) : Oprf Rom Leak :=
  Pw.verOprf (D.setup fun _ _ => pure (Data.emptyTag, [])) (D.ucRed f) κ hard
end

end Sylvanite.Pw
