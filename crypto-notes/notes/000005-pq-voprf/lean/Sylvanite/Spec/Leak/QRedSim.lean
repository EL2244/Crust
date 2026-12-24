import Sylvanite.Spec.Final.QClaimsRedPrf
import Sylvanite.Spec.Leak.QRed
/-! The simulator on strings, and the distinguisher and password guesser after their keys, when honest calls leak. -/
namespace Sylvanite.Final.QPrfL
open Model Quantum Bridge Leak QPrf Scheme
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (L : N.Shows) (T : Setting C N)
  {M : Reg Bytes}

/-- As `Setting.thinOuter`; `retell` completes the leakage that `X₀` gives for a key. -/
noncomputable def thinOuterL {Q' : Type} {R' : Q' → Type} (u : ℕ) (X₀ : QSim (TR C N) R' (regS C N M) ℕ) :
    QSim (RB Bytes Block) R' M Shown :=
  ((T.SL L).extend (T.LL L) (T.XL L) (T.EL L) u ((retell T.W).sim X₀)).onStr

/-- `Thin.simulator` with the leakage of KeyGen. -/
noncomputable def simulatorT (U : Thin C N) (π : (C.suite N).pk.Proof) (hT : TS.Tags T)
    (p : ∀ u, Nizk.Pick (Suite.QPrf.Tri (C.suite N) u)) {K : Type} [LinearOrder K]
    (κ : ∀ u, (M.on (TS.inD T (u + 1) U.E M)).D ↪ K) (u V : ℕ) :
    QSim (RB Bytes Block) (RB Bytes Block) M Shown :=
  thinOuterL L T (u + 1) (TS.thinSimOf T U.E U.read (Suite.QPrf.points _ _ (p _).pick (p _).mem fun s _ h =>
    Set.eq_empty_of_forall_notMem fun x hx => (p _).some s x hx h) hT (standIn π) (κ u) (6 * V + 1)
    (mkK L T))

/-- The distinguisher after its keys. -/
noncomputable def prfOn (A : (Qrom M).Adv Srv (Srv.Ans Shown) Bool) : RestS T M Bool :=
  restSL L T (upA T.β.lower askStr A)

/-- The same for a guess of the password. -/
noncomputable def guessOn (g : ℕ) (A : (Qrom M).Adv Pw (Pw.Ans Shown) Bytes) : RestS T M Bool :=
  restSL L T (pwPlain (T.XL L) g (upA T.β.lower askStr A))

end Sylvanite.Final.QPrfL
