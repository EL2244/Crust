import Sylvanite.Spec.Final.QClaimsRed
import Sylvanite.Spec.QuantumLeak
import Sylvanite.Spec.Math.Leak.QPrfTell
import Sylvanite.Spec.Math.Leak.Laws
/-! The adversaries that the reductions on lists run when honest calls leak. -/
namespace Sylvanite.Final.QPrfL
open Model Scheme Quantum QPrf Leak
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (L : N.Shows) (T : Setting C N)
  {M : Reg Bytes} {α : Type}

/-- The slim form of `D` after its keys; the leakage is computed from that of KeyGen. -/
noncomputable abbrev restSL (D : (T.qmodel M).Adv Srv (Srv.Ans Shown) α) : RestS T M α :=
  (retell T.W).after ((T.SL L).slimRest (T.LL L) (T.XL L) (T.EL L) D)

/-- The forger against key number `i` of `u + 1`; it corrupts the others. -/
noncomputable def omuOn (u i : ℕ) (A : (Qrom M).Adv Srv (Srv.Ans Shown) Forgery) : RestS T M Bool :=
  restSL L T ((T.SL L).omu (focusS (u + 1) i (upA T.β.lower askStr A)))

/-- The same for a password. -/
noncomputable def pwOn (g u i : ℕ) (A : (Qrom M).Adv Pw (Pw.Ans Shown) Bytes) : RestS T M Bool :=
  restSL L T (pwPlain (T.XL L) g (focus (u + 1) i (upA T.β.lower askStr A)))

variable (kept : Kept C N)

/-- KeyGen with its leakage; that of the given key comes from attempts of one's own and `kept`. -/
noncomputable def makerL : Maker C N := ⟨mkK L T, ownK L kept⟩

variable (U : Thin C N) (π : (C.suite N).pk.Proof)

/-- `Thin.seekOmu` for the parties with leakage. -/
noncomputable def seekOmuT (u : ℕ) (A : (Qrom M).Adv Srv (Srv.Ans Shown) Forgery) : U.Body M :=
  seekG T (standIn π) U.E U.read (makerL L T kept) (fun i : Fin (u + 1) => omuOn L T u i A) (· = true)

/-- `Thin.seekPw` for them. -/
noncomputable def seekPwT (g u : ℕ) (A : (Qrom M).Adv Pw (Pw.Ans Shown) Bytes) : U.Body M :=
  seekG T (standIn π) U.E U.read (makerL L T kept) (fun i : Fin (u + 1) => pwOn L T g u i A) (· = true)

end Sylvanite.Final.QPrfL
