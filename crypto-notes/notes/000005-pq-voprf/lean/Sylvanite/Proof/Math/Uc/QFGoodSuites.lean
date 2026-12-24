import Sylvanite.Proof.Math.Uc.QFGood
import Sylvanite.Proof.Math.Uc.QFLaws
import Sylvanite.Proof.Math.Uc.QFOnline
import Sylvanite.Proof.Math.Uc.KeyUniqueSuites
/-! Online extraction of keys for each suite. -/
open ENNReal
namespace Sylvanite.Final.Uc.QF
open Quantum Nizk
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} {QR : Type} {RR : QR → Type} [∀ q, Fintype (RR q)]
  [∀ q, Nonempty (RR q)]

/-- The calls of a load. -/
def loadCalls (k : KeyCfg P) : ℕ := 3 * (k.cv + 2) + 3

/-- The amplitude of a failed extraction, for `q` queries, `n` loads and `nO` outputs; `cmKey` is that of the
disturbance. -/
noncomputable def dlKey (cl q n nO : ℕ) : ℝ≥0∞ :=
  Foreign.calls cl 2 q n nO * rt (8 * capM (Foreign.calls cl 2 q n nO))
noncomputable def cmKey (cl q n nO : ℕ) : ℝ≥0∞ :=
  Foreign.calls cl 2 q n nO * (8 * rt (2 * n * (Fintype.card Digest : ℝ≥0∞)⁻¹)) +
    rt (8 * ((q + cl * n + (2 + 1) * nO + 1 : ℕ) : ℝ≥0∞) ^ 2 * (2 ^ 2048)⁻¹)

noncomputable def soundOf [DecidableEq (T C)] {a Good Nice ε} (W pc) (ok : k.Ok num(level) a)
    (hG : k.C.Good (P := P) = Good) (hK : (C.suite (Nz C c k)).KeyBound Good Nice ε) :
    (foreign (QR := QR) (RR := RR) W Good pc).Sound Digest Digest (links C c k QR) (loadCalls k) 2 capM
      (Fintype.card Digest : ℝ≥0∞)⁻¹ ε :=
  sound W Good pc ok hG hK (laws W Good pc (KeyCfg.sys_costs ok _)).det.1
    (qb_load W Good pc (KeyCfg.sys_costs ok _)) (fun _ _ => (qb_symbol ..).map _)
    fun kid pk π x => by
      convert insens_load pc kid pk π x using 2
      unfold extractor; congr

theorem online_keys [DecidableEq (T C)] [DecidableEq (Name C)] {a Good Nice}
    (W : (C.suite (Nz C c k)).Codec) (pc : Picks C c k) (ok : k.Ok num(level) a)
    (hG : k.C.Good (P := P) = Good) (hK : (C.suite (Nz C c k)).KeyBound Good Nice (2 ^ 2048)⁻¹) :
    (foreign (QR := QR) (RR := RR) W Good pc).Online Digest (dlKey (loadCalls k))
      (cmKey (loadCalls k)) := (soundOf W pc ok hG hK).online

end Sylvanite.Final.Uc.QF
