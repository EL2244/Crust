import Sylvanite.Proof.Math.Leak.Clients
import Sylvanite.Proof.Math.Leak.ClientQSuites
import Sylvanite.Proof.Math.Leak.ClientTight
import Sylvanite.Proof.Math.Quantum.QTight
/-! The client claims of Spec/Final/QClaims.lean for the parties with the leakage of the code. -/
open ENNReal
namespace Sylvanite.Final
open Bridge Scheme Model Suites Quantum
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {M : Reg Bytes}

theorem qsimFit_anti {b b'} (h : b ≤ b') (qH qS U) : qsimFit b' qH qS U ≤ qsimFit b qH qS U := by
  unfold qsimFit; gcongr; norm_num

/-- The quantum cores of a suite, with `b` bits per session. -/
structure Setting.QLeakCores (T : Setting C N) (L : N.Shows) (b : ℕ) : Prop where
  ok : L.Ok
  tries : 0 < P.blindTries
  lens : T.Lens
  costs : ∃ cF ≤ 32, (T.SL L).Costs (T.XL L) (2 ^ 41) (2 ^ 9) (2 ^ 38) (2 ^ 9) cF 4
  main : 0 < P.nMain ∧ P.nMain ≤ 31
  cv : T.cvk ≤ 500
  sim : Leak.QSim T L b
  tight : ∀ M, (T.SL L).SimCore (T.XL L) (T.qmodel M) (qsimTight b)
  fit : ∀ M, (T.SL L).FitCore (T.XL L) (T.qmodel M) (badKey T.W T.Good)
    fun qH qL qS qF => qsimFit b qH qS (qsimU qH qL qS qF)
  bind : ∀ M, (T.SL L).KeyCore (T.qmodel M) (fun _ _ => pure true) Claim.bindBound
  key : ∀ M, (T.SL L).KeyCore (T.qmodel M) (goodKey T.W T.Good) (Claim.keyBound T.cvk)
  keyAll : ∀ {cF}, (T.SL L).ClientCosts 512 (2 ^ 38) cF → ∀ {M} {A : Env (T.qmodel M) Leak.Shown Unit}
    {qH qL qS qF h U}, EnvBound A qH qL qS qF → qH + 2 ^ 10 * qL + 2 ^ 9 ≤ h →
    h + 2 ^ 38 * qS + cF * qF ≤ U →
    (T.SL L).keyAdv (goodKey T.W T.Good) A ≤ 34 * h ^ 2 / 2 ^ num(level) + U ^ 3 / 2 ^ num(digestBits - 14)

def Setting.QDevBitsL (T : Setting C N) (L : N.Shows) (e : ℕ) : Prop :=
  ∀ M, (T.SL L).DevCore (T.XL L) (qrom (TR C N) M)
    fun lim qH _ _ qF => 513 / 512 * lim * (2 ^ e)⁻¹ + (qH + qF : ℕ) ^ 3 / 2 ^ num(digestBits - 14)

namespace Setting.QLeakCores
variable {T : Setting C N} {k : Numbers} {L : N.Shows} (h : T.QLeakCores L k.b)
include h

theorem bundle (M) :
    QBundle T.β.lower (T.SL L) (T.XL L) (goodKey T.W T.Good) M k.b 11 := by
  obtain ⟨cF, hF, hC⟩ := h.costs
  have m := h.main.2
  have n : cF ≤ 32 ∧ 4 ≤ 4 ∧ 0 < (T.SL L).nOut ∧ (T.SL L).nOut ≤ 31 := ⟨hF, le_rfl, h.main⟩
  have a := fun H (o : T.Ok H) => keyLaws_leak h.ok o
  have y := fun H (_ : T.Ok H) => honestLaws_leak (H := H) h.ok h.tries h.lens
  have z := fun H (_ : T.Ok H) => width_leak (T := T) (H := H) h.ok h.tries
  refine T.qbundle a y z (T.few_leak L) (fun _ => derives _) hC n
    (fun O => ⟨scheme_consistent O (T.plain_leak h.ok) h.lens,
      Verifies.lower (T.eval_subst_lower O) verifies_leak, (names_leak h.ok).lower (T.eval_subst_lower O),
      (namesShort_leak h.ok (T.ok_ext O)).lower (T.eval_subst_lower O)⟩) (h.tight M)
    (fun qH qL qS qF g U c => ?_) (fun _ => generated_fit (T.plain_leak h.ok) h.lens) (h.fit M)
    (h.bind M) fun A qH qL qS qF g U e c => ?_
  · have := c.light
    have := c.all
    exact tight_le (by unfold qsimH; omega) (by omega) (by unfold qsimU; omega)
      (by unfold qsimH; omega)
  · have : (cF + P.nMain * 4) * qF ≤ 2 ^ 8 * qF := by gcongr; omega
    have l := c.light
    have u := c.all
    refine (h.keyAll hC.client e le_rfl (U := U)
      (show _ + _ + (cF + P.nMain * 4) * qF ≤ U by omega)).trans ?_
    have : qH + 2 ^ 10 * qL + 2 ^ 9 ≤ g := by omega
    rw [qrest]
    exact add_le_add (le_add_right (by gcongr; norm_num)) le_rfl

theorem qprivate : QPrivate (((T.SL L).lower T.β.lower).play
    (fun pk r => (goodKey T.W T.Good pk r).subst T.β.lower) (Qrom M))
    ((T.SL L).lower T.β.lower) ((T.XL L).lower T.β.lower) k 12 :=
  (h.bundle M).qprivate (w := 10) (by norm_num)

theorem verifiable (good) (d : T.QDevBitsL L k.e) :
    QVerifiable (((T.SL L).lower T.β.lower).play good (Qrom M))
      ((T.SL L).lower T.β.lower) ((T.XL L).lower T.β.lower) k 12 :=
  (h.bundle M).qverifiable (w := 10) (Leak.devCore_apart L T.W T.Good T.β (d _)) good

end Setting.QLeakCores
end Sylvanite.Final
