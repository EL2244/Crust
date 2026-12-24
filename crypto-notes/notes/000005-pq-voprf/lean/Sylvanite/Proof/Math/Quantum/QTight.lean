import Sylvanite.Proof.Math.Quantum.QBundle
import Sylvanite.Proof.Math.Quantum.ClientSuites
import Sylvanite.Proof.Math.Quantum.KeyTight
/-! The bundle of cores in which sessions do not count against the key proof. -/
open ENNReal
namespace Sylvanite.Final
open Bridge Scheme Model Suites Quantum Setting
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

theorem Loads.mono {W : (C.suite N).Codec} {Leak} {Y : Parties C N Leak} {n m} (h : Loads W Y n)
    (e : n ≤ m) : Loads W Y m :=
  ⟨h.validate, h.load, fun b => (h.qv b).mono e, fun b => (h.ql b).mono e⟩

structure Setting.QTightCores (T : Setting C N) (b : ℕ) : Prop extends T.QClientCores b where
  tight : ∀ M, T.sch.SimCore T.sim (T.qmodel M) (qsimTight b)
  fit : ∀ M, T.sch.FitCore T.sim (T.qmodel M) (badKey T.W T.Good)
    fun qH qL qS qF => qsimFit b qH qS (qsimU qH qL qS qF)
  keyAll : ∀ {cF}, T.sch.ClientCosts 512 (2 ^ 38) cF → ∀ {M} {A : Env (T.qmodel M) ℕ Unit}
    {qH qL qS qF h U}, EnvBound A qH qL qS qF → qH + 2 ^ 10 * qL + 2 ^ 9 ≤ h →
    h + 2 ^ 38 * qS + cF * qF ≤ U →
    T.sch.keyAdv (goodKey T.W T.Good) A ≤ 34 * h ^ 2 / 2 ^ num(level) + U ^ 3 / 2 ^ num(digestBits - 14)

theorem Setting.QTightCores.bundle {T : Setting C N} {b} (h : T.QTightCores b) (M) :
    QBundle T.β.lower T.sch T.sim (goodKey T.W T.Good) M b 11 := by
  obtain ⟨cF, hF, hC⟩ := h.costs
  have m := h.main.2
  refine T.qbundle (fun H o => keyLaws T.plain_attempts o) (fun _ _ => honestLaws h.lens)
    (fun H _ => clientSim_width _ _ H) (clientSim_few _ _) (fun _ => derives _) hC
    ⟨hF, by norm_num, h.main⟩ (fun O => ⟨scheme_consistent O T.plain_attempts h.lens,
      scheme_verifies O, scheme_names O, scheme_namesShort O⟩) (h.tight M)
    (fun qH qL qS qF g U c => ?_) (fun _ => generated_fit T.plain_attempts h.lens) (h.fit M)
    (h.bind M) fun A qH qL qS qF g U a c => ?_
  · have := c.light
    have := c.all
    exact tight_le (by unfold qsimH; omega) (by omega) (by unfold qsimU; omega)
      (by unfold qsimH; omega)
  · have : (cF + P.nMain * 3) * qF ≤ 2 ^ 8 * qF := by gcongr; omega
    have l := c.light
    have u := c.all
    refine (h.keyAll hC.client a le_rfl (U := U) (show _ + _ + (cF + P.nMain * 3) * qF ≤ U by omega)).trans ?_
    have : qH + 2 ^ 10 * qL + 2 ^ 9 ≤ g := by omega
    rw [qrest]
    exact add_le_add (le_add_right (by gcongr; norm_num)) le_rfl

end Sylvanite.Final
