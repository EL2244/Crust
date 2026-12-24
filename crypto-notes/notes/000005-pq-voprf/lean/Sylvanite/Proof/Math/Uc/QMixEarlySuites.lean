import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Uc.QMixEarly
import Sylvanite.Proof.Math.Uc.QCores
import Sylvanite.Proof.Math.Uc.InstSuites
import Sylvanite.Proof.Math.Quantum.KdfSuites
/-! Keys first, for Sylvanite. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Quantum Model Scheme Bridge Nizk
open Sylvanite.Comp hiding pure

theorem Inside.costs_real {Q R Leak} [DecidableEq Q] {S : Scheme Q R Leak} {X cKey cLoad cBlind cEval cFin cVal}
    (h : S.Costs X cKey cLoad cBlind cEval cFin cVal) : (Inside.real S).Costs cLoad cBlind cFin :=
  ⟨h.validate, h.stored, fun _ _ _ => (h.blind ..).map _, h.finalize⟩

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {Leak : Type}

/-- Whatever reads the strings, a loaded key has the reference asked for. -/
theorem pins_lower (W) (Y : Parties C N Leak) (Good) (ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q)) (O) :
    Inside.Pins ((typed W Y Good).lower ι) O := by
  constructor <;> intro a r l ck h <;>
    simp only [May, Scheme.lower, typed, subst_map, eval_map] at h <;>
    obtain ⟨x, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h <;>
    exact (by simpa using (Option.filter_eq_some_iff.1 (Prod.mk.inj e).2).2 : r = kref C ck.kid).symm

variable {T : Final.Setting C N} {Y : Parties C N Leak} {X : (typed T.W Y T.Good).ClientSim}
  {L : (typed T.W Y T.Good).Last} {Ec : (typed T.W Y T.Good).Echo X}
  {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q)}

theorem early_laws (hY : T.Plain Y) {O} (a : Agrees L Ec ι O (T.ext O)) :
    Early.Laws ((typed T.W Y T.Good).lower ι) O := by
  have v : ∀ pk, ∃ x, ∀ r, Gives O (((typed T.W Y T.Good).lower ι).validate pk r) (expect r x) := fun pk => by
    obtain ⟨l, o, h, -⟩ := hY.validate (fun q => T.ext O (.inr q)) pk
    exact ⟨(l, o), fun r => (a.validate pk r).trans (by simp [typed, h, PMF.pure_map])⟩
  refine ⟨fun pk r => (v pk).imp' (expect r) fun _ h => h r, fun pk r l ck h => ?_⟩
  obtain ⟨⟨l', o⟩, e⟩ := v pk
  obtain ⟨rfl, e'⟩ := Prod.mk.inj (eq_of_pure ((e r).symm.trans h))
  obtain rfl := (Option.filter_eq_some_iff.1 e').1
  refine (e _).trans (congrArg _ ?_)
  simp [expect, Scheme.lower, typed]
  exact if_pos (decide_eq_true rfl)

/-- **Keys first**, with numbers. -/
theorem early_closed (hA : T.Apart) (hY : T.Plain Y) (hι : ∀ O, Agrees L Ec ι O (T.ext O)) {M : Reg Bytes}
    (hF : (typed T.W Y T.Good).FreshCore (T.qmodel M) (1 / 2 ^ num(digestBits - 23))) {cL cS cF}
    (hC : (Inside.real ((typed T.W Y T.Good).lower ι)).Costs cL cS cF) {free α lim}
    {Z : Env (qrom (RB Bytes Block) M) free Leak α} {qH u qU qE qV qL qS qF}
    (hZ : Bound Z qH u qU qE qV qL qS qF) (E : α → Prop) :
    Pr (real ((typed T.W Y T.Good).lower ι) lim Z) E ≤
      Pr (real ((typed T.W Y T.Good).lower ι) ⊤
        ((Inside.real ((typed T.W Y T.Good).lower ι)).env u lim Z)) (fun o => E o.1 ∧ o.2.early = false) +
      ((8 * u * (qH + (qL * cL + qS * cS + qF * cF) + u) : ℕ) / 2 ^ num(digestBits / 2) + (u * qL : ℕ) / 2 ^ num(digestBits / 2 - 13)) := by
  refine (Early.early_le (fun O => early_laws hY (hι O)) hC
    (Wrap.kdfCore_lower (Pointwise.qrom _ M) hι (Final.Setting.q_kdfCore_closed hA Y M))
    (Wrap.freshCore_lower (Pointwise.qrom _ M) hι hF) hZ (δ := (2 ^ num(digestBits / 2 - 12))⁻¹) (by simp) (by simp) E).trans ?_
  rw [Nat.cast_mul u qL, div_eq_mul_inv _ (2 ^ num(digestBits / 2 - 13) : ℝ≥0∞), inv_inv]
  gcongr
  have e : (2 ^ num(digestBits / 2 - 13) : ℝ≥0∞)⁻¹ = (2 ^ num(digestBits / 2 - 12))⁻¹ + (2 ^ num(digestBits / 2 - 12))⁻¹ := by
    rw [← two_mul, pow_succ' _ num(digestBits / 2 - 13), ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rw [e, one_div, show (num(digestBits - 23) : ℕ) = num(digestBits / 2 - 12) + num(digestBits / 2 - 11) from rfl, pow_add, ENNReal.mul_inv (by simp) (by simp),
    ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  gcongr <;> simp

section
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}
  (T : Final.Setting C (proofs C.hashes c k))

/-- The statement for the scheme that reads lazily. -/
def KeysFirst : Prop :=
  ∀ (M : Reg Bytes) (free : Bytes → Prop) (α : Type) (lim : ℕ∞) (Z : Env (qrom (RB Bytes Block) M) free ℕ α)
    qH u qU qE qV qL qS qF, Bound Z qH u qU qE qV qL qS qF → ∀ E : α → Prop,
    Pr (real (T.S₀.lower (lazyRead T.β)) lim Z) E ≤
      Pr (real (T.S₀.lower (lazyRead T.β)) ⊤ ((Inside.real (T.S₀.lower (lazyRead T.β))).env u lim Z))
        (fun o => E o.1 ∧ o.2.early = false) +
      ((8 * u * (qH + (qL * 2 ^ 30 + qS * 2 ^ 38 + qF * 32) + u) : ℕ) / 2 ^ num(digestBits / 2) + (u * qL : ℕ) / 2 ^ num(digestBits / 2 - 13))

variable {T} in
theorem Std.keysFirst (s : Std T) (hA : T.Apart)
    (hF : ∀ M, (typed T.W (attempts T.W) T.Good).FreshCore (T.qmodel M) (1 / 2 ^ num(digestBits - 23))) : KeysFirst T :=
  fun M _ _ _ _ _ _ _ _ _ _ _ _ hZ E =>
    early_closed hA T.plain_attempts s.agrees (hF M) (Inside.costs_real s.setting.costs) hZ E
end

end Sylvanite.Final.Uc

namespace Sylvanite.Suites
open Final Uc
protected theorem _root_.Sylvanite.SuiteId.keysFirst (s : SuiteId) (ht : s.tagged) : KeysFirst s.setting := s.std.keysFirst s.apart (s.q_freshCore ht)
end Sylvanite.Suites
