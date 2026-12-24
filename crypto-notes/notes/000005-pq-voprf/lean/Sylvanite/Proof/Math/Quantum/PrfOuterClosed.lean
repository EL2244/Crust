import Sylvanite.Proof.Math.Quantum.PrfOuter
import Sylvanite.Proof.Math.Quantum.QClients
import Sylvanite.Proof.Math.Quantum.ClaimSuites
/-!
What the outer steps of POPRF in the QROM need of a suite, `Setting.Outer`, with bounds on the calls of the slim
adversary and of adversaries lifted to the QROM.
-/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Bridge Suites
open Quantum hiding hon
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {M : Reg Bytes} {α : Type}

/-- What the outer steps need of a suite. -/
structure Setting.Outer (T : Setting C N) (b : ℕ) : Prop where
  cores : T.QClientCores b
  last : T.sch.LastCosts T.lst T.sim (echo T.W T.Good) 0 (2 ^ 10) 3
  kdf : ∀ M, T.sch.KdfCore (T.qmodel M) fun T u => (8 * u * (T + u) : ℕ) / 2 ^ num(digestBits / 2)
  p : 2 ^ num(fpBits) ≤ P.p

/-- Bounds on a slim adversary after its keys. -/
structure SlimBound {Q R} {M : Model Q R} {α} (A : M.Adv Srv (Srv.Ans ℕ) α) (qH qU qE qF : ℕ) :
    Prop where
  slim : Calls A Srv.wFat 0
  hash : Model.Hashes A qH
  upkeep : Calls A Srv.wUpkeep qU
  eval : Calls A Srv.wEval qE
  value : Calls A Srv.wValue qF

theorem AtServers.qbound {A : (Qrom M).Adv Srv (Srv.Ans ℕ) α} {n} (h : AtServers A n) (ι) :
    SrvBound (upA ι askStr A : ((Qrom M).via ι).Adv Srv (Srv.Ans ℕ) α) (Q := TQ C N) (R := TR C N)
      n.hash n.key n.upkeep n.eval n.value n.check n.session n.close :=
  ⟨h.hash.upA askStr_qbound, .upA (h.key.mono_weight (by simp)), .upA (h.upkeep.mono_weight (by simp)),
    .upA (h.eval.mono_weight (by simp)), .upA (h.value.mono_weight (by simp)),
    .upA (h.check.mono_weight (by simp)), .upA (h.session.mono_weight (by simp)),
    .upA (h.close.mono_weight (by simp))⟩

namespace Setting.Outer
variable {T : Setting C N} {k : Numbers} (h : T.Outer k.b) {qH u qU qE qF qV qS qN U : ℕ}
  {B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α}
include h

theorem slimBound (b : SrvBound B qH u qU qE qF qV qS qN) (made) :
    SlimBound (T.sch.slimRest T.lst T.sim (echo T.W T.Good) (T.hat B) made)
      (qH + 2 ^ 10 * qE + 3 * qV + (2 ^ 38 + 2 ^ 12) * qS + 2 ^ 5 * qN) qU qE
      (qF + qV + P.nMain * qS) := by
  obtain ⟨cF, hF, hC⟩ := h.cores.costs
  have c : ∀ {w n}, Calls B w n → Calls (T.hat B) w n := fun h => viaAdv_calls _ _ h
  have n3 := Nat.mul_le_mul_right qS hF
  have n4 := Nat.mul_le_mul_right qN hF
  exact ⟨slimRest_slim .., Comp.Cost.mono (slimRest_hashes hC ⟨h.last.reply, h.last.again, h.last.verdict⟩
      ⟨viaAdv_hashes _ _ b.hash, c b.key, c b.upkeep, c b.eval, c b.value, c b.check, c b.session,
        c b.finish⟩ made) (by nlinarith), slimRest_upkeep (c b.upkeep) _, slimRest_eval (c b.eval) _,
    slimRest_value' start_cap (c b.value) (c b.check) (c b.session) _⟩

variable {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]
  {X₀ : QSim (TR C N) R' (T.regI M) ℕ} (hX : X₀.Steady) {d ε : ℝ≥0∞} {n : Count}
include hX

omit h hX in
theorem pwBound {A : (Qrom M).Adv Pw (Pw.Ans ℕ) Bytes} (a : Within A Pw.srvCalls Pw.cliCalls n) :
    PwBound (M := T.qmodel M) (upA T.β.lower askStr A) n.hash n.key n.upkeep n.eval n.value n.check
      n.session n.close n.load n.start n.finish := by
  refine ⟨a.hash.upA askStr_qbound, .upA (a.key.mono_weight ?_), .upA (a.upkeep.mono_weight ?_),
    .upA (a.eval.mono_weight ?_), .upA (a.value.mono_weight ?_), .upA (a.check.mono_weight ?_),
    .upA (a.session.mono_weight ?_), .upA (a.close.mono_weight ?_), .upA (a.load.mono_weight ?_),
    .upA (a.start.mono_weight ?_), .upA (a.finish.mono_weight ?_)⟩ <;>
  intro q <;> cases q <;> exact le_rfl

end Setting.Outer
end Sylvanite.Final
