import Sylvanite.Proof.Math.Quantum.PrfLight
import Sylvanite.Proof.Math.Quantum.PrfPwClaims
import Sylvanite.Proof.Math.Quantum.QTight
import Sylvanite.Proof.Math.Quantum.FitSlim
import Sylvanite.Spec.Final.QClaimsSharp
/-! The common steps of the claims with separate counts. -/
open ENNReal
set_option maxRecDepth 8000
namespace Sylvanite.Final
open Quantum Suite Suite.QPrf Model Scheme Bridge Seeding Points Function
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N}

theorem cube_eq (x : ℝ≥0∞) : x ^ 3 = (x * rt x) ^ 2 := by rw [mul_pow, rt_sq]; ring

namespace QPrf
variable {u : ℕ} {d : (C.suite N).ServerKey} {M : Reg (TQ C N)} {α : Type}

open Classical in
variable (T d) in
/-- Passing to the extractor costs at most `x` in amplitude. -/
def Extracts (X : QExtractor C N u) (A : Rest M α) (x : ℝ≥0∞) : Prop := ∀ E : α → Prop,
  rt (Pr ((typ T).fresh.real (newKeys u >>= A)) E) ≤
    rt (Ex (phase T u) fun o => if Distinct u o.1 then
      Pr (realLaw (sks u d o.1) (advB T X d A o.1 (secs u o.1)) o.2) (fun r => X.ok r.2 ∧ E r.1)
      else 0) + x

/-- Half of `extracting`'s second term; the other half pays for zeros and opening. -/
noncomputable def extractingHalf (s n : ℕ) : ℝ≥0∞ := 8 * s / 2 ^ num(level / 2) + n * rt n / 2 ^ num(digestBits / 2 - 6)

end QPrf

namespace Setting
variable {k : Numbers} {M : Reg Bytes} {α : Type}

/-- The real game with `B` is close to the game of servers with fresh seeds and the slim form of `B`. -/
theorem near_fit (ho : T.Outer k.b) (ht : T.QTightCores k.b) {B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α}
    {qH u qU qE qF qV qS qN g U : ℕ} (b : SrvBound B qH u qU qE qF qV qS qN)
    (hg : qH + 2 ^ 42 * (u + qU) + 2 ^ 10 * (qE + qS) + 2 ^ 4 * (qF + qV) + 2 ^ 9 ≤ g)
    (hU : qH + 2 ^ 42 * (u + qU) + 2 ^ 10 * qE + 2 ^ 4 * (qF + qV) + (2 ^ 40 + 2 ^ 11) * qS
      + 2 ^ 8 * qN + 2 ^ 10 ≤ U) :
    Close (k.qmade qS g U + derived u U) (T.sch.real B)
      (T.sch.fresh.real (T.sch.slim T.lst T.sim (echo T.W T.Good) u B)) := by
  obtain ⟨cF, hF, hC⟩ := ho.cores.costs
  obtain ⟨ε, hs, -⟩ := ho.cores.sim
  have hn : T.sch.nOut ≤ 31 := ho.cores.main.2
  refine (real_slim_fit ⟨T.qpointwise M, slimLaws ho.cores.lens, hC, ho.kdf M, hs M,
    T.q_zeroCore M C.spread⟩ (fun _ _ => generated_fit T.plain_attempts ho.cores.lens) (ht.fit M) b).mono ?_
  have n1 := Nat.mul_le_mul_right qS hn
  have n2 := Nat.mul_le_mul_right qN hn
  have n3 := Nat.mul_le_mul_right qS hF
  have n4 := Nat.mul_le_mul_right qN hF
  have z : ∀ V, V ≤ U → Claim.badErr (Fintype.card Digest : ℝ≥0∞)⁻¹ (Consts.wideMax P)
      (64 * Consts.wideMax P) V ≤ U ^ 3 / 2 ^ num(digestBits - 13) := fun V hV => (Claim.badErr_le ho.p V).trans (by
    grw [hV, div_eq_mul_inv, div_eq_mul_inv,
      ← two_pow_inv_le (a := num(digestBits)) (b := num(digestBits - 13)) 9 13 (by norm_num) rfl]
    exact le_of_eq (by ring))
  have a : ((8 * u * (qH + u) : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits / 2) ≤ derived u U := by
    rw [derived]; gcongr
    exact_mod_cast Nat.mul_le_mul_left (8 * u) (by omega : qH + u ≤ U)
  refine (add_le_add (add_le_add a (fit_le (U := U) (g := g) (by omega)
    (by unfold qsimU; omega))) (z _ ?_)).trans ?_
  · change T.sch.nOut * qS ≤ _ at n1
    simp only [Nat.add_mul _ _ qS, Nat.add_mul _ _ qN, Nat.mul_right_comm _ 3]
    change _ + (_ + (_ + T.sch.nOut * qS * 3) + (_ + T.sch.nOut * qN * 3)) +
      6 * (_ + T.sch.nOut * qS) + 3 + 4 ≤ U
    omega
  have : (U : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits - 13) + U ^ 3 / 2 ^ num(digestBits - 13) ≤ U ^ 3 / 2 ^ num(digestBits - 16) := by
    grw [div_eq_mul_inv, div_eq_mul_inv,
      ← two_pow_inv_le (a := num(digestBits - 13)) (b := num(digestBits - 16)) 2 3 (by norm_num) rfl]
    exact le_of_eq (by ring)
  grw [Numbers.qmade, ← this, div_eq_mul_inv (qS : ℝ≥0∞) (2 ^ k.b)]
  exact le_of_eq (by ring)

/-- The light count after slimming. -/
theorem rest_lite {b} (ho : T.Outer b) {B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α}
    {qH qL u qU qE qF qV qS qN : ℕ} (hB : SrvBound B qH u qU qE qF qV qS qN) (hL : Lite wLite B qL) (m) :
    Lite wLite (rest B m) (qL + 2 ^ 10 * qE + 3 * qV + 3 * 2 ^ 10 * qS + 2 ^ 5 * qN) := by
  obtain ⟨cF, hF, hC⟩ := ho.cores.costs
  have c : ∀ {w n}, Calls B w n → Calls (T.hat B) w n := fun h => viaAdv_calls _ _ h
  have n3 := Nat.mul_le_mul_right qS hF
  have n4 := Nat.mul_le_mul_right qN hF
  refine Comp.Cost.mono (slimRest_lite wLite_le hC ⟨ho.last.reply, ho.last.again, ho.last.verdict⟩
    T.lite_start ⟨viaAdv_hashes _ _ hB.hash, c hB.key, c hB.upkeep, c hB.eval, c hB.value,
      c hB.check, c hB.session, c hB.finish⟩ (lite_hat hL) m) ?_
  simp only [add_mul]; omega

end Setting
end Sylvanite.Final
