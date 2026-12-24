import Graupel.Proof.Top.LivePlan
import Graupel.Witness.Resharing.Alg
/-! # Graupel: the centres of the signers' summed shares

The dealer's shares of the opening key lie on a polynomial of degree below T, so the signers' Lagrange sums give the key,
and their shares of each phase add up to the phase. On a passing block of an evaluator that is right for the key, the
phases of the nonce hold the scaled nonce up to a small error, so the centres of the rounded shares add up to the scaled
nonce, a multiple of q and that error. -/
noncomputable section
namespace Graupel.Luck.Close
open Classical Finset Function Common Graupel.Live
open Graupel.Proof.Up (aims_val)
variable {E : Evaluator} (F : Primitives E) {T N : ℕ}

/-- The dealer's shares of the opening key open it on any T signers. -/
theorem shares_open (κ : Keys) (co : Fin (T - 1) → RQ) {S : Finset Party} (pos : 0 < T) (room : T ≤ #S) :
    ∑ j ∈ S, lagrange S j • (dealt F T N κ co 0 j).share = ringElement κ.ok := by
  have := Reshare.low_dealt pos (ringElement κ.ok) co S room 0
  have e (j : Party) : lagrange S j • (dealt F T N κ co 0 j).share =
      Reshare.basis Reshare.point S 0 j • (ringElement κ.ok + ∑ k, Reshare.point j ^ (k.val + 1) • co k) := rfl
  rw [sum_congr rfl fun j _ => e j, this]
  show ringElement κ.ok + ∑ k, (0 : ZQ) ^ (k.val + 1) • co k = ringElement κ.ok
  rw [sum_eq_zero fun k _ => by rw [zero_pow (Nat.succ_ne_zero _)]; exact zero_smul ZQ (co k), add_zero]
/-- The signers' shares of a phase add up to the phase. -/
theorem phaseShare_sum (κ : Keys) (co : Fin (T - 1) → RQ) {S : Finset Party} (pos : 0 < T) (room : T ≤ #S)
    (ct : Ciphertext) : ∑ j ∈ S, phaseShare (dealt F T N κ co 0 j) S ct = phase κ.ok ct := by
  have hS : S.Nonempty := card_pos.1 (by omega)
  have least : ∑ j ∈ S, (if IsLeast (S : Set Party) (dealt F T N κ co 0 j).id then ct.1 else 0) = ct.1 := by
    rw [sum_congr rfl fun j hj => if_congr (show IsLeast (S : Set Party) (dealt F T N κ co 0 j).id ↔ j = S.min' hS from
      ⟨fun h => h.unique (S.isLeast_min' hS), fun e => e ▸ S.isLeast_min' hS⟩) rfl rfl]
    exact sum_ite_eq' S (S.min' hS) (fun _ => ct.1) ▸ if_pos (S.min'_mem hS)
  unfold phaseShare phase
  rw [sum_add_distrib, least, ← mul_sum]
  rw [show ∑ j ∈ S, lagrange S (dealt F T N κ co 0 j).id • (dealt F T N κ co 0 j).share = ringElement κ.ok from
    shares_open F κ co pos room]
  ring
theorem centres (κ : Keys) (co : Fin (T - 1) → RQ) {S : Finset Party} (α : Streams) (k : Fin 7)
    (pos : 0 < T) (room : T ≤ #S) (right : E.Right κ) (passes : E.passes (E.eval κ.table α)) :
    let x (j : Party) := readNonce k fun g => phaseShare (dealt F T N κ co 0 j) S (E.ctNonce (E.eval κ.table α) g)
    let r := scaledNonce (nonce (generate (seedOf κ.sk) α) k)
    ∃ e : Fin (5 * 256 + 6 * 256) → ℝ, ∑ i, e i ^ 2 ≤ (2 ^ (-121.5 : ℝ)) ^ 2 ∧ ∀ (b : ℕ) (i : Fin (5 * 256 + 6 * 256)),
      ∃ (c : Party → ℝ) (M : ℤ), (∀ j, |(E.scaled b q (x j i) : ℝ) - 2 ^ b * c j| ≤ 2) ∧
        ∑ j ∈ S, c j = Fin.append r.1 r.2 i + M * q + q * e i := by
  intro x r
  obtain ⟨e, he, aim⟩ := right.nonce α k passes
  refine ⟨e, he, fun b i => ?_⟩
  have whole : ∑ j ∈ S, x j = readNonce k (fun g => phase κ.ok (E.ctNonce (E.eval κ.table α) g)) := by
    simp only [x]
    rw [← map_sum]
    refine congrArg _ (funext fun g => ?_)
    rw [Finset.sum_apply, phaseShare_sum F κ co pos room]
  have sum : ∑ j ∈ S, x j i = readNonce k (fun g => phase κ.ok (E.ctNonce (E.eval κ.table α) g)) i := by
    rw [← whole, Finset.sum_apply]
  have a1 : EqModOne (∑ j ∈ S, x j i) (Fin.append r.1 r.2 i / q + e i) := sum ▸ aim i
  have a2 : EqModOne (∑ j ∈ S, x j i) (∑ j ∈ S, (x j i).val / realQ) := EqModOne.sum S fun j _ => aims_val _
  obtain ⟨z, hz⟩ := a2.differ a1
  choose m hm using fun j => E.scaled_near b q (x j i)
  refine ⟨fun j => (q : ℝ) * ((x j i).val / (Q : ℕ) + m j), z + ∑ j ∈ S, m j, fun j => hm j, ?_⟩
  have qpos : (0 : ℝ) < q := by norm_num [q]
  rw [← q6] at hz
  rw [← mul_sum, sum_add_distrib, hz]
  push_cast
  field_simp
  ring
end Graupel.Luck.Close
