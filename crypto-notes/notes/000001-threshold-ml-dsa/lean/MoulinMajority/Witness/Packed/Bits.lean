import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.Packed.ProgPlace
import MoulinMajority.Proof.Packed.SizeAll
import MoulinMajority.Proof.Programs.BatchSem
open Moulin
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset MoulinMajority Shared.Games Moulin.Proof MoulinMajority.Packed.Prog
variable {G : Setup}

def cbit (j : ℕ) : Bool := j < 552 && !(460 ≤ j && j < 506)
def csign (n : ℕ) : Fp := if 247808 ≤ n ∧ cbit (n - 247808) then sqrtLow 1 else -sqrtLow 1
def ccoin : Coin := (fun u => ⟨(∑ l ∈ range 46, 2 ^ l * (cbit (46 * u + l)).toNat) % 2 ^ 46, Nat.mod_lt _ (by positivity)⟩,
  fun j => cbit (552 + j))
theorem gn_ccoin : ccoin.gn = 2 ^ 41 := by decide +kernel

theorem root1_sq : sqrtLow 1 * sqrtLow 1 = 1 := by simpa using (Up.root_spec 1).2
theorem root1_ne : sqrtLow 1 ≠ 0 := fun h => by simpa [h] using root1_sq
theorem csign_sq (n : ℕ) : csign n * csign n = 1 := by
  unfold csign; split <;> simp [root1_sq]
theorem csign_ne (n : ℕ) : csign n ≠ 0 := fun h => by simpa [h] using csign_sq n

theorem bitAt_c {E : ℕ → Fp} (hE : ∀ n < 62716 * 4, E n = if 247808 ≤ n ∧ cbit (n - 247808) then 1 else -1) {j : ℕ}
    (hj : j < 764) : bitAt 4 E 0 j = cbit j := by
  unfold bitAt isOne
  rw [hE _ (by omega), show 61952 * 4 + 764 * 0 + j - 247808 = j by omega]
  by_cases h : cbit j = true
  · rw [if_pos ⟨by omega, h⟩]; simp [h]
  · rw [if_neg fun h' => h h'.2]; simp [h, Prog.neg_one_ne_one']

theorem coinOf_c {E : ℕ → Fp} (hE : ∀ n < 62716 * 4, E n = if 247808 ≤ n ∧ cbit (n - 247808) then 1 else -1) :
    MoulinMajority.coinOf 4 E 0 = ccoin ∧ gateVal 4 E 0 = 0 := by
  refine ⟨Prod.ext (funext fun u => Fin.ext ?_) (funext fun j => bitAt_c hE (by omega)), ?_⟩
  · have h : numAt 4 E 0 (46 * u) 46 = ∑ l ∈ range 46, 2 ^ l * (cbit (46 * u + l)).toNat :=
      sum_congr rfl fun l hl => by rw [bitAt_c hE (by have := mem_range.1 hl; omega)]
    exact congrArg (· % 2 ^ 46) h
  · unfold gateVal numAt
    refine sum_eq_zero fun l hl => ?_
    have := mem_range.1 hl
    rw [show 0 / 2 = 0 from rfl, bitAt_c hE (by omega)]
    simp [cbit, show ¬ (676 + l < 552) by omega]

def ctgt (t : Task G) (e s : ℕ) : Fp :=
  if h : ∃ n, n < 62716 * t.attempts ∧ aOf t n = e ∧ sOf t n = s then csign h.choose else 1
theorem ctgt_ne (t : Task G) (e s : ℕ) : ctgt t e s ≠ 0 := by
  unfold ctgt; split
  · exact csign_ne _
  · exact one_ne_zero
theorem ctgt_at {t : Task G} (ht : Ok t) {n : ℕ} (hn : n < 62716 * t.attempts) : ctgt t (aOf t n) (sOf t n) = csign n := by
  have hp := placed G t ht (sizes G t ht)
  have h : ∃ n', n' < 62716 * t.attempts ∧ aOf t n' = aOf t n ∧ sOf t n' = sOf t n := ⟨n, hn, rfl, rfl⟩
  unfold ctgt
  rw [dif_pos h]
  have := h.choose_spec
  rw [hp.2.1 _ this.1 _ hn this.2.1 this.2.2]

end MoulinMajority.Packed.Wit
