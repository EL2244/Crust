-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.Less`.
import MoulinMajority.Adaptive.Static.Proof.Programs.MakeNum
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof

def Num.ofNat (g n : ℕ) : Num Fp :=
  ⟨g, fun j => ((n.testBit j).toNat : Fp), fun i => ((n.testBit (2 * i + 1)).toNat : Fp) * ((n.testBit (2 * i)).toNat : Fp)⟩
theorem segments_eval (v : Dealt) (x : Num Affine) (k : ℕ) :
    (x.segments k).map (progEvalPair v) = (Num.mk x.g (fun j => read v (x.bits j)) fun i => read v (x.pairs i)).segments k := by
  have hone : (1 : Affine) v = 1 := rfl
  simp only [Num.segments, List.map_map, Function.comp_def, progEvalPair, read, onDigit, AffineMap.coe_add, AffineMap.coe_smul,
    Pi.add_apply, Pi.smul_apply, hone, smul_eq_mul]

def lexLt : List (Fp × Fp) → Fp
  | [] => 0
  | p :: l => p.1 + p.2 * lexLt l
theorem lexLt_roundV : ∀ l : List (Fp × Fp), lexLt (roundV l) = lexLt l
  | [] => rfl
  | [_] => rfl
  | x :: y :: l => by
    simp only [roundV, lexLt]
    by_cases h : l = []
    · subst h; simp [roundV, lexLt]
    · rw [if_neg h, lexLt_roundV l]; ring
theorem lexLt_iterate (r : ℕ) (l : List (Fp × Fp)) : lexLt (roundV^[r] l) = lexLt l := by
  induction r generalizing l with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, ih, lexLt_roundV]
theorem iterate_length : ∀ (r : ℕ) (l : List (Fp × Fp)), l.length ≤ 2 ^ r → (roundV^[r] l).length ≤ 1
  | 0, _, h => by simpa using h
  | r + 1, l, h => by
    rw [Function.iterate_succ_apply]
    refine iterate_length r _ ?_
    rw [roundV_length, pow_succ] at *; omega
theorem headD_lexLt : ∀ l : List (Fp × Fp), l.length ≤ 1 → (l.headD 0).1 = lexLt l
  | [], _ => rfl
  | [p], _ => by simp [lexLt]
  | _ :: _ :: _, h => by simp at h

private theorem digit_eq' (n i : ℕ) : n / 4 ^ i % 4 = 2 * (n.testBit (2 * i + 1)).toNat + (n.testBit (2 * i)).toNat := by
  rw [Nat.toNat_testBit, Nat.toNat_testBit, pow_succ, show 4 ^ i = 2 ^ (2 * i) from (pow_mul 2 2 i).symm,
    ← Nat.div_div_eq_div_mul]
  omega
theorem onDigit_bits (f : ℕ → Fp) (n i : ℕ) :
    onDigit f ((n.testBit (2 * i)).toNat : Fp) ((n.testBit (2 * i + 1)).toNat : Fp)
      (((n.testBit (2 * i + 1)).toNat : Fp) * ((n.testBit (2 * i)).toNat : Fp)) = f (n / 4 ^ i % 4) := by
  rw [digit_eq']
  cases n.testBit (2 * i) <;> cases n.testBit (2 * i + 1) <;> simp [onDigit] <;> ring
theorem lexLt_digits : ∀ (g n k : ℕ), n < 4 ^ g → k < 4 ^ g →
    lexLt ((List.range g).reverse.map fun i => ((if n / 4 ^ i % 4 < k / 4 ^ i % 4 then 1 else 0 : Fp),
      (if n / 4 ^ i % 4 = k / 4 ^ i % 4 then 1 else 0 : Fp))) = if n < k then 1 else 0
  | 0, n, k, hn, hk => by simp at hn hk; subst hn; subst hk; simp [lexLt]
  | g + 1, n, k, hn, hk => by
    have hP : 0 < 4 ^ g := by positivity
    have hlow : ∀ m i, i < g → m / 4 ^ i % 4 = m % 4 ^ g / 4 ^ i % 4 := fun m i hi => by
      have e : 4 ^ g = 4 ^ i * 4 ^ (g - i) := by rw [← pow_add]; congr 1; omega
      rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 4 (by omega : g - i ≠ 0))]
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, lexLt]
    rw [List.map_congr_left (fun i hi => by
      rw [hlow n i (by simpa using List.mem_reverse.1 hi), hlow k i (by simpa using List.mem_reverse.1 hi)])]
    rw [lexLt_digits g (n % 4 ^ g) (k % 4 ^ g) (Nat.mod_lt _ hP) (Nat.mod_lt _ hP)]
    have hn' : n / 4 ^ g < 4 := by rw [Nat.div_lt_iff_lt_mul hP]; rw [pow_succ] at hn; omega
    have hk' : k / 4 ^ g < 4 := by rw [Nat.div_lt_iff_lt_mul hP]; rw [pow_succ] at hk; omega
    rw [Nat.mod_eq_of_lt hn', Nat.mod_eq_of_lt hk']
    have en := Nat.div_add_mod n (4 ^ g)
    have ek := Nat.div_add_mod k (4 ^ g)
    have rn := Nat.mod_lt n hP
    have rk := Nat.mod_lt k hP
    rcases lt_trichotomy (n / 4 ^ g) (k / 4 ^ g) with h | h | h
    · have : n < k := lt_of_lt_of_le (Nat.lt_mul_div_succ n hP)
        ((Nat.mul_le_mul_left _ (by omega : n / 4 ^ g + 1 ≤ k / 4 ^ g)).trans (Nat.mul_div_le k (4 ^ g)))
      simp [h, h.ne, this]
    · have : n < k ↔ n % 4 ^ g < k % 4 ^ g := by
        rw [h] at en; generalize 4 ^ g * (k / 4 ^ g) = A at en ek; omega
      simp [h, this]
    · have : k < n := lt_of_lt_of_le (Nat.lt_mul_div_succ k hP)
        ((Nat.mul_le_mul_left _ (by omega : k / 4 ^ g + 1 ≤ n / 4 ^ g)).trans (Nat.mul_div_le n (4 ^ g)))
      simp [not_lt.2 h.le, h.ne', not_lt.2 this.le]
theorem less_value {g r n k : ℕ} (hg : g ≤ 2 ^ r) (hn : n < 4 ^ g) (hk : k < 4 ^ g) :
    ((roundV^[r] ((Num.ofNat g n).segments k)).headD 0).1 = if n < k then 1 else 0 := by
  rw [headD_lexLt _ (iterate_length r _ (by simpa [Num.segments, Num.ofNat] using hg)), lexLt_iterate]
  rw [← lexLt_digits g n k hn hk]
  congr 1
  simp only [Num.segments, Num.ofNat]
  refine List.map_congr_left fun i _ => ?_
  simp only [onDigit_bits]
  congr
end MoulinMajority.Adaptive
