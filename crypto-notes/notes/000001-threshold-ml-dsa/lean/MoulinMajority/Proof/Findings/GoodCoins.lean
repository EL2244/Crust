import MoulinMajority.Proof.Findings.GoodLess
import MoulinMajority.Proof.Programs.LawBBits
import MoulinMajority.Proof.Programs.Less
open Moulin
noncomputable section
namespace MoulinMajority.Find
open Classical Finset
open Moulin (Fp)
variable {v : Dealt}

theorem bitsum_lt : ∀ (n : ℕ) (f : ℕ → Bool), ∑ l ∈ range n, 2 ^ l * (f l).toNat < 2 ^ n
  | 0, _ => by simp
  | n + 1, f => by
    rw [Finset.sum_range_succ, pow_succ]
    have := bitsum_lt n f
    have : (f n).toNat ≤ 1 := Bool.toNat_le _
    nlinarith [Nat.one_le_two_pow (n := n)]

theorem segments_congr (x y : Num Fp) (hg : x.g = y.g) (hb : ∀ j < 2 * x.g, x.bits j = y.bits j)
    (hp : ∀ i < x.g, x.pairs i = y.pairs i) (k : ℕ) : x.segments k = y.segments k := by
  unfold Num.segments
  rw [← hg]
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < x.g := by simpa using hi
  simp only [hb (2 * i) (by omega), hb (2 * i + 1) (by omega), hp i hi']

theorem gate_bit (x : Num Affine) (hg : x.g = 22) (hbits : ∀ j < 44, read v (x.bits j) = 0 ∨ read v (x.bits j) = 1)
    (hpairs : ∀ i < 22, read v (x.pairs i) = read v (x.bits (2 * i + 1)) * read v (x.bits (2 * i))) :
    SureW v (fun z => read v z = 0 ∨ read v z = 1) (x.less P) := by
  refine SureW.mono (fun z hz => ?_) (less_post x P)
  rw [hz, segments_eval]
  let f : ℕ → Bool := fun l => decide (read v (x.bits l) = 1)
  let N := ∑ l ∈ range 44, 2 ^ l * (f l).toNat
  have hf := testBit_of_bitsum 44 f N rfl
  have hbit : ∀ l < 44, read v (x.bits l) = ((N.testBit l).toNat : Fp) := fun l hl => by
    rw [← hf l hl]
    rcases hbits l hl with h | h <;> simp [f, h]
  have hseg : (Num.mk x.g (fun j => read v (x.bits j)) fun i => read v (x.pairs i)).segments P = (Num.ofNat 22 N).segments P :=
    segments_congr _ _ hg
      (fun j hj => by
        have hj' : j < 2 * x.g := hj
        rw [hg] at hj'
        show read v (x.bits j) = ((N.testBit j).toNat : Fp)
        exact hbit j (by omega))
      (fun i hi => by
        have hi' : i < x.g := hi
        rw [hg] at hi'
        show read v (x.pairs i) = ((N.testBit (2 * i + 1)).toNat : Fp) * ((N.testBit (2 * i)).toNat : Fp)
        rw [hpairs i hi', hbit _ (by omega), hbit _ (by omega)]) P
  have hN : N < 4 ^ 22 := by
    have := bitsum_lt 44 f
    calc N < 2 ^ 44 := this
      _ = 4 ^ 22 := by norm_num
  rw [hseg, less_value (r := 5) (by norm_num) hN (by norm_num)]
  split_ifs <;> simp

theorem good_sure {n : ℕ} {lt : ℕ → Affine} (h : ∀ i < n, read v (lt i) = 0 ∨ read v (lt i) = 1) :
    SureW v (fun _ => True) (revealBits n lt) := by
  unfold revealBits
  refine SureW.bind (fun y hy => ?_) sureW_tell
  have hp : ∀ i < n, y i = 0 ∨ y i = 1 := fun i hi => by
    rw [hy i hi]; simpa [claimOf, Relation.truth, onPoints] using h i hi
  unfold need
  rw [if_pos hp]
  trivial

theorem join_sure (stage : List (ℕ × ℕ)) (m : ℕ → Affine) : SureW v (fun _ => True) (monomials stage m) := by
  unfold monomials
  exact SureW.bind (fun _ _ => SureW.pure' trivial) (SureW.mono (fun _ _ => trivial) sureW_times)

theorem hot_sure (x : Num Affine) : SureW v (fun _ => True) x.oneHot := by
  unfold Num.oneHot
  exact SureW.bind (fun _ _ => SureW.pure' trivial) (SureW.bind (fun _ _ => join_sure _ _) (join_sure _ _))

theorem test_sure (x y : Num Affine) (k u : ℕ) (hgate : 13 ≤ u → SureW v (fun z => read v z = 0 ∨ read v z = 1) (y.less P)) :
    SureW v (fun z => u ≥ 13 → read v z = 0 ∨ read v z = 1) (if u < 13 then x.less k else y.less P) := by
  by_cases hu : u < 13
  · rw [if_pos hu]
    refine SureW.mono ?_ (sure_less x k)
    intro _ _ h
    omega
  · rw [if_neg hu]
    refine SureW.mono ?_ (hgate (by omega))
    intro _ h _
    exact h

theorem coins_sure {K : ℕ} {b : ℕ → ℕ → Affine} (hb : ∀ i < K, ∀ j < 764, read v (b i j) = 0 ∨ read v (b i j) = 1) :
    SureW v (fun _ => True) (noiseAndMasks K b) := by
  unfold noiseAndMasks
  refine SureW.bind (Q := fun p => ∀ i < K, ∀ j < 320, read v (p i j) =
      read v (b i (if 2 * j + 1 < 552 then 2 * j + 1 else 2 * j + 1 + 124)) * read v (b i (if 2 * j < 552 then 2 * j else 2 * j + 124)))
    (fun p hp => ?_) (SureW.all fun i _ => sureW_times)
  refine SureW.bind (Q := fun x => ∀ k < 2 * K, read v (x.1 (15 * (k / 2) + 13 + k % 2)) = 0 ∨
      read v (x.1 (15 * (k / 2) + 13 + k % 2)) = 1) (fun x hx => ?_) ?_
  · rcases x with ⟨lt, hot⟩
    exact SureW.bind (fun _ _ => SureW.pure' trivial) (SureW.par (good_sure hx) (SureW.all fun k _ => SureW.mono (fun _ _ => trivial) sureW_masked))
  · refine SureW.mono (fun x hx k hk => ?_)
      (SureW.par (SureW.all (Q := fun n z => n % 15 ≥ 13 → read v z = 0 ∨ read v z = 1) fun n hn => ?_)
        (SureW.all fun k _ => hot_sure _))
    · have h1 := hx.1 (15 * (k / 2) + 13 + k % 2) (by omega)
      exact h1 (by omega)
    refine test_sure _ _ _ (n % 15) fun hu => ?_
    have hk2 : (2 * (n / 15) + n % 15 - 13) / 2 = n / 15 := by omega
    have hkm : (2 * (n / 15) + n % 15 - 13) % 2 = n % 15 - 13 := by omega
    have hi15 : n / 15 < K := by omega
    refine gate_bit _ ?_ ?_ ?_
    · rfl
    · intro j hj
      show read v (b ((2 * (n / 15) + n % 15 - 13) / 2) (676 + 44 * ((2 * (n / 15) + n % 15 - 13) % 2) + j)) = 0 ∨
        read v (b ((2 * (n / 15) + n % 15 - 13) / 2) (676 + 44 * ((2 * (n / 15) + n % 15 - 13) % 2) + j)) = 1
      rw [hk2, hkm]
      refine hb _ hi15 _ ?_
      omega
    · intro i hi
      show read v (p ((2 * (n / 15) + n % 15 - 13) / 2) (276 + 22 * ((2 * (n / 15) + n % 15 - 13) % 2) + i)) =
        read v (b ((2 * (n / 15) + n % 15 - 13) / 2) (676 + 44 * ((2 * (n / 15) + n % 15 - 13) % 2) + (2 * i + 1))) *
          read v (b ((2 * (n / 15) + n % 15 - 13) / 2) (676 + 44 * ((2 * (n / 15) + n % 15 - 13) % 2) + 2 * i))
      rw [hk2, hkm, hp _ hi15 _ (by omega), if_neg (by omega), if_neg (by omega)]
      have e1 : 2 * (276 + 22 * (n % 15 - 13) + i) + 1 + 124 = 676 + 44 * (n % 15 - 13) + (2 * i + 1) := by omega
      have e2 : 2 * (276 + 22 * (n % 15 - 13) + i) + 124 = 676 + 44 * (n % 15 - 13) + 2 * i := by omega
      rw [e1, e2]

end MoulinMajority.Find
