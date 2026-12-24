-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.LawBAgree`.
import MoulinMajority.Adaptive.Static.Proof.Programs.BatchDefs
import MoulinMajority.Adaptive.Static.Proof.Programs.LawBBits
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)

abbrev SpaceB := (Fin 2816 → Fp) × (Fin 8 → Block × (Fin 4 → Coin × Fp))
def blockB (b : SpaceB) (j : ℕ) : Block := (b.2 (.ofNat 8 j)).1
def tryB (b : SpaceB) (τ : ℕ) : Coin × Fp := (b.2 (.ofNat 8 (τ / 4))).2 (.ofNat 4 τ)
def wantB (K : ℕ) (ys : List (List Fp)) (b : SpaceB) (n : ℕ) : Option Bool :=
  if n < 61952 * K then
    if 236544 ≤ n % 247808 then some ((blockB b (n / 247808)).1 (.ofNat _ (n % 247808 - 236544)))
    else if n % 247808 / 11264 < 14 then
      some (((blockB b (n / 247808)).2 (.ofNat _ (n % 247808 % 11264))).1 (.ofNat _ (n % 247808 / 11264)))
    else some (((blockB b (n / 247808)).2 (.ofNat _ (n % 247808 % 11264))).2 (.ofNat _ (n % 247808 / 11264 - 14)))
  else if n < 62716 * K then
    if (n - 61952 * K) % 764 < 552 then
      some (((tryB b ((n - 61952 * K) / 764)).1.1 (.ofNat 12 ((n - 61952 * K) % 764 / 46))).val.testBit
        ((n - 61952 * K) % 764 % 46))
    else if (n - 61952 * K) % 764 < 676 then
      some ((tryB b ((n - 61952 * K) / 764)).1.2 (.ofNat 124 ((n - 61952 * K) % 764 - 552)))
    else if selOf ys ((n - 61952 * K) / 764) = some (2 * ((n - 61952 * K) / 764) + ((n - 61952 * K) % 764 - 676) / 44) then
      some ((tryB b ((n - 61952 * K) / 764)).2.val.testBit (((n - 61952 * K) % 764 - 676) % 44))
    else none
  else none
def BitsB (K : ℕ) (ys : List (List Fp)) (E : ℕ → Fp) (b : SpaceB) : Prop := ∀ n w, wantB K ys b n = some w → isOne (E n) = w
def PartsB (K : ℕ) (ys : List (List Fp)) (E : ℕ → Fp) (b : SpaceB) : Prop :=
  (∀ j < K / 4, blockOf E j = blockB b j) ∧ (∀ τ < K, coinOf K E τ = (tryB b τ).1) ∧
  ∀ τ < K, ∀ k, selOf ys τ = some k → gateVal K E k = (tryB b τ).2.val

theorem selOf_some {ys : List (List Fp)} {τ k : ℕ} (h : selOf ys τ = some k) : k = 2 * τ ∨ k = 2 * τ + 1 := by
  have := List.mem_of_find?_eq_some h; simpa using this
theorem bitsum_lt (f : ℕ → Bool) : ∀ n, ∑ l ∈ range n, 2 ^ l * (f l).toNat < 2 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, pow_succ]
    have := bitsum_lt f n; have : (f n).toNat ≤ 1 := Bool.toNat_le _
    nlinarith [Nat.mul_le_mul_left (2 ^ n) this]

section
variable {K : ℕ} {ys : List (List Fp)} {b : SpaceB}
theorem wantB_sg (hK : 4 ∣ K) {j : ℕ} (hj : j < K / 4) (g : Fin 11264) :
    wantB K ys b (247808 * j + 236544 + g) = some ((blockB b j).1 g) := by
  obtain ⟨q, rfl⟩ := hK
  have hg := g.isLt
  have e1 : (247808 * j + 236544 + (g : ℕ)) / 247808 = j := by omega
  have e2 : (247808 * j + 236544 + (g : ℕ)) % 247808 = 236544 + g := by omega
  have eg : (Fin.ofNat 11264 (236544 + (g : ℕ) - 236544)) = g := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  unfold wantB
  rw [if_pos (by omega)]
  simp only [e1, e2]
  rw [if_pos (by omega), eg]
theorem wantB_om1 (hK : 4 ∣ K) {j : ℕ} (hj : j < K / 4) (g : Fin 11264) (i : Fin 14) :
    wantB K ys b (247808 * j + 11264 * i + g) = some (((blockB b j).2 g).1 i) := by
  obtain ⟨q, rfl⟩ := hK
  have hg := g.isLt; have hi := i.isLt
  have e1 : (247808 * j + 11264 * (i : ℕ) + g) / 247808 = j := by omega
  have e2 : (247808 * j + 11264 * (i : ℕ) + g) % 247808 = 11264 * i + g := by omega
  have e3 : (11264 * (i : ℕ) + g) / 11264 = i := by omega
  have e4 : (11264 * (i : ℕ) + g) % 11264 = g := by omega
  have eg : (Fin.ofNat 11264 (g : ℕ)) = g := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  have ei : (Fin.ofNat 14 (i : ℕ)) = i := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  unfold wantB
  rw [if_pos (by omega)]
  simp only [e1, e2, e3, e4]
  rw [if_neg (by omega), if_pos (by omega), eg, ei]
theorem wantB_om2 (hK : 4 ∣ K) {j : ℕ} (hj : j < K / 4) (g : Fin 11264) (i : Fin 7) :
    wantB K ys b (247808 * j + 11264 * (14 + i) + g) = some (((blockB b j).2 g).2 i) := by
  obtain ⟨q, rfl⟩ := hK
  have hg := g.isLt; have hi := i.isLt
  have e1 : (247808 * j + 11264 * (14 + (i : ℕ)) + g) / 247808 = j := by omega
  have e2 : (247808 * j + 11264 * (14 + (i : ℕ)) + g) % 247808 = 11264 * (14 + i) + g := by omega
  have e3 : (11264 * (14 + (i : ℕ)) + g) / 11264 = 14 + i := by omega
  have e4 : (11264 * (14 + (i : ℕ)) + g) % 11264 = g := by omega
  have eg : (Fin.ofNat 11264 (g : ℕ)) = g := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  have ei : (Fin.ofNat 7 (14 + (i : ℕ) - 14)) = i := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  unfold wantB
  rw [if_pos (by omega)]
  simp only [e1, e2, e3, e4]
  rw [if_neg (by omega), if_neg (by omega), eg, ei]
theorem wantB_u {τ : ℕ} (hτ : τ < K) (u : Fin 12) {l : ℕ} (hl : l < 46) :
    wantB K ys b (61952 * K + 764 * τ + (46 * u + l)) = some (((tryB b τ).1.1 u).val.testBit l) := by
  have hu := u.isLt
  have e1 : (61952 * K + 764 * τ + (46 * (u : ℕ) + l) - 61952 * K) / 764 = τ := by omega
  have e2 : (61952 * K + 764 * τ + (46 * (u : ℕ) + l) - 61952 * K) % 764 = 46 * u + l := by omega
  have e3 : (46 * (u : ℕ) + l) / 46 = u := by omega
  have e4 : (46 * (u : ℕ) + l) % 46 = l := by omega
  have eu : (Fin.ofNat 12 (u : ℕ)) = u := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  unfold wantB
  rw [if_neg (by omega), if_pos (by omega)]
  simp only [e1, e2, e3, e4]
  rw [if_pos (by omega), eu]
theorem wantB_nb {τ : ℕ} (hτ : τ < K) (j : Fin 124) :
    wantB K ys b (61952 * K + 764 * τ + (552 + j)) = some ((tryB b τ).1.2 j) := by
  have hj := j.isLt
  have e1 : (61952 * K + 764 * τ + (552 + (j : ℕ)) - 61952 * K) / 764 = τ := by omega
  have e2 : (61952 * K + 764 * τ + (552 + (j : ℕ)) - 61952 * K) % 764 = 552 + j := by omega
  have ej : (Fin.ofNat 124 (552 + (j : ℕ) - 552)) = j := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  unfold wantB
  rw [if_neg (by omega), if_pos (by omega)]
  simp only [e1, e2]
  rw [if_neg (by omega), if_pos (by omega), ej]
theorem wantB_gate {τ k : ℕ} (hτ : τ < K) (hs : selOf ys τ = some k) {l : ℕ} (hl : l < 44) :
    wantB K ys b (61952 * K + 764 * (k / 2) + (676 + 44 * (k % 2) + l)) = some ((tryB b τ).2.val.testBit l) := by
  have hk := selOf_some hs
  have e1 : (61952 * K + 764 * (k / 2) + (676 + 44 * (k % 2) + l) - 61952 * K) / 764 = τ := by omega
  have e2 : (61952 * K + 764 * (k / 2) + (676 + 44 * (k % 2) + l) - 61952 * K) % 764 = 676 + 44 * (k % 2) + l := by omega
  have e3 : 2 * τ + (676 + 44 * (k % 2) + l - 676) / 44 = k := by omega
  have e4 : (676 + 44 * (k % 2) + l - 676) % 44 = l := by omega
  unfold wantB
  rw [if_neg (by omega), if_pos (by omega)]
  simp only [e1, e2, e3, e4]
  rw [if_neg (by omega), if_neg (by omega), if_pos hs]
theorem parts_of_bits (hK : 4 ∣ K) {E : ℕ → Fp} (hB : BitsB K ys E b) : PartsB K ys E b := by
  refine ⟨fun j hj => ?_, fun τ hτ => ?_, fun τ hτ k hs => ?_⟩
  · refine Prod.ext (funext fun g => hB _ _ (wantB_sg hK hj g)) (funext fun g => Prod.ext ?_ ?_)
    · exact funext fun i => hB _ _ (wantB_om1 hK hj g i)
    · exact funext fun i => hB _ _ (wantB_om2 hK hj g i)
  · refine Prod.ext (funext fun u => Fin.ext ?_) (funext fun j => hB _ _ (wantB_nb hτ j))
    have hU := ((tryB b τ).1.1 u).isLt
    have e : numAt K E τ (46 * u) 46 = ((tryB b τ).1.1 u).val := by
      unfold numAt
      rw [← bitsum_testBit 46 _ hU]
      exact sum_congr rfl fun l hl => by rw [bitAt, hB _ _ (wantB_u hτ u (mem_range.1 hl))]
    show numAt K E τ (46 * u) 46 % 2 ^ 46 = _
    rw [e, Nat.mod_eq_of_lt hU]
  · have hk := selOf_some hs
    have hv : (tryB b τ).2.val < 2 ^ 44 := lt_of_lt_of_le (ZMod.val_lt _) (by norm_num)
    unfold gateVal numAt
    rw [← bitsum_testBit 44 _ hv]
    refine sum_congr rfl fun l hl => ?_
    rw [bitAt, hB _ _ (wantB_gate hτ hs (mem_range.1 hl))]
theorem bits_of_parts (hK : 4 ∣ K) {E : ℕ → Fp} (hP : PartsB K ys E b) : BitsB K ys E b := by
  intro n w hw
  by_cases h1 : n < 61952 * K
  · obtain ⟨q, rfl⟩ := hK
    have hj : n / 247808 < 4 * q / 4 := by omega
    by_cases h2 : 236544 ≤ n % 247808
    · let g : Fin 11264 := ⟨n % 247808 - 236544, by omega⟩
      have en : n = 247808 * (n / 247808) + 236544 + g := by simp only [g]; omega
      rw [en, wantB_sg ⟨q, rfl⟩ hj g] at hw
      cases hw
      conv_lhs => rw [en]
      exact congrFun (congrArg Prod.fst (hP.1 _ hj)) g
    · by_cases h3 : n % 247808 / 11264 < 14
      · let g : Fin 11264 := ⟨n % 247808 % 11264, by omega⟩
        let i : Fin 14 := ⟨n % 247808 / 11264, h3⟩
        have en : n = 247808 * (n / 247808) + 11264 * i + g := by simp only [g, i]; omega
        rw [en, wantB_om1 ⟨q, rfl⟩ hj g i] at hw
        cases hw
        conv_lhs => rw [en]
        exact congrFun (congrArg Prod.fst (congrFun (congrArg Prod.snd (hP.1 _ hj)) g)) i
      · let g : Fin 11264 := ⟨n % 247808 % 11264, by omega⟩
        let i : Fin 7 := ⟨n % 247808 / 11264 - 14, by omega⟩
        have en : n = 247808 * (n / 247808) + 11264 * (14 + i) + g := by simp only [g, i]; omega
        rw [en, wantB_om2 ⟨q, rfl⟩ hj g i] at hw
        cases hw
        conv_lhs => rw [en]
        exact congrFun (congrArg Prod.snd (congrFun (congrArg Prod.snd (hP.1 _ hj)) g)) i
  · by_cases h4 : n < 62716 * K
    · have hτ : (n - 61952 * K) / 764 < K := by omega
      by_cases h5 : (n - 61952 * K) % 764 < 552
      · let u : Fin 12 := ⟨(n - 61952 * K) % 764 / 46, by omega⟩
        have hl : (n - 61952 * K) % 764 % 46 < 46 := by omega
        have en : n = 61952 * K + 764 * ((n - 61952 * K) / 764) + (46 * u + (n - 61952 * K) % 764 % 46) := by
          simp only [u]; omega
        rw [en, wantB_u hτ u hl] at hw
        cases hw
        have hc := congrArg Fin.val (congrFun (congrArg Prod.fst (hP.2.1 _ hτ)) u)
        simp only [coinOf] at hc
        have hlt : numAt K E ((n - 61952 * K) / 764) (46 * ↑u) 46 < 2 ^ 46 := bitsum_lt _ 46
        rw [Nat.mod_eq_of_lt hlt] at hc
        conv_lhs => rw [en]
        rw [← hc]
        exact testBit_of_bitsum 46 (fun l => bitAt K E ((n - 61952 * K) / 764) (46 * u + l)) _ rfl _ hl
      · by_cases h6 : (n - 61952 * K) % 764 < 676
        · let j : Fin 124 := ⟨(n - 61952 * K) % 764 - 552, by omega⟩
          have en : n = 61952 * K + 764 * ((n - 61952 * K) / 764) + (552 + j) := by simp only [j]; omega
          rw [en, wantB_nb hτ j] at hw
          cases hw
          conv_lhs => rw [en]
          exact congrFun (congrArg Prod.snd (hP.2.1 _ hτ)) j
        · have hw' := hw
          unfold wantB at hw'
          rw [if_neg h1, if_pos h4, if_neg h5, if_neg h6] at hw'
          split_ifs at hw' with hs
          have hl : ((n - 61952 * K) % 764 - 676) % 44 < 44 := by omega
          generalize hk : 2 * ((n - 61952 * K) / 764) + ((n - 61952 * K) % 764 - 676) / 44 = k at hs
          have en : n = 61952 * K + 764 * (k / 2) + (676 + 44 * (k % 2) + ((n - 61952 * K) % 764 - 676) % 44) := by omega
          rw [en, wantB_gate hτ hs hl] at hw
          cases hw
          conv_lhs => rw [en]
          rw [← hP.2.2 _ hτ _ hs]
          exact testBit_of_bitsum 44 (fun l => bitAt K E (k / 2) (676 + 44 * (k % 2) + l)) (gateVal K E k) rfl _ hl
    · exfalso; unfold wantB at hw; rw [if_neg h1, if_neg h4] at hw; cases hw
end
end MoulinMajority.Adaptive
