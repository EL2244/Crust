import Refine.MoulinMajority.Proof.Batch.Flow
import Refine.MoulinMajority.Proof.Batch.PlainModel
open Moulin MoulinMajority
/-! # The seven rounds of shows of a plain batch, in one form -/
noncomputable section
namespace Refine.Moulin.Plain
open Classical Finset Shared.Games Moulin.Proof

/-- What the rounds so far have given: the products for the nonces, their opened values, the correlations, the segments of
the comparisons and the products of sets. -/
structure Data where
  (made : ℕ → ℕ → Affine) (y : ℕ → ℕ → Fp) (u : ℕ → ℕ → Affine) (L : List (List (Affine × Affine))) (M : ℕ → ℕ → Affine)
variable (r : Row) (sg : ℕ → Affine) (K : ℕ) (lv : ℕ → ℕ) (D : Data)
def leadAt : ℕ → List (Relation Affine)
  | 0 => madeClaims sg K | 1 => nonceClaims (cell true) sg K lv D.made | 2 => corrClaims r (cell true) K lv D.y | _ => []
def ltOf (i : ℕ) : Affine := (D.L.map lessOf).getD i 0
def hotOf (k : ℕ) : ℕ → Affine := if k < 2 * K then oneHot (D.M k) else 0
def coinAt (s : ℕ) : List (Relation Affine) := if s = 0 then coinPairClaims K (coinBits sg K) else
  if s = 6 then endClaims (coinBits sg K) K (ltOf D) (hotOf K D) else midClaims K s D.L D.M
def noncesDone : Nonces Affine := (shownIn D.y, nonceOf (cell true) lv D.y, D.u)
def noncesAt : ℕ → Program Affine (Nonces Affine)
  | 0 => nonces4 r (cell true) sg K lv | 1 => nonces5 r (cell true) sg K lv D.made | 2 => nonces6 r (cell true) K lv D.y
  | _ => pure (noncesDone lv D)
def coinsAt (s : ℕ) : Program Affine (ℕ → Option (ℕ → Affine)) := if s = 0 then noiseAndMasks K (coinBits sg K) else coinMid K (coinBits sg K) s D.L D.M
def progAt (s : ℕ) : Program Affine (Outputs Affine) := beside (cell true) K (noncesAt r sg K lv D s) (coinsAt sg K D s)
def claimsAt (s : ℕ) : List (Relation Affine) := leadAt r sg K lv D s ++ coinAt sg K D s
def leadCount (s : ℕ) : ℕ := [2816, 2816, 256].getD s 0
def coinCount (s : ℕ) : ℕ := [320, 352, 373, 75, 30, 15, 244].getD s 0
/-- The data after step s on the results z. -/
def nextData (s : ℕ) (z : List (Fp × Affine)) : Data := let a := z.take (leadCount s * K); let c := z.drop (leadCount s * K)
  let first := (D.L.flatMap roundClaims).length
  { made := if s = 0 then heldBy (K / 4) 11264 a else D.made, y := if s = 1 then shownBy (K / 4) 11264 a else D.y
    u := if s = 2 then heldBy K 256 a else D.u
    L := if s = 0 then (List.range (15 * K)).map (testOf (coinBits sg K) (pairsOf K c)) else joinAll D.L ((c.take first).map (·.2))
    M := if s = 0 then fun k => startSets (gateOf (coinBits sg K) (pairsOf K c) k) else setsAfter s first D.M c }
def lastOuts (z : List (Fp × Affine)) : Outputs Affine := outsOf (cell true) K (noncesDone lv D) (coinsOf K z)
def restAt (s : ℕ) (z : List (Fp × Affine)) : Program Affine (Outputs Affine) := if s < 6 then progAt r sg K lv (nextData sg K D s z) (s + 1)
  else if ∀ i < 2 * K, shownOf z i = 0 ∨ shownOf z i = 1 then pure (lastOuts K lv D z) else .fail
variable {K} (hK : 4 ≤ K ∧ K ≤ 32 ∧ K % 4 = 0)
include hK
theorem lead_length : ∀ s, (leadAt r sg K lv D s).length = leadCount s * K
  | 0 => by rw [leadAt, madeClaims_length]; show _ = 2816 * K; omega
  | 1 => by rw [leadAt, nonceClaims_length]; show _ = 2816 * K; omega
  | 2 => by rw [leadAt, corrClaims_length]; rfl
  | _ + 3 => (Nat.zero_mul K).symm
omit hK in
theorem coin_length {s : ℕ} (h6 : s ≤ 6) (hL : 1 ≤ s → Segs K s D.L) : (coinAt sg K D s).length = coinCount s * K := by
  unfold coinAt
  split
  · next e => rw [e, coinPairClaims_length]; rfl
  · split
    · next e => rw [e, endClaims, List.length_append, claimList_length, length_flatMap_same (m := 121) fun _ _ => claimList_length ..]; show _ = 244 * K; ring
    · rw [(hL (by omega)).count (by omega) (by omega)]; congr 1; interval_cases s <;> first | rfl | omega
theorem unrolls_at {s : ℕ} (h6 : s ≤ 6) (hL : 1 ≤ s → Segs K s D.L) :
    Unrolls (progAt r sg K lv D s) (claimsAt r sg K lv D s) (restAt r sg K lv D s) := by
  have mid : ∀ s, 1 ≤ s → s ≤ 5 → Segs K s D.L → Unrolls (coinsAt sg K D s) (coinAt sg K D s) fun c =>
      coinMid K (coinBits sg K) (s + 1) (joinAll D.L ((c.take (D.L.flatMap roundClaims).length).map (·.2)))
        (setsAfter s (D.L.flatMap roundClaims).length D.M c) := fun s h1 h5 hs => by
    rw [coinsAt, coinAt, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact opens_mid _ (by omega) h1 h5 (List.ne_nil_of_length_pos (by rw [hs.length]; omega)) (hs.two h1 h5) _
  have late : ∀ s, 3 ≤ s → s ≤ 5 → Segs K s D.L → Unrolls (progAt r sg K lv D s) (claimsAt r sg K lv D s) (restAt r sg K lv D s) := fun s h3 h5 hs => by
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 3 := ⟨s - 3, by omega⟩
    refine (opens_beside_pure (cell true) (noncesDone lv D) (mid _ (by omega) h5 hs)).congr fun z _ => ?_
    have z0 : leadCount (s + 3) * K = 0 := Nat.zero_mul K
    simp only [restAt, if_pos (show s + 3 < 6 by omega), progAt, noncesAt, coinsAt, nextData, z0, List.drop_zero, noncesDone,
      Nat.add_eq_zero_iff, Nat.succ_ne_zero, and_false, if_false, show s + 3 ≠ 1 by omega, show s + 3 ≠ 2 by omega]
  interval_cases s
  · have e1 : progAt r sg K lv D 0 = beside (cell true) K (nonces4 r (cell true) sg K lv) (noiseAndMasks K (coinBits sg K)) := by
      simp only [progAt, noncesAt, coinsAt, if_true]
    have e2 : claimsAt r sg K lv D 0 = madeClaims sg K ++ coinPairClaims K (coinBits sg K) := by simp only [claimsAt, leadAt, coinAt, if_true]
    rw [e1, e2]
    refine (opens_beside (cell true) (opens_nonces4 r (cell true) sg lv hK.1) (opens_coins' (coinBits sg K) (by omega))).congr fun z _ => ?_
    rw [show (madeClaims sg K).length = leadCount 0 * K from lead_length r sg lv D hK 0]
    simp only [restAt, progAt, noncesAt, coinsAt, nextData, if_true, Nat.ofNat_pos, Nat.zero_add, one_ne_zero, if_false]
  · refine (opens_beside (cell true) (opens_nonces5 r (cell true) sg lv hK.1 D.made) (mid 1 le_rfl (by omega) (hL le_rfl))).congr fun z _ => ?_
    rw [show (nonceClaims (cell true) sg K lv D.made).length = leadCount 1 * K from lead_length r sg lv D hK 1]; rfl
  · refine (opens_beside (cell true) (opens_nonces6 r (cell true) lv hK.1 D.y) (mid 2 (by omega) (by omega) (hL (by omega)))).congr fun z _ => ?_
    rw [show (corrClaims r (cell true) K lv D.y).length = leadCount 2 * K from lead_length r sg lv D hK 2]; rfl
  · exact late 3 le_rfl (by omega) (hL (by omega))
  · exact late 4 (by omega) (by omega) (hL (by omega))
  · exact late 5 (by omega) (by omega) (hL (by omega))
  · have e : coinsAt sg K D 6 = coinEnd K (coinBits sg K) (ltOf D) (hotOf K D) := mid_six ..
    unfold progAt; rw [e]
    refine (opens_beside_pure (cell true) (noncesDone lv D) (opens_end (coinBits sg K) (by omega) _ _)).congr fun z _ => ?_
    rw [restAt, if_neg (show ¬ 6 < 6 by omega)]
    split <;> rfl
omit hK in
theorem segs_next {s : ℕ} (h5 : s ≤ 5) (hL : 1 ≤ s → Segs K s D.L) (z) : Segs K (s + 1) (nextData sg K D s z).L := by
  unfold nextData; dsimp only
  split
  · next e => subst e; exact segs_first _ _
  · exact (hL (by omega)).next (by omega) h5 _
/-- The masks and the products that each step takes, for one attempt. -/
def plainMasks (s : ℕ) : ℕ := [3136, 352, 373, 75, 30, 15, 0].getD s 0
def keptMasks (s : ℕ) : ℕ := [0, 0, 256, 0, 0, 0, 242].getD s 0
def productCount (s : ℕ) : ℕ := [3136, 3168, 3189, 75, 30, 15, 0].getD s 0
theorem lead_counts (s : ℕ) : productsIn (leadAt r sg K lv D s) = [2816, 2816, 2816].getD s 0 * K ∧
    masksIn false (leadAt r sg K lv D s) = [2816].getD s 0 * K ∧ masksIn true (leadAt r sg K lv D s) = [0, 0, 256].getD s 0 * K := by
  have len := lead_length r sg lv D hK s
  match s, len with
  | 0, len =>
    obtain ⟨a, b⟩ := uniform (l := leadAt r sg K lv D 0) (all_of_lists (w := 1) fun _ => rfl)
    rw [a, b, b, len]; simp [leadCount]
  | 1, len =>
    obtain ⟨a, b⟩ := uniform (l := leadAt r sg K lv D 1) (all_of_lists (w := 1) fun _ => rfl)
    rw [a, b, b, len]; simp [leadCount]
  | 2, len =>
    obtain ⟨a, b⟩ := uniform (l := leadAt r sg K lv D 2) (all_of_lists (w := 11) fun _ => by simp [corrPairs])
    rw [a, b, b, len]; simp [leadCount]; ring
  | _ + 3, _ => simp [leadAt, productsIn, masksIn]
theorem claim_counts {s : ℕ} (h6 : s ≤ 6) (hL : 1 ≤ s → Segs K s D.L) : (claimsAt r sg K lv D s).length = (leadCount s + coinCount s) * K ∧
    productsIn (claimsAt r sg K lv D s) = productCount s * K ∧ masksIn false (claimsAt r sg K lv D s) = plainMasks s * K ∧
    masksIn true (claimsAt r sg K lv D s) = keptMasks s * K := by
  obtain ⟨a1, a2, a3⟩ := lead_counts r sg lv D hK s
  have cl := coin_length sg D h6 hL
  have c : productsIn (coinAt sg K D s) = (if s = 6 then 0 else coinCount s) * K ∧ masksIn false (coinAt sg K D s) = (if s = 6 then 0 else coinCount s) * K ∧
      masksIn true (coinAt sg K D s) = (if s = 6 then 242 else 0) * K := by
    by_cases e : s = 6
    · subst e
      obtain ⟨p, m⟩ := uniform (all_of_lists (n := 2 * K) (m := 121) (mask := some true) (p := fun _ => ([] : Pairs Affine))
        (v := tiedOf (coinBits sg K) (ltOf D) (hotOf K D)) (w := 0) fun _ => rfl)
      have l := length_flatMap_same (n := 2 * K) (m := 121) (c := fun k => claimList (some true) 121 [] (tiedOf (coinBits sg K) (ltOf D) (hotOf K D) k))
        fun _ _ => claimList_length ..
      rw [show coinAt sg K D 6 = endClaims _ K _ _ from rfl, endClaims, productsIn_append, masksIn_append, masksIn_append, p, m, m, l,
        masksIn_claimList, masksIn_claimList]
      simp [productsIn, claimList, Function.comp_def]; ring
    · have t : ∀ c ∈ coinAt sg K D s, c.mask = some false ∧ c.pairs.length = 1 := by
        unfold coinAt; rw [if_neg e]; split
        · exact all_of_lists fun _ => rfl
        · exact mid_times _ _
      obtain ⟨p, m⟩ := uniform t
      rw [p, m, m, cl]; simp [e]
  rw [claimsAt, List.length_append, productsIn_append, masksIn_append, masksIn_append, lead_length r sg lv D hK, cl, a1, a2, a3, c.1, c.2.1, c.2.2]
  refine ⟨by ring, ?_, ?_, ?_⟩ <;> rw [← Nat.add_mul] <;> congr 1 <;> interval_cases s <;> rfl
end Refine.Moulin.Plain
