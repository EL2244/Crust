-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.LawBKeep`.
import MoulinHelped.Adaptive.Static.Proof.Programs.LawBFib
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)

variable {K : ℕ} {live : ℕ → ℕ} {ys : List (List Moulin.Fp)} {y : MoulinMajority.Vals} {Fr : Bool → ℕ → Prop} {base : Dealt}

theorem move_fib (hK4 : 4 ≤ K) (hK32 : K ≤ 32) (hdiv : 4 ∣ K) (hlive : ∀ i < K, live i < 2 * K)
    (hinj : ∀ i < K, ∀ j < K, live i = live j → i = j) (hFs : ∀ n < 62716 * K, Fr false n)
    (hFl : ∀ i < K, ∀ g < 2816, Fr true (2816 * live i + g)) (hFm : ∀ k < 2816, Fr true (5632 * K + k))
    (hy : ∀ n < 62716 * K, (y n).1 ≠ 0) {b b' : SpaceB} {x : Fresh} (h : FibB K live ys y Fr base x b) :
    FibB K live ys y Fr base (moveB K live ys b b' x) b' := by
  obtain ⟨hsq, ⟨htell, hgood⟩, hm, hP⟩ := h
  have hB := bits_of_parts hdiv hP
  have hE := progSignAt_move (live := live) (ys := ys) (y := y) (base := base) hK32 hFs b b' x
  have hunit : ∀ n < 62716 * K, progSignAt y (mergeWith Fr base x) n = 1 ∨ progSignAt y (mergeWith Fr base x) n = -1 :=
    fun n hn => progSignAt_unit (hy n hn) (hsq n hn)
  have hB' : BitsB K ys (progSignAt y (mergeWith Fr base (moveB K live ys b b' x))) b' := by
    intro n w' hw'
    obtain ⟨w, hw⟩ : ∃ w, wantB K ys b n = some w := by
      have := wantB_isSome (K := K) (ys := ys) b b' n
      rw [hw'] at this
      exact Option.isSome_iff_exists.1 (by simpa using this)
    have hn := wantB_lt hw
    have hold := hB n w hw
    rw [hE n]
    by_cases hww : w = w'
    · subst hww
      rw [if_neg fun ⟨a, a', h1, h2, h3⟩ => h3 (by rw [hw] at h1; rw [hw'] at h2; cases h1; cases h2; rfl)]
      exact hold
    · rw [if_pos ⟨w, w', hw, hw', hww⟩, isOne_neg (hunit n hn), hold]
      cases w <;> cases w' <;> simp_all
  have hP' := parts_of_bits hdiv hB'
  have hlow : ∀ τ < K, ∀ g < 2816, 2816 * live τ + g < 5632 * K := fun τ hτ g hg => by have := hlive τ hτ; omega
  have hsh : ∀ τ < K, ∀ g < 2816, shiftB K live b b' (2816 * live τ + g) = nonceB b' τ g - nonceB b τ g := by
    intro τ hτ g hg
    unfold shiftB
    rw [if_neg (by have := hlow τ hτ g hg; omega), zero_add]
    have hex : ∃ τ' < K, live τ' = (2816 * live τ + g) / 2816 := ⟨τ, hτ, by omega⟩
    rw [dif_pos hex]
    have hc := hex.choose_spec
    have e : hex.choose = τ := hinj _ hc.1 _ hτ (by rw [hc.2]; omega)
    rw [e, show (2816 * live τ + g) % 2816 = g by omega]
  refine ⟨fun n hn => ?_, ⟨fun b₁ hb₁ g hg => ?_, fun k hk => ?_⟩, fun k hk => ?_, hP'⟩
  · rw [merge_move_false hK32 hFs]
    have := hsq n hn
    split_ifs <;> simp only [neg_mul_neg, this]
  · have hτ : 4 * b₁ + g / 2816 < K := by omega
    have hg' : g % 2816 < 2816 := Nat.mod_lt _ (by norm_num)
    have hc : 2816 * live (4 * b₁ + g / 2816) + g % 2816 < 2 ^ 22 := by have := hlow _ hτ _ hg'; omega
    rw [merge_move_true (hFl _ hτ _ hg') hc, hsh _ hτ _ hg', htell b₁ hb₁ g hg, hP.1 b₁ hb₁, hP'.1 b₁ hb₁]
    have e1 : (4 * b₁ + g / 2816) / 4 = b₁ := by omega
    have e2 : 2816 * ((4 * b₁ + g / 2816) % 4) + g % 2816 = g := by omega
    simp only [nonceB, e1, e2]
    ring
  · by_cases hs : selOf ys (k / 2) = some k
    · have hτ : k / 2 < K := by omega
      have hv := hP'.2.2 (k / 2) hτ k hs
      rw [hv, if_pos (lt_of_lt_of_le (ZMod.val_lt _) le_rfl)]
      have := List.find?_some hs
      simpa using this
    · rw [hgood k hk]
      have hτ : k / 2 < K := by omega
      have e : gateVal K (progSignAt y (mergeWith Fr base (moveB K live ys b b' x))) k =
          gateVal K (progSignAt y (mergeWith Fr base x)) k := by
        unfold gateVal numAt
        refine sum_congr rfl fun l hl => ?_
        simp only [bitAt]
        rw [hE, if_neg fun ⟨w, w', h1, _, _⟩ => by
          rw [wantB_gate_none hτ rfl hs (mem_range.1 hl)] at h1; cases h1]
      rw [e]
  · have hc : 5632 * K + k < 2 ^ 22 := by omega
    rw [merge_move_true (hFm k hk) hc, hm k hk]
    unfold shiftB
    rw [if_pos (by omega), dif_neg fun ⟨τ, hτ, e⟩ => by have := hlive τ hτ; omega]
    simp only [Nat.add_sub_cancel_left]
    ring
end MoulinHelped.Adaptive.Prog
