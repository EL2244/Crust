import Refine.RimeWider.Proof.Sums.Shares
/-! # Shares, rests and estimates are those of the model -/
noncomputable section
namespace Refine.RimeWider.Sums
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Finset (range Icc univ)
open _root_.RimeWider (PieceSet Splits)

/-! ## Coefficients -/
/-- Coefficient c, as a linear map. -/
def coefAt (c : ℕ) : Pair →ₗ[ℤ] ℤ where
  toFun x := coef x c
  map_add' x y := by unfold coef; split_ifs <;> simp
  map_smul' z x := by unfold coef; split_ifs <;> simp
theorem coefAt_apply (c : ℕ) (x : Pair) : coefAt c x = coef x c := rfl

/-! ## Numbered sets -/
section
variable {N : ℕ}
theorem mem_numbered {U : Finset (Fin N)} {i : Fin N} : i.val + 1 ∈ numbered U ↔ i ∈ U := by
  simp only [numbered, Finset.mem_image, Nat.add_right_cancel_iff, Fin.val_inj, exists_eq_right]
theorem succ_inj : Function.Injective fun i : Fin N => i.val + 1 := fun _ _ h => Fin.ext (Nat.succ_injective h)
theorem numbered_card (U : Finset (Fin N)) : (numbered U).card = U.card := Finset.card_image_of_injective _ succ_inj
theorem numbered_inj : Function.Injective (numbered (N := N)) := Finset.image_injective succ_inj
theorem numbered_sub (U : Finset (Fin N)) : numbered U ⊆ Icc 1 N := by
  intro j hj
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
  exact Finset.mem_Icc.2 ⟨by omega, i.isLt⟩
theorem numbered_subset {U V : Finset (Fin N)} : numbered U ⊆ numbered V ↔ U ⊆ V :=
  Finset.image_subset_image_iff succ_inj
theorem numbered_inter (U V : Finset (Fin N)) : numbered U ∩ numbered V = numbered (U ∩ V) :=
  (Finset.image_inter U V succ_inj).symm
theorem exists_numbered {S : Parties} (h : S ⊆ Icc 1 N) : ∃ V : Finset (Fin N), numbered V = S := by
  refine ⟨univ.filter (·.val + 1 ∈ S), ?_⟩
  ext j
  simp only [numbered, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hj => ?_⟩
  have := Finset.mem_Icc.1 (h hj)
  exact ⟨⟨j - 1, by omega⟩, by simpa [Nat.sub_add_cancel this.1] using hj, by simp [Nat.sub_add_cancel this.1]⟩
end

/-- With all holder sets, the places are the sets of T - 1 parties that do not hold a piece. -/
theorem places_sum {M : Type} [AddCommMonoid M] {N T : ℕ} (hT : 1 ≤ T) (hN : T ≤ N) (F : Parties → ℕ → M) :
    ∑ m ∈ range (allSets N (N - T + 1)).length, F (allSets N (N - T + 1))[m]! m =
      ∑ U : PieceSet N T, F (numbered U.1ᶜ) ((allSets N (N - T + 1)).idxOf (numbered U.1ᶜ)) := by
  have nd := allSets_nodup N (N - T + 1)
  have mem (U : PieceSet N T) : numbered U.1ᶜ ∈ allSets N (N - T + 1) :=
    mem_allSets.2 ⟨by rw [numbered_card, Finset.card_compl, U.2, Fintype.card_fin]; omega, numbered_sub _⟩
  have mem' : ∀ S ∈ allSets N (N - T + 1), S.card = N - T + 1 ∧ S ⊆ Icc 1 N := fun _ => mem_allSets.1
  generalize allSets N (N - T + 1) = l at *
  have back (U : PieceSet N T) : l[l.idxOf (numbered U.1ᶜ)]! = numbered U.1ᶜ := by
    rw [getElem!_pos l _ (List.idxOf_lt_length_of_mem (mem U)), List.getElem_idxOf]
  symm
  refine Finset.sum_bij (fun U _ => l.idxOf (numbered U.1ᶜ)) (fun U _ => Finset.mem_range.2 (List.idxOf_lt_length_of_mem (mem U)))
    (fun U _ V _ e => ?_) (fun m hm => ?_) fun U _ => by rw [back]
  · have := back U
    rw [e, back V] at this
    exact Subtype.ext (compl_injective (numbered_inj this)).symm
  · have hm := Finset.mem_range.1 hm
    obtain ⟨h1, h2⟩ := mem' _ (get_mem hm)
    obtain ⟨V, e⟩ := exists_numbered h2
    rw [← e, numbered_card] at h1
    refine ⟨⟨Vᶜ, by rw [Finset.card_compl, Fintype.card_fin, h1]; omega⟩, Finset.mem_univ _, ?_⟩
    show l.idxOf (numbered Vᶜᶜ) = m
    rw [compl_compl, e, getElem!_pos l m hm, nd.idxOf_getElem]

theorem modelled_of : Modelled := by
  intro φ ρ hρ h0 p ζ c s
  obtain ⟨t1, t2, -⟩ := (tame hρ).sizes
  obtain ⟨l1, -, l3⟩ := (tame hρ).L
  have hh : ρ.holders φ = allSets ρ.N (ρ.N - ρ.T + 1) := by rw [Row.holders, if_pos h0, Row.g]
  have hs (U : PieceSet ρ.N ρ.T) : s U = coef (p ((allSets ρ.N (ρ.N - ρ.T + 1)).idxOf (numbered U.1ᶜ))) c := by rw [← hh]
  refine ⟨fun n G hG => ?_, fun S hS => ?_⟩
  · have e : (ρ.groups φ)[n]! = numbered G := by rw [List.getElem!_eq_getElem?_getD, hG]; rfl
    rw [estimate, if_pos (List.getElem?_eq_some_iff.1 hG).1, _root_.RimeWider.estimate, RimeWider.held, ← coefAt_apply, map_add, add_comm, holding_sum, map_sum,
      Finset.sum_filter, Finset.sum_filter, e, hh,
      places_sum (by omega) t2.le fun U m => if numbered G ⊆ U then coefAt c (p m) else 0]
    refine congrArg (· + _) (Finset.sum_congr rfl fun U _ => ?_)
    rw [hs, coefAt_apply]
    exact if_congr (by rw [numbered_subset, Finset.subset_compl_iff_disjoint_left]) rfl rfl
  · have pos (U : PieceSet ρ.N ρ.T) : 1 ≤ (S \ U.1).card := by
      have := Finset.le_card_sdiff U.1 S
      rw [U.2, hS] at this; omega
    have sh (i : Fin ρ.N) : (coef (share φ ρ p (i.val + 1) (numbered S)) c : ℚ) / ρ.L =
        RimeWider.shareOf (evenly S) (s ·) i := by
      rw [share_eq, ← coefAt_apply, map_sum, RimeWider.shareOf, Finset.sum_filter]
      simp only [portion]
      rw [hh, places_sum (by omega) t2.le fun U m => coefAt c
        (if i.val + 1 ∈ U then ((ρ.L / (U ∩ numbered S).card : ℕ) : ℤ) • p m else 0), Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun U _ => ?_
      have ek : (numbered U.1ᶜ ∩ numbered S).card = (S \ U.1).card := by
        rw [numbered_inter, numbered_card, Finset.inter_comm, Finset.sdiff_eq_inter_compl]
      rw [ek, if_congr (mem_numbered.trans Finset.mem_compl) rfl rfl]
      by_cases hi : i ∉ U.1
      · rw [if_pos hi, if_pos hi]
        have k1 : (S \ U.1).card ≤ ρ.T := (Finset.card_le_card Finset.sdiff_subset).trans hS.le
        have k2 : (S \ U.1).card ≤ ρ.g := by
          have := Finset.card_le_card (show S \ U.1 ⊆ U.1ᶜ from fun j hj => Finset.mem_compl.2 (Finset.mem_sdiff.1 hj).2)
          rw [Finset.card_compl, U.2, Fintype.card_fin] at this
          rw [Row.g]; omega
        obtain ⟨d, hd⟩ := l3 _ (pos U) (le_min k2 k1)
        have p1 : ((S \ U.1).card : ℚ) ≠ 0 := by have := pos U; positivity
        have p2 : (d : ℚ) ≠ 0 := by
          rintro h; rw [Nat.cast_eq_zero] at h; rw [h] at hd; omega
        rw [map_smul, coefAt_apply, ← hs, evenly, smul_eq_mul, hd, Nat.mul_div_cancel_left _ (pos U)]
        push_cast
        field_simp
      · rw [if_neg hi, if_neg hi]; simp
    refine ⟨fun U x => ?_, fun i _ => ⟨sh i, ?_⟩⟩
    · have p1 : ((S \ U.1).card : ℚ) ≠ 0 := by have := pos U; positivity
      simp only [evenly, Finset.sum_const, nsmul_eq_mul]
      field_simp
    · rw [_root_.RimeWider.rest, ← sh i, rest, ← coefAt_apply, map_sub, Int.cast_sub, sub_div]; rfl
end Refine.RimeWider.Sums
