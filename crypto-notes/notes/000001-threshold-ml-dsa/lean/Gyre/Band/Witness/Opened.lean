import Gyre.Band.Witness.Play
import Common.Ladder.Proof.Ring
/-! # A band that opens, and what false responses would open -/
noncomputable section
namespace Gyre.Band
open Classical
open Finset hiding image
open Common hiding law
open Gyre.Online (offset View cOf viewOf scaled rounded offset_range lift_eq)
open LowerBounds.Exact (law fixedHash)

/-- Responses that are central, but for the value a at the places in S. -/
def marked (S : Finset (Fin (5 * 256))) (a : ℕ) : View :=
  (0, fun i => ((if i ∈ S then a else 4190208 : ℕ) : Fq), fun _ => ((4190080 : ℕ) : Fq))
variable {S : Finset (Fin (5 * 256))} {a : ℕ} {d : Vec 6 Fq} {e : Vec 6 ℤ}
theorem marked_z (h : a ≤ 1568) (i) : ((marked S a).2.1 i).val = if i ∈ S then a else 4190208 :=
  ZMod.val_cast_of_lt (by show _ < 8380417; split <;> omega)
theorem marked_r (k) : ((marked S a).2.2 k).val = 4190080 := ZMod.val_cast_of_lt (by show _ < 8380417; omega)
theorem marked_w : (marked S a).1 = 0 := rfl
theorem bandZ_marked (h : a ≤ 1568) : bandZ (marked S a) = S := by
  ext i
  simp only [bandZ, mem_filter, mem_univ, true_and, marked_z h, Inside, q]
  by_cases hi : i ∈ S <;> simp only [hi, if_true, if_false, iff_true, iff_false] <;> omega
theorem verdict_marked (he : ∀ k, |e k| ≤ 200704) (k) {x : ℤ} (hx : 4190080 - 16 * 8191 = x ∨ 4190080 = x) :
    verdict (d k) 0 (e k) x = some false := by
  have := abs_le.1 (he k); have := offset_range (d k)
  simp only [verdict_some, lowPart, Hints, ZMod.val_zero, abs_lt, q, Nat.cast_ofNat, if_true, Bool.false_eq_true, false_iff]
  omega
theorem opened_marked (h : a ≤ 1568) (hS : #S ≤ 120) (he : ∀ k, |e k| ≤ 200704) (m : Masks) :
    opened d e (marked S a) m = some (fun i => if i ∈ S then some (m.1 i) else none, fun _ => none) := by
  have e2 : bandR d e (marked S a) = ∅ := filter_eq_empty_iff.2 fun k _ => not_not.2
    ⟨false, verdict_marked he k (.inl (by rw [marked_r]; rfl)), verdict_marked he k (.inr (by rw [marked_r]; rfl))⟩
  unfold opened
  rw [bandZ_marked h, e2, if_pos (by simpa using hS)]
  simp only [notMem_empty, if_false]
theorem accepts_marked (he : ∀ k, |e k| ≤ 200704) :
    Accepts d e (marked S 1568) (fun i => if i ∈ S then some 0 else none, fun _ => none) := by
  have v (k) : verdict (d k) ((marked S 1568).1 k) (e k) ((marked S 1568).2.2 k - 16 * (((none : Option (Fin 8192)).getD 0).val : Fq)).val =
      some false := verdict_marked he k (.inr (by simp [marked_r]))
  refine ⟨fun i => ?_, fun k h => ?_, (card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ h => ?_)).trans_le (Nat.zero_le _)⟩
  · have : ((if i ∈ S then some (0 : Fin 32768) else none).getD 0) = 0 := by split <;> rfl
    simp only [this, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, marked_z le_rfl, Inside, q]
    split <;> omega
  · cases (v k).symm.trans h
  · cases (v k).symm.trans h
/-- The places from 120 j up to 120 (j + 1). -/
def stretch (j : ℕ) : Finset (Fin (5 * 256)) := {i | i.val / 120 = j}
theorem mem_stretch {j i} : i ∈ stretch j ↔ i.val / 120 = j := by simp only [stretch, mem_filter, mem_univ, true_and]
theorem card_stretch (j : ℕ) : #(stretch j) ≤ 120 := by
  refine (card_le_card_of_injOn (t := range 120) (·.val % 120) (fun x _ => ?_) fun x hx y hy h => ?_).trans (card_range _).le
  · exact mem_coe.2 (mem_range.2 (Nat.mod_lt _ (by omega)))
  · have := mem_stretch.1 (mem_coe.1 hx); have := mem_stretch.1 (mem_coe.1 hy)
    exact Fin.ext (by dsimp only at h; omega)
attribute [local irreducible] stretch in
/-- Control: if parties took the band from responses that nobody checked, eleven false views would open all of m. -/
theorem false_views (d : Vec 6 Fq) (he : ∀ k, |e k| ≤ 200704) : ∃ v : Fin 11 → View, ∀ (m : Masks) i,
    ∃ j o, opened d e (v j) m = some o ∧ o.1 i = some (m.1 i) := ⟨fun j => marked (stretch j) 0, fun m i =>
  ⟨⟨i.val / 120, by omega⟩, _, opened_marked (by omega) (card_stretch _) he m, if_pos (mem_stretch.2 rfl)⟩⟩
theorem view_marked (d : Vec 6 Fq) (c) : cover (viewOf 0 0 0 d (marked S a).2.1 0 c) 0 = marked S a := by
  have hx : scaled 0 (marked S a).2.1 0 0 = (marked S a).2.2 := funext fun k => by
    have : Mat.app 0 (fun i => ((((marked S a).2.1 i).val / 8 : ℕ) : Fq) - 523776) k = 0 := by simp [Mat.app, ringMul]
    rw [scaled, this]
    simp only [marked, Pi.zero_apply, ZMod.val_zero]
    norm_num
  have hw : rounded d (marked S a).2.2 0 = 0 := funext fun k => by
    have := offset_range (d k)
    rw [rounded, lift_eq (m := 16 * 261880) (by simp only [marked]; norm_num) (by omega) (by unfold q; omega), Int.cast_mul,
      show ((16 : ℤ) : ZMod 16) = 0 from rfl]
    simp
  have z {n} : scale c (modq (0 : Vec n ℤ)) = 0 := by rw [modq_zero, Common.Ladder.scale_zero]
  unfold cover viewOf
  rw [hx, hw, Prod.fst_zero, Prod.snd_zero, z, z]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun k => ?_)) <;> simp
attribute [local irreducible] marked shown opened in
/-- For the zero matrix and the zero key, under every hash, D and μ, an attempt can open a mask on its band and be accepted. -/
theorem banded (H : Bytes → Out) (d : Vec 6 Fq) (mu : Bytes) : ∃ x σ o i, (x, some σ) ∈ (law (attempt (fixedHash H) 0 0 d mu)).support ∧
    x.2.1 = some o ∧ o.1 i ≠ none := by
  let S : Finset (Fin (5 * 256)) := {⟨0, by omega⟩}
  have he (c) (k) : |scale c (low (image 0 0)) k| ≤ 200704 := by
    rw [Common.image_zero, show low (0 : Vec 6 Fq) = 0 from funext fun _ => by simp [low_form, modpm], Common.Ladder.scale_zero]; simp
  have ho (c) := opened_marked (S := S) (a := 1568) (d := d) le_rfl (by simp [S]) (he c) 0
  have hs (c) : shown (image 0 0) c d (cover (viewOf 0 0 0 d (marked S 1568).2.1 0 c) 0) 0 =
      (marked S 1568, some (fun i => if i ∈ S then some 0 else none, fun _ => none), some 0) := by
    rw [view_marked]
    unfold shown
    exact Prod.ext rfl (Prod.ext (ho c) (if_pos ⟨_, ho c, accepts_marked (he c)⟩))
  obtain ⟨σ, hσ⟩ : ∃ σ, (tryOut H 0 0 d mu 0 (marked S 1568).2.1 0).2 = some σ := ⟨_, signature_eq 0 _ (congrArg (·.2.2) (hs _))⟩
  refine ⟨(tryOut H 0 0 d mu 0 (marked S 1568).2.1 0).1, σ, _, ⟨0, by omega⟩, ?_, congrArg (·.2.1) (hs _), by simp [S]⟩
  simp only [law_attempt, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨0, PMF.mem_support_uniformOfFintype _, _, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _,
    Prod.ext rfl hσ.symm⟩
end Gyre.Band
