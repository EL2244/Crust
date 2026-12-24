import Honest.FOpen
import Honest.BRead
import Model.PB.TrKeep
/-! The values that open in a phase, and the sums of a challenge. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
open Sig.Assemble (toq matVec)
open E2E.PB.Alg Lean.Grind
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
attribute [local irreducible] Sig.sumTo tab
noncomputable section

theorem lowOf_p {o : Sec} {n : Nat} (h : n < 673664) : (lowOf o).p n = o.p n := if_pos h
section Values
variable {f : Nat} {live ins : Nat → Bool} {x : Nat → Int} {d : BatchDraw} {a : Sec}
  (ha : ∀ n, n < pv → a.p n = (newB f 32 live ins (fun _ => 0) (fun _ => 0) d).p n)
include ha
theorem val_x {c : Nat} (hc : c < 32) {m : Nat} (hm : m < 3464) : (lowOf a).p (base c + m) =
    if m < 2816 then (d.nonce c m : FP) else Sig.sumTo 11 fun i => slotL (m - 2816) (fun j => (d.nonce c (256 * i + j) : FP)) *
      slotL ((648 - (m - 2816)) % 648) fun j => (d.sh (256 * i + j) : FP) := by
  have b : base c + m < 673664 := by unfold base; omega
  rw [lowOf_p b, ha _ b]
  simp only [newB, base]
  rw [show (2816 + 3710 * c + m - 2816) / 3710 = c by omega, show (2816 + 3710 * c + m - 2816) % 3710 = m by omega,
    if_neg (by omega), if_neg (by unfold xb; omega), if_pos hm, if_neg (by omega)]
theorem val_t {t : Nat} (ht : t < 160) (hl : live (t / 2) = true) {m : Nat} (h2 : m < 123) : (lowOf a).p (E2E.side t + m) =
    if m = 0 then (((d.nonceKit (t / 2)).kept (t % 2) : Int) : FP) else Sig.iv ((d.nonceKit (t / 2)).cell (t % 2) (m - 1)) := by
  have b : E2E.side t + m < 673664 := by unfold E2E.side base; omega
  rw [lowOf_p b, ha _ b]
  simp only [newB, E2E.side, base]
  rw [show (2816 + 3710 * (t / 2) + 3464 + 123 * (t % 2) + m - 2816) / 3710 = t / 2 by omega,
    show (2816 + 3710 * (t / 2) + 3464 + 123 * (t % 2) + m - 2816) % 3710 = 3464 + 123 * (t % 2) + m by omega,
    if_neg (by omega), if_neg (by unfold xb; omega), if_neg (by omega), if_neg (by simp [hl]),
    show (3464 + 123 * (t % 2) + m - 3464) % 123 = m by omega, show (3464 + 123 * (t % 2) + m - 3464) / 123 = t % 2 by omega]
theorem val_u {c : Nat} (hc : c < 32) : uShare (lowOf a) ((tab 2816 fun n => (x n : FP) - (d.sh n : FP)).getD · 0) c =
    Sig.sumTo 11 fun i => toL (polys (d.nonce c) i) * (toL (polys x i)).conj := by
  have e1 : unslot (fun t => (lowOf a).p (base c + 2816 + t)) =
      Sig.sumTo 11 fun i => Sig.NP.ofCoeffs (fun j => (d.nonce c (256 * i + j) : FP)) *
        (Sig.NP.ofCoeffs fun j => (d.sh (256 * i + j) : FP)).conj := by
    rw [← unslot_slots 11 (fun i j => (d.nonce c (256 * i + j) : FP)) fun i j => (d.sh (256 * i + j) : FP)]
    exact unslot_congr fun t ht => by
      rw [Nat.add_assoc, val_x ha hc (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  unfold uShare
  rw [e1, ← Sig.sumTo_add]
  refine Sig.sumTo_congr fun i hi => ?_
  have x1 : polyP (lowOf a).p (base c) i = toL (polys (d.nonce c) i) := polyP_eq fun j hj => by
    rw [Nat.add_assoc, val_x ha hc (by omega), if_pos (by omega)]
  have x2 : toL (polys x i) = (Sig.NP.ofCoeffs fun j => (d.sh (256 * i + j) : FP)) +
      polyP ((tab 2816 fun n => (x n : FP) - (d.sh n : FP)).getD · 0) 0 i := Sig.NP.ext_coeff fun j hj => by
    rw [cf_add, toL_polys, polyP, Sig.NP.coeff_ofCoeffs _ hj, Sig.NP.coeff_ofCoeffs _ hj, Sig.NP.coeff_ofCoeffs _ hj, tab_getD,
      if_pos (by omega)]
    simp only [Nat.zero_add]; grind
  rw [x1, x2, Sig.NP.conj_add, ← toL_polys]
  grind
/-- The value of v on the secrets. -/
theorem v_value {c t : Nat} (hc : c < 32) (ht : t < 160) (hl : live (t / 2) = true) (ch : Sig.NP Int) :
    vShare (lowOf a) (keySec x).p ((tab 2816 fun n => (x n : FP) - (d.sh n : FP)).getD · 0) c t ch = vOf x d (c, t, ch) := by
  have e3 : ∀ j, j < 128 → (polyP (keySec x).p 2816 0).coeff j = (toL (rowL.Gam x)).coeff j := fun j hj => by
    rw [polyP, Sig.NP.coeff_ofCoeffs _ (by omega), toL, Sig.NP.coeff_ofCoeffs _ (by omega)]
    simp only [keySec]
    rw [if_neg (by omega), if_pos (by omega), show 2816 + 256 * 0 + j - 2816 = j by omega]
  have e0 : (keySec x).p 2816 = (((rowL.Gam x).coeff 0 : Int) : FP) := rfl
  have e4 := val_t ha ht hl (m := 0) (by omega)
  rw [Nat.add_zero, if_pos rfl] at e4
  simp only [vShare, vOf]
  rw [val_u ha hc, sum127_congr _ e3, e0, e4, Lean.Grind.Ring.intCast_add, expo_cast]
  grind
theorem b_value (hd : (batchDraw f 32).Supp d) {c t : Nat} (ht : t < 160) (hl : live (t / 2) = true) (ch : Sig.NP Int) :
    bShare (lowOf a) (t, vOf x d (c, t, ch)) = bitOf x d (c, t, ch) := by
  have hr : (d.nonceKit (t / 2)).r (t % 2) < 16291530649 := E2E.PB.Tr.batch_r hd _ _
  have cell : ∀ j, j < 122 → (lowOf a).p (E2E.side t + 1 + j) = Sig.iv ((d.nonceKit (t / 2)).cell (t % 2) j) :=
    fun j hj => by rw [Nat.add_assoc, val_t ha ht hl (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  have lt : (d.nonceKit (t / 2)).r (t % 2) / 2 ^ 27 < 122 := by omega
  have hv : (((vOf x d (c, t, ch)).val : Nat) : Int) = (rowL.expo x (d.nonce c) ch + (d.nonceKit (t / 2)).kept (t % 2)) % 16291530649 :=
    valP_cast _
  have acc : Accepts x d (c, t, ch) ↔ liveU (sideU (d.nonceKit (t / 2)).u (t % 2)) ∧
      rowL.Admits (vOf x d (c, t, ch)).val ((d.nonceKit (t / 2)).r (t % 2)) := by rw [hv]; exact Iff.rfl
  unfold bShare bitOf
  rw [sumTo_one _ lt fun j hj ne => by
    simp only []
    rw [cell j hj]
    split
    · exact if_neg fun z => ne z.2.symm
    · rfl]
  simp only []
  rw [cell _ lt]
  have ad := admits_cell (vOf x d (c, t, ch)).val ((d.nonceKit (t / 2)).r (t % 2))
  by_cases y : rowL.Admits (vOf x d (c, t, ch)).val ((d.nonceKit (t / 2)).r (t % 2))
  · rw [if_pos (ad.2 y)]
    by_cases l : liveU (sideU (d.nonceKit (t / 2)).u (t % 2))
    · exact (if_pos (show KitDraw.cell _ _ _ from ⟨l, rfl⟩)).trans (if_pos (acc.2 ⟨l, y⟩)).symm
    · exact (if_neg fun z : KitDraw.cell _ _ _ => l z.1).trans (if_neg fun z => l (acc.1 z).1).symm
  · rw [if_neg fun z => y (ad.1 z), if_neg fun z => y (acc.1 z).2]
end Values
theorem bit_getD {x d} {L : List (Nat × Nat × Sig.NP Int)} {g : Nat} (h : g < L.length) :
    (L.map (bitOf x d)).getD g 0 = bitOf x d (L.getD g (0, 0, 0)) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]
/-- ν vanishes at the selected challenge, among the challenges of n ≤ 3 places. -/
theorem nu_sel {x d} {L : List (Nat × Nat × Sig.NP Int)} (hL : L.length % 2 = 0 ∧ L.length ≤ 6) {g : Nat} (h : selected x d L = some g) :
    g < L.length ∧ 1 + nuOf (L.map (bitOf x d)) g = 0 := by
  unfold selected at h
  obtain ⟨h1, h2, h3⟩ := List.find?_range_eq_some.1 h
  have hg : g < L.length := List.mem_range.1 h2
  have h1 := _root_.of_decide_eq_true h1
  refine ⟨hg, ?_⟩
  have z : ∀ j, j < g / 2 → bOf (L.map (bitOf x d)) j = 0 := fun j hj => by
    have a := h3 (2 * j) (by omega)
    have b := h3 (2 * j + 1) (by omega)
    rw [show 2 * j + 1 - 2 * (2 * j % 2) = 2 * j + 1 by omega] at a
    rw [show 2 * j + 1 + 1 - 2 * ((2 * j + 1) % 2) = 2 * j by omega] at b
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at a b
    unfold bOf
    rw [bit_getD (by omega), bit_getD (by omega)]
    unfold bitOf
    by_cases p : Accepts x d (L.getD (2 * j) (0, 0, 0)) <;> by_cases p' : Accepts x d (L.getD (2 * j + 1) (0, 0, 0))
    · rw [if_pos p, if_pos p']; grind
    · exact absurd ⟨p, p'⟩ a
    · exact absurd ⟨p', p⟩ b
    · rw [if_neg p, if_neg p']; grind
  unfold nuOf
  rw [MM.lsum_eq_zero fun j hj => by rw [z j (List.mem_range.1 hj)]; grind]
  unfold bOf
  rw [bit_getD (by omega), bit_getD (by omega)]
  unfold bitOf
  by_cases c : g % 2 = 0
  · rw [show g + 1 - 2 * (g % 2) = 2 * (g / 2) + 1 by omega] at h1
    rw [if_pos c, show 2 * (g / 2) = g by omega, if_pos h1.1, if_neg (by rw [show g + 1 = 2 * (g / 2) + 1 by omega]; exact h1.2)]
    grind
  · rw [show g + 1 - 2 * (g % 2) = 2 * (g / 2) by omega] at h1
    rw [if_neg c, show 2 * (g / 2) + 1 = g by omega, if_pos h1.1, if_neg h1.2]
    grind
theorem cast_ne {z : Int} (h1 : -100 ≤ z) (h2 : z ≤ 100) (h : (z : FP) = 0) : z = 0 := by
  have e := valP_cast z
  rw [h, Zp.val_zero] at e
  have e' : (0 : Int) = z % 16291530649 := e
  omega
theorem cast_one : ((1 : Int) : FP) = 1 := by first | exact Lean.Grind.Ring.intCast_one | exact Lean.Grind.Ring.intCast_ofNat 1 | rfl
theorem cast_zero : ((0 : Int) : FP) = 0 := by first | exact Lean.Grind.Ring.intCast_zero | exact Lean.Grind.Ring.intCast_ofNat 0 | rfl
theorem nu_cast (b : List FP) (B : Nat → Int) (hb : ∀ i, i < 6 → b.getD i 0 = (B i : FP)) {g : Nat} (hg : g < 6) :
    1 + nuOf b g = ((1 + (if 2 ≤ g then 3 * (B 0 - B 1) else 0) + (if 4 ≤ g then 9 * (B 2 - B 3) else 0) +
      (if g % 2 = 0 then -(B (2 * (g / 2)) - B (2 * (g / 2) + 1)) else B (2 * (g / 2)) - B (2 * (g / 2) + 1)) : Int) : FP) := by
  have h0 := hb 0 (by omega); have h1 := hb 1 (by omega); have h2 := hb 2 (by omega)
  have h3 := hb 3 (by omega); have h4 := hb 4 (by omega); have h5 := hb 5 (by omega)
  have r0 : nuOf b 0 = 0 + -(b.getD 0 0 - b.getD 1 0) := rfl
  have r1 : nuOf b 1 = 0 + (b.getD 0 0 - b.getD 1 0) := rfl
  have r2 : nuOf b 2 = (3 ^ 1 * (b.getD 0 0 - b.getD 1 0) + 0) + -(b.getD 2 0 - b.getD 3 0) := rfl
  have r3 : nuOf b 3 = (3 ^ 1 * (b.getD 0 0 - b.getD 1 0) + 0) + (b.getD 2 0 - b.getD 3 0) := rfl
  have r4 : nuOf b 4 = (3 ^ 1 * (b.getD 0 0 - b.getD 1 0) + (3 ^ 2 * (b.getD 2 0 - b.getD 3 0) + 0)) + -(b.getD 4 0 - b.getD 5 0) := rfl
  have r5 : nuOf b 5 = (3 ^ 1 * (b.getD 0 0 - b.getD 1 0) + (3 ^ 2 * (b.getD 2 0 - b.getD 3 0) + 0)) + (b.getD 4 0 - b.getD 5 0) := rfl
  rw [h0, h1] at r0 r1 r2 r3 r4 r5
  rw [h2, h3] at r2 r3 r4 r5
  rw [h4, h5] at r4 r5
  have c1 : ((1 : Int) : FP) = 1 := cast_one
  have c0 : ((0 : Int) : FP) = 0 := cast_zero
  have c3 : ((3 : Int) : FP) = 3 := Lean.Grind.Ring.intCast_ofNat 3
  have c9 : ((9 : Int) : FP) = 9 := Lean.Grind.Ring.intCast_ofNat 9
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [r0, show (1 + (if 2 ≤ 0 then 3 * (B 0 - B 1) else 0) + (if 4 ≤ 0 then 9 * (B 2 - B 3) else 0) +
      (if 0 % 2 = 0 then -(B (2 * (0 / 2)) - B (2 * (0 / 2) + 1)) else B (2 * (0 / 2)) - B (2 * (0 / 2) + 1)) : Int) = 1 + 0 + 0 + -(B 0 - B 1) from rfl]
    simp only [Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_sub, Lean.Grind.Ring.intCast_neg, c0, c1]; grind
  · rw [r1, show (1 + (if 2 ≤ 1 then 3 * (B 0 - B 1) else 0) + (if 4 ≤ 1 then 9 * (B 2 - B 3) else 0) +
      (if 1 % 2 = 0 then -(B (2 * (1 / 2)) - B (2 * (1 / 2) + 1)) else B (2 * (1 / 2)) - B (2 * (1 / 2) + 1)) : Int) = 1 + 0 + 0 + (B 0 - B 1) from rfl]
    simp only [Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_sub, c0, c1]; grind
  · rw [r2, show (1 + (if 2 ≤ 2 then 3 * (B 0 - B 1) else 0) + (if 4 ≤ 2 then 9 * (B 2 - B 3) else 0) +
      (if 2 % 2 = 0 then -(B (2 * (2 / 2)) - B (2 * (2 / 2) + 1)) else B (2 * (2 / 2)) - B (2 * (2 / 2) + 1)) : Int) =
        1 + 3 * (B 0 - B 1) + 0 + -(B 2 - B 3) from rfl]
    simp only [Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_sub, Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_neg, c0, c1, c3]; grind
  · rw [r3, show (1 + (if 2 ≤ 3 then 3 * (B 0 - B 1) else 0) + (if 4 ≤ 3 then 9 * (B 2 - B 3) else 0) +
      (if 3 % 2 = 0 then -(B (2 * (3 / 2)) - B (2 * (3 / 2) + 1)) else B (2 * (3 / 2)) - B (2 * (3 / 2) + 1)) : Int) =
        1 + 3 * (B 0 - B 1) + 0 + (B 2 - B 3) from rfl]
    simp only [Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_sub, Lean.Grind.Ring.intCast_mul, c0, c1, c3]; grind
  · rw [r4, show (1 + (if 2 ≤ 4 then 3 * (B 0 - B 1) else 0) + (if 4 ≤ 4 then 9 * (B 2 - B 3) else 0) +
      (if 4 % 2 = 0 then -(B (2 * (4 / 2)) - B (2 * (4 / 2) + 1)) else B (2 * (4 / 2)) - B (2 * (4 / 2) + 1)) : Int) =
        1 + 3 * (B 0 - B 1) + 9 * (B 2 - B 3) + -(B 4 - B 5) from rfl]
    simp only [Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_sub, Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_neg, c1, c3, c9]; grind
  · rw [r5, show (1 + (if 2 ≤ 5 then 3 * (B 0 - B 1) else 0) + (if 4 ≤ 5 then 9 * (B 2 - B 3) else 0) +
      (if 5 % 2 = 0 then -(B (2 * (5 / 2)) - B (2 * (5 / 2) + 1)) else B (2 * (5 / 2)) - B (2 * (5 / 2) + 1)) : Int) =
        1 + 3 * (B 0 - B 1) + 9 * (B 2 - B 3) + (B 4 - B 5) from rfl]
    simp only [Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_sub, Lean.Grind.Ring.intCast_mul, c1, c3, c9]; grind
/-- ν vanishes at no other challenge. -/
theorem nu_ne {x d} {L : List (Nat × Nat × Sig.NP Int)} (hL : L.length % 2 = 0 ∧ L.length ≤ 6) {g : Nat} (hg : g < L.length)
    (h : selected x d L ≠ some g) : 1 + nuOf (L.map (bitOf x d)) g ≠ 0 := by
  intro z
  let B : Nat → Int := fun i => if i < L.length ∧ Accepts x d (L.getD i (0, 0, 0)) then 1 else 0
  have hb : ∀ i, i < 6 → (L.map (bitOf x d)).getD i 0 = (B i : FP) := fun i _ => by
    by_cases c : i < L.length
    · rw [bit_getD c]
      unfold bitOf
      by_cases p : Accepts x d (L.getD i (0, 0, 0))
      · simp only [B]; rw [if_pos p, if_pos ⟨c, p⟩]; exact cast_one.symm
      · simp only [B]; rw [if_neg p, if_neg fun y => p y.2]; exact cast_zero.symm
    · simp only [B]
      rw [if_neg fun y => c y.1, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_map]; omega)]
      exact cast_zero.symm
  have one : ∀ i, i < L.length → (Accepts x d (L.getD i (0, 0, 0)) ↔ B i = 1) := fun i c => by
    simp only [B]
    by_cases p : Accepts x d (L.getD i (0, 0, 0))
    · rw [if_pos ⟨c, p⟩]; exact ⟨fun _ => rfl, fun _ => p⟩
    · rw [if_neg fun y => p y.2]; exact ⟨fun y => absurd y p, fun y => by omega⟩
  have bit : ∀ i, B i = 0 ∨ B i = 1 := fun i => by simp only [B]; split <;> simp
  rw [nu_cast _ B hb (by omega)] at z
  have b0 := bit 0; have b1 := bit 1; have b2 := bit 2; have b3 := bit 3; have b4 := bit (2 * (g / 2)); have b5 := bit (2 * (g / 2) + 1)
  have z := cast_ne (by split <;> split <;> split <;> omega) (by split <;> split <;> split <;> omega) z
  apply h
  unfold selected
  refine List.find?_range_eq_some.2 ⟨_root_.decide_eq_true ?_, List.mem_range.2 hg, fun j hj => ?_⟩
  · rw [one g hg, one _ (by omega)]
    by_cases c : g % 2 = 0
    · rw [show g + 1 - 2 * (g % 2) = 2 * (g / 2) + 1 by omega]
      have e : B g = B (2 * (g / 2)) := by rw [show 2 * (g / 2) = g by omega]
      rw [if_pos c] at z
      split at z <;> split at z <;> omega
    · rw [show g + 1 - 2 * (g % 2) = 2 * (g / 2) by omega]
      have e : B g = B (2 * (g / 2) + 1) := by rw [show 2 * (g / 2) + 1 = g by omega]
      rw [if_neg c] at z
      split at z <;> split at z <;> omega
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    rw [one j (by omega), one _ (by omega)]
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    have hg' : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := by omega
    have b4' := bit 4; have b5' := bit 5
    rcases hj' with rfl | rfl | rfl | rfl | rfl <;> rcases hg' with rfl | rfl | rfl | rfl | rfl <;>
      first | omega | (simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceEqDiff,
        if_true, if_false, Nat.le_refl, Nat.one_ne_zero, Nat.zero_add, Nat.mul_zero, Nat.zero_mod, Nat.sub_zero, Nat.mul_one] at z ⊢; omega)
/-- The sum of the terms of a challenge: the mask times ν, and the key. -/
theorem chalIx_total (E : Env) {G f} (g : Grp G f) (hm : G.length ≤ 128) {o key : Place → Sec} {a : Sec} {I : List Nat} (hp : phNo I < 32)
    (fit : FitS f G (fun i => lowOf (o i)) (lowOf a)) (pads : ∀ e, e < 7680 → lsum G (fun i => (o i).p (pv + 8192 * phNo I + e)) = 0)
    {L : List (Nat × FP)} (hL : ∀ z ∈ L, z.1 < 200) {i : Place} (hi : i ∈ G) {u e : Nat} (hu : u < 6) (he : e < 10) :
    lsum G (fun l => (form E (o l) (key l) (.gate I (lag ptP G l 0) (G.idxOf l) G.length L)).p.getD (60 * G.idxOf i + 10 * u + e) 0) =
      a.p (xb + 8192 * phNo I + 10 + (60 * G.idxOf i + 10 * u + e)) * (1 + nuOf (L.map (bShare (lowOf a))) u) + (keyOf (o i) (phNo I) u).getD e 0 := by
  have ix : G.idxOf i < G.length := List.idxOf_lt_length_iff.2 hi
  generalize hn : 60 * G.idxOf i + 10 * u + e = n
  have n1 : n < 60 * G.length := by omega
  have n2 : n % 60 / 10 = u := by omega
  have n3 : n / 60 = G.idxOf i := by omega
  have n4 : n % 60 = 10 * u + e := by omega
  have nx : xb + 8192 * phNo I + 10 + n < 673664 := by unfold xb; omega
  have bs : ∀ l, L.map (bShare (o l)) = L.map (bShare (lowOf (o l))) := fun l => List.map_congr_left fun z hz => by
    have := hL z hz
    unfold bShare
    exact Sig.sumTo_congr fun j hj => by rw [lowOf_p (by unfold E2E.side base; omega)]
  have term : ∀ l ∈ G, (form E (o l) (key l) (.gate I (lag ptP G l 0) (G.idxOf l) G.length L)).p.getD n 0 =
      (MM.Share.wt ptP G l * ((lowOf (o l)).p (xb + 8192 * phNo I + 10 + n) * (1 + nuOf (L.map (bShare (lowOf (o l)))) u)) +
        (o l).p (pv + 8192 * phNo I + n)) + if l = i then (o l).p (pv + 8192 * phNo I + 7680 + 10 * u + e) else 0 := fun l hl => by
    simp only [form]
    rw [tab_getD, if_pos n1, n2, n3, n4, bs l, lowOf_p nx, ← Nat.add_assoc]
    have : (G.idxOf i = G.idxOf l) ↔ l = i := ⟨fun h => by
      rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hl), ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hi)]
      simp only [h], fun h => by rw [h]⟩
    simp only [this]; rfl
  have F := (fit.1 (xb + 8192 * phNo I + 10 + n)).mul (nuOf_fit' fit L u)
  rw [MM.lsum_congr term, MM.lsum_add, MM.lsum_add, MM.Share.wt_fit g.dp F (by have := g.len; omega), pads n (by omega),
    MM.lsum_single g.nodup hi fun b _ hb => if_neg hb, if_pos rfl, lowOf_p nx, keyOf, tab_getD, if_pos he]
  grind
end
end Threshold.Moulin.Hon
