import Refine.RimeWider.Proof.Keygen.Lengths
import Common.Tools.RingSlots
/-! # Sums over parties: masks cancel, and each piece has one dealer -/
noncomputable section
namespace Refine.RimeWider.Imaging
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

/-- The sign with which party i adds the mask that it shares with j. -/
def sign (i j : ℕ) : ℤ := if i < j then 1 else -1
theorem masks_cancel {M : Type} [AddCommGroup M] {l : List ℕ} (hl : l.Nodup) (f : ℕ → ℕ → M)
    (h : ∀ i ∈ l, ∀ j ∈ l, j ≠ i → f i j = f j i) : (l.map fun i => ((l.erase i).map fun j => sign i j • f i j).sum).sum = 0 := by
  have e (i : ℕ) : ((l.erase i).map fun j => sign i j • f i j).sum = ∑ j ∈ l.toFinset, if j = i then 0 else sign i j • f i j := by
    rw [← List.sum_toFinset _ (hl.erase i), Finset.sum_ite, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
    simp [hl.mem_erase_iff, and_comm]
  rw [← List.sum_toFinset _ hl, Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => x.swap) (fun x hx => ?_) (fun x _ c k => c ?_) (fun x hx => ?_) fun _ _ => rfl
  · have ⟨a, b⟩ := Finset.mem_product.1 hx
    simp only [Prod.fst_swap, Prod.snd_swap]
    by_cases c : x.2 = x.1
    · simp [c]
    · rw [if_neg c, if_neg (Ne.symm c), h _ (List.mem_toFinset.1 a) _ (List.mem_toFinset.1 b) c, ← add_smul]
      have : sign x.1 x.2 + sign x.2 x.1 = 0 := by unfold sign; split_ifs <;> omega
      rw [this, zero_smul]
  · rw [if_pos (show x.2 = x.1 from congrArg Prod.fst k)]
  · have ⟨a, b⟩ := Finset.mem_product.1 hx
    exact Finset.mem_product.2 ⟨b, a⟩
theorem parties_nodup (ρ : Row) : ρ.parties.Nodup := List.nodup_range'
/-- The sums of the pieces that the parties deal add up to the sum of all pieces. -/
theorem dealt_total {φ : Fns} {ρ : Row} (hρ : ρ ∈ rows) (hF : Fills φ ρ) (p : ℕ → Pair) :
    (ρ.parties.map fun i => (((ρ.held φ i).filter (ρ.Deals φ i)).map p).sum).sum = ρ.total φ p := by
  have e (i : ℕ) : (((ρ.held φ i).filter (ρ.Deals φ i)).map p).sum =
      ∑ m ∈ Finset.range (ρ.holders φ).length, if ρ.Deals φ i m then p m else 0 := by
    rw [← List.sum_toFinset _ ((held_nodup i).filter _), ← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun m => ?_) fun _ _ => rfl
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨(mem_holding.1 h.1).1, h.2⟩, fun h => ⟨h.2.held, h.2⟩⟩
  rw [← List.sum_toFinset _ (parties_nodup ρ), Finset.sum_congr rfl fun i _ => e i, Finset.sum_comm, Row.total]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm := Finset.mem_range.1 hm
  have ⟨c, _⟩ := holders_mem hF hρ (U := (ρ.holders φ)[m]!) (by rw [getElem!_pos _ m hm]; exact List.getElem_mem hm)
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (c ▸ (by unfold Row.g; omega : 0 < ρ.g))
  have ⟨d1, _, d3⟩ := dealer_of hF hρ (i := i) (m := m) (mem_holding.2 ⟨hm, Finset.singleton_subset_iff.2 hi⟩)
  simp only [d3, Finset.sum_ite_eq', List.mem_toFinset, if_pos d1]

/-! ## Coefficients -/
theorem coef_add (a b : Pair) (x : ℕ) : coef (a + b) x = coef a x + coef b x := by
  unfold coef; split_ifs <;> simp
theorem coef_sum (l : List ℕ) (f : ℕ → Pair) (x : ℕ) : coef (l.map f).sum x = (l.map fun i => coef (f i) x).sum := by
  induction l with
  | nil => unfold coef; split_ifs <;> simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, coef_add, ih]
theorem image_list (A : Mat) (l : List ℕ) (f : ℕ → Pair) : image A (l.map f).sum = (l.map fun i => image A (f i)).sum := by
  induction l with
  | nil => exact image_zero A
  | cons a l ih => simp only [List.map_cons, List.sum_cons, image_add, ih]
theorem sum_mod (l : List ℕ) (f : ℕ → ℤ) (n : ℕ) :
    (((l.map fun i => (f i % 2 ^ n).toNat).sum % 2 ^ n : ℕ) : ℤ) = (l.map f).sum % 2 ^ n := by
  have p : (0 : ℤ) < 2 ^ n := by positivity
  push_cast
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [Int.add_emod, ih, Int.toNat_of_nonneg (Int.emod_nonneg _ p.ne'), Int.emod_emod_of_dvd _ dvd_rfl, ← Int.add_emod]
/-- A vector less its remainders, over 2^n, is the vector of its quotients, under the image too. -/
theorem image_quotient (A : Mat) (σ : Pair) (n : ℕ) (f : ℕ → ℕ) (h : ∀ x < 2816, (f x : ℤ) = coef σ x % 2 ^ n) :
    (2 ^ n : Fq)⁻¹ • image A σ - (2 ^ n : Fq)⁻¹ • image A (pairOf (f ·)) = image A (onEach (· / 2 ^ n) σ) := by
  have e : σ - pairOf (f ·) = (2 ^ n : ℤ) • onEach (· / 2 ^ n) σ := by
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · have := h x.val (by omega)
      rw [coef, dif_pos x.isLt] at this
      simp only [pairOf, onEach, Prod.fst_sub, Pi.sub_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, this]
      rw [Int.emod_def, sub_sub_cancel]
    · have := h (1280 + x.val) (by omega)
      rw [coef, dif_neg (by omega), dif_pos (by omega)] at this
      simp only [Nat.add_sub_cancel_left, Fin.eta] at this
      simp only [pairOf, onEach, Prod.snd_sub, Pi.sub_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, this]
      rw [Int.emod_def, sub_sub_cancel]
  have two : (2 ^ n : Fq) ≠ 0 := pow_ne_zero _ (by decide)
  rw [← smul_sub, ← image_sub, e]
  simp only [image, Prod.smul_fst, Prod.smul_snd, modq_smul, app_smul, ← smul_add, smul_smul]
  push_cast
  rw [inv_mul_cancel₀ two, one_smul]
end Refine.RimeWider.Imaging
