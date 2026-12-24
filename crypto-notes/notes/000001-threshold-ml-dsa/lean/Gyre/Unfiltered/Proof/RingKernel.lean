import Gyre.Unfiltered.Proof.Plan
import Gyre.Unfiltered.Proof.RingEval
open Common Common.Regularity.Ring

noncomputable section
namespace Gyre.Unfiltered
open Classical Finset
open scoped ENNReal

namespace Ring

section Place
variable {F : Type} [Field F]

def rows (w : Fin 5 → F) : (Fin 6 → Fin 5 → F) →+ (Fin 5 → F) where
  toFun M r := ∑ j, M r.castSucc j * w j
  map_zero' := by funext r; simp
  map_add' M M' := by funext r; simp only [Pi.add_apply, add_mul, sum_add_distrib]

theorem rows_apply (w : Fin 5 → F) (M : Fin 6 → Fin 5 → F) (r : Fin 5) :
    rows w M r = ∑ j, M r.castSucc j * w j := rfl

theorem rows_surjective {w : Fin 5 → F} (hw : w ≠ 0) : Function.Surjective (rows w) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
  have hj : w j ≠ 0 := hj
  intro y
  refine ⟨fun r => Pi.single j (nth y r / w j), funext fun r => ?_⟩
  show ∑ i, (Pi.single j (nth y r.castSucc / w j) : Fin 5 → F) i * w i = y r
  rw [sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_mul]) (by simp), Pi.single_eq_same,
    div_mul_cancel₀ _ hj]
  simp [nth]
end Place

section Count
variable {X W : Type} [AddCommGroup X] [AddCommGroup W]

theorem card_ker_mul {f : X →+ W} (hf : Function.Surjective f) :
    Nat.card {x // f x = 0} * Nat.card W = Nat.card X := by
  have h := AddSubgroup.card_mul_index f.ker
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective f hf, AddSubgroup.card_top] at h
  exact h

theorem sum_card_ker [Fintype X] [Fintype W] (f : W → X →+ W) (hf : ∀ w, w ≠ 0 → Function.Surjective (f w)) :
    ∑ x, Nat.card {w // f w x = 0} ≤ 2 * Nat.card X := by
  have swap : ∑ x, Nat.card {w // f w x = 0} = ∑ w, Nat.card {x // f w x = 0} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
    exact sum_comm
  have hW : 0 < Nat.card W := Nat.card_pos
  have rest : ∑ w ∈ univ.erase 0, Nat.card {x // f w x = 0} ≤ Nat.card X := by
    refine Nat.le_of_mul_le_mul_right ?_ hW
    rw [sum_mul, sum_congr rfl fun w hw => card_ker_mul (hf w (ne_of_mem_erase hw)), sum_const, smul_eq_mul,
      mul_comm (Nat.card X), Nat.card_eq_fintype_card (α := W)]
    exact Nat.mul_le_mul_right _ (card_le_univ _)
  rw [swap, ← add_sum_erase _ _ (mem_univ (0 : W)), two_mul]
  exact add_le_add (Finite.card_subtype_le _) rest
end Count

theorem sum_card_pi {X W : Type} [Fintype X] {m b : ℕ} [Fintype (Fin m → X)] (p : X → W → Prop)
    (h : ∑ x, Nat.card {w // p x w} ≤ b * Nat.card X) :
    ∑ B : Fin m → X, Nat.card {w : Fin m → W // ∀ i, p (B i) (w i)} ≤ b ^ m * Nat.card (Fin m → X) := by
  have h1 : ∀ B : Fin m → X, Nat.card {w : Fin m → W // ∀ i, p (B i) (w i)} = ∏ i, Nat.card {w // p (B i) w} :=
    fun B => by rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := fun i w => p (B i) w)), Nat.card_pi]
  have h2 := Fintype.sum_pow (fun x => Nat.card {w // p x w}) m
  have h3 : ∑ B : Fin m → X, ∏ i, Nat.card {w // p (B i) w} = (∑ x, Nat.card {w // p x w}) ^ m := by
    rw [h2]; congr!
  rw [sum_congr rfl fun B _ => h1 B, h3, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin,
    ← mul_pow]
  exact Nat.pow_le_pow_left h m

theorem mean_le {X : Type} [Fintype X] [Nonempty X] (f : X → ℕ) {b : ℕ} (h : ∑ x, f x ≤ b * Nat.card X) :
    ∑' x, PMF.uniformOfFintype X x * (f x : ℝ≥0∞) ≤ b := by
  have h0 : (Fintype.card X : ℝ≥0∞) ≠ 0 := by simp
  simp only [tsum_fintype, PMF.uniformOfFintype_apply, ← mul_sum]
  rw [← Nat.cast_sum, Nat.card_eq_fintype_card] at *
  calc (Fintype.card X : ℝ≥0∞)⁻¹ * ((∑ x, f x : ℕ) : ℝ≥0∞)
      ≤ (Fintype.card X : ℝ≥0∞)⁻¹ * ((b * Fintype.card X : ℕ) : ℝ≥0∞) := by gcongr
    _ = b := by
      rw [Nat.cast_mul, mul_comm, mul_assoc, ENNReal.mul_inv_cancel h0 (by simp), mul_one]

theorem sum_le_of_equiv {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : X → ℕ) (g : Y → ℕ) {b : ℕ}
    (hfg : ∀ x, f x = g (e x)) (h : ∑ y, g y ≤ b * Nat.card Y) : ∑ x, f x ≤ b * Nat.card X := by
  rw [Fintype.sum_equiv e f g hfg, Nat.card_congr e]
  exact h

theorem mean_kernel {X V F : Type} [Fintype X] [Nonempty X] [Field F] [Fintype F] {m : ℕ}
    (e : X ≃ (Fin m → Fin 6 → Fin 5 → F)) (e' : V ≃ (Fin m → Fin 5 → F)) (p : X → V → Prop)
    (h : ∀ x v, p x v ↔ ∀ i, rows (e' v i) (e x i) = 0) :
    ∑' x, PMF.uniformOfFintype X x * (Nat.card {v // p x v} : ℝ≥0∞) ≤ 2 ^ m := by
  have h0 := sum_card_ker (X := Fin 6 → Fin 5 → F) (W := Fin 5 → F) rows fun _ hw => rows_surjective hw
  have h1 := sum_card_pi (m := m) (fun (M : Fin 6 → Fin 5 → F) (w : Fin 5 → F) => rows w M = 0) h0
  have h' := mean_le (fun x => Nat.card {v // p x v}) (b := 2 ^ m)
    (sum_le_of_equiv e _ (fun B => Nat.card {w : Fin m → Fin 5 → F // ∀ i, rows (w i) (B i) = 0})
      (fun x => Nat.card_congr (e'.subtypeEquiv (h x))) h1)
  rwa [Nat.cast_pow, Nat.cast_ofNat] at h'

def matE : Mat ≃ (Fin 256 → Fin 6 → Fin 5 → Fq) where
  toFun A i r j := evE (A r j) i
  invFun B r j := evE.symm fun i => B i r j
  left_inv A := by funext r j; exact evE.symm_apply_apply (A r j)
  right_inv B := by funext i r j; exact congrFun (evE.apply_symm_apply fun i => B i r j) i

def vecE {n : ℕ} : Vec n Fq ≃ (Fin 256 → Fin n → Fq) where
  toFun v i j := evE (elt v j) i
  invFun w c := evE.symm (fun i => w i c.divNat) c.modNat
  left_inv v := by
    funext c
    have := congrFun (evE.symm_apply_apply (elt v c.divNat)) c.modNat
    simpa only [elt, pair_div_mod] using this
  right_inv w := by
    funext i j
    have : elt (fun c : Fin (n * 256) => evE.symm (fun i => w i c.divNat) c.modNat) j = evE.symm fun i => w i j := by
      funext e; simp only [elt, divNat_pair, modNat_pair]
    simp only [this, Equiv.apply_symm_apply]

theorem matE_apply (A : Mat) (i : Fin 256) (r : Fin 6) (j : Fin 5) : matE A i r j = ev (rt i) (A r j) :=
  evE_apply (A r j) i
theorem vecE_apply {n : ℕ} (v : Vec n Fq) (i : Fin 256) (j : Fin n) : vecE v i j = ev (rt i) (elt v j) :=
  evE_apply (elt v j) i

theorem five_rows (u : Vec 6 Fq) :
    (∀ k : Fin (6 * 256), k.val < 1280 → u k = 0) ↔ ∀ r : Fin 5, elt u r.castSucc = 0 := by
  constructor
  · intro h r
    funext e
    refine h _ ?_
    have := r.isLt
    have := e.isLt
    simp only [finProdFinEquiv_apply_val, Fin.val_castSucc]
    omega
  · intro h k hk
    have hr : k.val / 256 < 5 := by omega
    have := congrFun (h ⟨k.val / 256, hr⟩) k.modNat
    rwa [show (⟨k.val / 256, hr⟩ : Fin 5).castSucc = k.divNat from rfl, elt, pair_div_mod] at this

theorem kernel_iff (A : Mat) (v : Vec 5 Fq) :
    (∀ k : Fin (6 * 256), k.val < 1280 → A.app v k = 0) ↔ ∀ i, rows (vecE v i) (matE A i) = 0 := by
  rw [five_rows]
  simp only [eq_zero_iff_ev, ev_elt_app (rt_pow _)]
  rw [forall_comm]
  refine forall_congr' fun i => ?_
  rw [funext_iff]
  simp only [rows_apply, matE_apply, vecE_apply, Pi.zero_apply]

end Ring

open Gyre.Unfiltered.Ring

theorem appScale : AppScale := app_scale

theorem kernelMean : KernelMean :=
  mean_kernel matE vecE (fun A v => ∀ k : Fin (6 * 256), k.val < 1280 → A.app v k = 0) kernel_iff

end Gyre.Unfiltered
