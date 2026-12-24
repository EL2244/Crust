import MoulinTracked.Proof.Lines35.SharpZd

open Finset
open scoped BigOperators Classical

namespace MoulinTracked.Proof.Lines35.Sharp

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names MoulinTracked.Proof.Signs35.Names.Tab

def hf (K : ℕ) (z : ℚ) (i j : ℕ) : ℚ :=
  if i + j = 0 then 1 else if i + j = 2 then ∑ k ∈ range (K - 2), mu i j k * z ^ k else 0
def pp (K : ℕ) (z : ℚ) (s t : Bool) : ℚ := hf K z (nl s t) (2 - nl s t)
def cc (π : Bool → Bool → ℚ) (s t : Bool) : ℚ :=
  max (π true s * π t true * omq true ^ 2) (π false s * π t false * omq false ^ 2)
def nn (π : Bool → Bool → ℚ) : ℕ → Bool → Bool → ℚ
  | 0 => π
  | j + 1 => fun s t => ∑ u, π s u * qq u * nn π j u t
def rr (π : Bool → Bool → ℚ) (l : ℕ) : ℚ := 675840 * 34 ^ (l - 2) * ∑ s, ∑ t, nn π (l - 3) s t * cc π s t * qq s * qq t
def zp (K : ℕ) (z : ℚ) (L : ℕ) : ℚ := rr (pp K z) L / (2 * L) / z ^ K

lemma hf0 (K : ℕ) {z : ℚ} (hz : 0 ≤ z) (i j : ℕ) : 0 ≤ hf K z i j := by
  unfold hf; split_ifs
  exacts [zero_le_one, sum_nonneg fun k _ => mul_nonneg (mu0 _ _ _) (pow_nonneg hz _), le_rfl]

lemma hfOK' (K : ℕ) {z : ℚ} (hz : 0 ≤ z) : HfOK (fun s t => (pp K z s t : ℝ)) (fun i j => (hf K z i j : ℝ)) := by
  have h0 : ∀ i j, (0 : ℝ) ≤ hf K z i j := fun i j => by exact_mod_cast hf0 K hz i j
  have p0 : ∀ s t, (0 : ℝ) ≤ pp K z s t := fun s t => h0 _ _
  have one : ((hf K z 0 0 : ℚ) : ℝ) = 1 := by simp [hf]
  refine ⟨p0, h0, one, fun i j _ => ?_, fun i j _ => ?_⟩
  · by_cases e : i + 1 + j = 2
    · rcases (by omega : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [one, pp, nl]
    · rw [show hf K z (i + 1) j = 0 by rw [hf, if_neg (by omega), if_neg e], Rat.cast_zero]
      have := p0 true true; have := p0 true false; have := h0 (i - 1) j; have := h0 i (j - 1)
      positivity
  · by_cases e : i + (j + 1) = 2
    · rcases (by omega : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [one, pp, nl]
    · rw [show hf K z i (j + 1) = 0 by rw [hf, if_neg (by omega), if_neg e], Rat.cast_zero]
      have := p0 false true; have := p0 false false; have := h0 (i - 1) j; have := h0 i (j - 1)
      positivity

theorem Zd_plain {ρ : ℝ} (hρ : ρ ^ 2 = 24 / 25) {K : ℕ} (hK : K ≤ 52) {z : ℚ} (hz : 0 < z) {L : ℕ} (h4 : 4 ≤ L)
    (h6 : L ≤ 6) : Zd PRO.lines ρ (2 * L) K ≤ zp K z L := by
  have z0 : (0 : ℝ) < z := by exact_mod_cast hz
  have hO := hfOK' K hz.le
  have hP := peel_haf PRO.lines (c := fun s t => (cc (pp K z) s t : ℝ)) hO oL_le (om := fun s => (omq s : ℝ)) oB_le
    fun u s t => by cases u <;> exact_mod_cast (by first | exact le_max_left _ _ | exact le_max_right _ _)
  have p0 : ∀ s t, 0 ≤ pp K z s t := fun s t => hf0 K hz.le _ _
  have c0 : ∀ s t, 0 ≤ cc (pp K z) s t := fun s t =>
    le_max_of_le_left (mul_nonneg (mul_nonneg (p0 _ _) (p0 _ _)) (sq_nonneg _))
  have q0 : ∀ s, 0 ≤ qq s := fun s => by unfold qq; split_ifs <;> norm_num
  have n0 : ∀ j s t, 0 ≤ nn (pp K z) j s t := fun j => by
    induction j with
    | zero => exact p0
    | succ j ih => exact fun s t => sum_nonneg fun u _ => mul_nonneg (mul_nonneg (p0 _ _) (q0 _)) (ih _ _)
  have r0 : ∀ l, (0 : ℝ) ≤ rr (pp K z) l := fun l => by
    have : 0 ≤ rr (pp K z) l := mul_nonneg (by positivity) (sum_nonneg fun s _ => sum_nonneg fun t _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (n0 _ _ _) (c0 s t)) (q0 s)) (q0 t))
    exact_mod_cast this
  rw [zp]
  push_cast
  rw [le_div_iff₀ (pow_pos z0 _)]
  refine (zd_le_pairs (geo8 PRO_good) ρ z0.le K hP.W0 hP.Wn (fun a T hT => ?_) h6).trans
    ((ZW_le (D := PRO.dirs) (by decide) (geo8 PRO_good) hP (R := fun l => (rr (pp K z) l : ℝ))
      (Z := fun L => if L = 0 then 1 else if L < 4 then 0 else (rr (pp K z) L : ℝ) / (2 * L)) (N := 6)
      (fun l h4 hl => ?_) r0 (by simp) (fun L h1 hL => ?_) L h6).trans (by rw [if_neg (by omega), if_neg (by omega)]))
  · have hc := cL_cH T
    rw [hf, if_neg (by omega), if_pos (by omega)]
    push_cast
    rw [sum_mul]
    refine sum_le_sum fun k hk => ?_
    have := mem_range.1 hk
    exact (mul_le_mul_of_nonneg_right (lc_mu hρ a T (by omega) (by omega) (by omega)) (pow_nonneg z0.le k)).trans
      (le_of_eq (by ring))
  · have := Rl_le (Fintype.card (Fin PRO.H)) PRO.dirs (by decide) cs oB
      (fun x => (oL_nonneg _ ⟨0, by decide⟩ x).trans (oL_le _ x)) (fun s t => (pp K z s t : ℝ))
      (fun s t => (cc (pp K z) s t : ℝ)) hO.π0 (fun s t => by exact_mod_cast c0 s t) (fun s => (qq s : ℝ)) hq
      (fun j s t => (nn (pp K z) (j - 1) s t : ℝ)) 4 (fun s t => le_rfl)
      (fun j h1 _ s t => by
        obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        simp only [Nat.add_sub_cancel, nn]; push_cast; exact le_rfl) (l - 2) (by omega) (by omega)
    rw [show l - 2 + 2 = l by omega, show l - 2 - 1 = l - 3 by omega] at this
    refine this.trans (le_of_eq ?_)
    simp only [rr, Fintype.card_fin, show PRO.H = 675840 from rfl, show PRO.dirs = 35 from rfl]
    push_cast; norm_num
  · interval_cases L <;> simp [show Icc 4 5 = ({4, 5} : Finset ℕ) by decide, show Icc 4 6 = ({4, 5, 6} : Finset ℕ) by decide] <;>
      exact le_of_eq (by ring)

end MoulinTracked.Proof.Lines35.Sharp
