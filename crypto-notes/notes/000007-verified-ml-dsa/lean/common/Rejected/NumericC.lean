import Rejected.NumericG
import Rejected.NumericA
import Rejected.NumericChord
import Rejected.GroupsB
open Finset Real
namespace Rejected
namespace Numeric

/-- acc plus the sum of length times f(start) over blocks of relative length 1 / D up to (q - 1)/2. -/
def blocksD (f : ℕ → ℕ) (D : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, X, acc => acc + (4190209 - X) * f X
  | n + 1, X, acc => force (X + X / D + 1) fun Y =>
      if Y ≤ 4190208 then force (acc + (Y - X) * f X) fun acc' => blocksD f D n Y acc'
      else acc + (4190209 - X) * f X

theorem blocksD_le (G : ℕ → ℝ) (f : ℕ → ℕ) (D : ℕ) (hG : ∀ X t, 1 ≤ X → X ≤ t → t ≤ 4190208 → G t ≤ f X) :
    ∀ n X acc, 1 ≤ X → X ≤ 4190209 → acc + ∑ t ∈ Ico X 4190209, G t ≤ (blocksD f D n X acc : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro X acc h1 h2
    have := block_le G (f X) X 4190209 (fun t a b => hG X t h1 a (by omega))
    unfold blocksD; rw [Nat.cast_add, Nat.cast_mul]; linarith
  | succ n ih =>
    intro X acc h1 h2
    unfold blocksD
    rw [force_eq]
    generalize X / D = z
    split_ifs with hY
    · rw [force_eq]
      have h3 := ih (X + z + 1) (acc + (X + z + 1 - X) * f X) (by omega) (by omega)
      have h4 := block_le G (f X) X (X + z + 1) (fun t a b => hG X t h1 a (by omega))
      have h5 := Finset.sum_Ico_consecutive G (show X ≤ X + z + 1 by omega) (show X + z + 1 ≤ 4190209 by omega)
      rw [Nat.cast_add, Nat.cast_mul] at h3
      linarith
    · have := block_le G (f X) X 4190209 (fun t a b => hG X t h1 a (by omega))
      rw [Nat.cast_add, Nat.cast_mul]; linarith

/-- An upper bound on 2^64 times the sum of w_a(x)^(e+1) over Z_q. -/
def sigmaD (u : ℕ → ℕ) (D e : ℕ) : ℕ :=
  2 ^ 64 + 2 * blocksD (fun X => u X ^ (e + 1) / (2 ^ 64) ^ e + 1) D (10 * D + 100) 1 0

theorem sigmaD_le {a : ℝ} (ha : 0 < a) {u : ℕ → ℕ} (hu : Ub a u) (D e : ℕ) :
    ∑ x : Zq, w a x ^ (e + 1) ≤ (sigmaD u D e : ℝ) / 2 ^ 64 := by
  have hE : (0 : ℝ) < 2 ^ 64 := by positivity
  have h1 := sum_zmod_le (n := q) (fun t => w a (t : Zq) ^ (e + 1)) (fun t => pow_nonneg (w_nonneg ha _) _)
  simp only [w_natAbs] at h1
  have h2 : q / 2 + 1 = 4190209 := by rw [q_val]
  rw [h2, Nat.cast_zero, w_zero, one_pow] at h1
  have h3 := blocksD_le (fun t => w a (t : Zq) ^ (e + 1) * 2 ^ 64)
    (fun X => u X ^ (e + 1) / (2 ^ 64) ^ e + 1) D (by
      intro X t a' b c
      have h4 := hu X (t : Zq) a' (by rw [size_natCast t c]; exact_mod_cast b)
      have h5 := pow_le_pow_left₀ (w_nonneg ha _) h4 (e + 1)
      refine le_trans ?_ (ceil_div _ _ (by positivity))
      refine le_trans (mul_le_mul_of_nonneg_right h5 hE.le) (le_of_eq ?_)
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, div_pow, pow_succ ((2 : ℝ) ^ 64) e]
      generalize (2 : ℝ) ^ 64 = E at hE
      field_simp) (10 * D + 100) 1 0 le_rfl (by omega)
  rw [← Finset.sum_mul, Nat.cast_zero, zero_add] at h3
  rw [le_div_iff₀ hE]
  unfold sigmaD
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have := mul_le_mul_of_nonneg_right h1 hE.le
  nlinarith

/-- Sets the bits n - 1, ..., 0 in turn as long as f stays below c. -/
def search (f : ℕ → ℕ) (c : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => force (acc + 2 ^ n) fun x => if f x < c then search f c n x else search f c n acc

theorem search_ok (f : ℕ → ℕ) (c : ℕ) : ∀ n acc, f acc < c → f (search f c n acc) < c := by
  intro n
  induction n with
  | zero => intro acc h; exact h
  | succ n ih =>
    intro acc h
    unfold search
    rw [force_eq]
    split_ifs with h1
    · exact ih _ h1
    · exact ih _ h

/-- A B with (2^e B²)^(2^e) < q^(2(2^e - r)). -/
def sB (e r : ℕ) : ℕ := search (fun B => (2 ^ e * B ^ 2) ^ 2 ^ e) (8380417 ^ (2 * (2 ^ e - r))) 23 0

theorem sB_ok (e r : ℕ) : (2 ^ e * sB e r ^ 2) ^ 2 ^ e < q ^ (2 * (2 ^ e - r)) := by
  rw [q_val]
  apply search_ok (fun B => (2 ^ e * B ^ 2) ^ 2 ^ e)
  rw [Nat.zero_pow (by omega), Nat.mul_zero, Nat.zero_pow (Nat.two_pow_pos e)]
  exact Nat.pow_pos (by omega)

def packN (u : ℕ → ℕ) (r : ℕ) : ℕ :=
  force (sB 8 r / 2) fun h =>
    up (2 ^ 64 + 2 * total (fun j => u ((2 * h + 1) * j - h)) ((4190208 + h) / (2 * h + 1)) 0) 256

theorem packN_le {a : ℝ} (ha : 0 < a) {u : ℕ → ℕ} (hu : Ub a u) (T : Finset (Fin 256)) :
    Ssum a T ≤ (packN u T.card : ℝ) / 2 ^ 1024 := by
  have hE : (0 : ℝ) < 2 ^ 64 := by positivity
  unfold packN
  rw [force_eq]
  refine le_trans ?_ (up_le _ _)
  have hsep : (256 * (2 * (sB 8 T.card / 2)) ^ 2) ^ 256 < q ^ (2 * (256 - T.card)) := by
    refine lt_of_le_of_lt ?_ (sB_ok 8 T.card)
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_div_le _ _) 2)) 256
  generalize sB 8 T.card / 2 = h at hsep ⊢
  have hJ : (q - 1) / 2 + h < (2 * h + 1) * ((4190208 + h) / (2 * h + 1) + 1) := by
    have h1 := Nat.div_add_mod (4190208 + h) (2 * h + 1)
    have h2 := Nat.mod_lt (4190208 + h) (show 0 < 2 * h + 1 by omega)
    have h3 : (q - 1) / 2 = 4190208 := by rw [q_val]
    rw [h3, Nat.mul_add]; omega
  have := packingN ha T h _ (fun j => (u ((2 * h + 1) * j - h) : ℝ) / 2 ^ 64) hsep hJ
    (fun j => by positivity) (fun j x hj hx => by
      have h1 : 2 * h + 1 ≤ (2 * h + 1) * j := Nat.le_mul_of_pos_right _ hj
      apply hu _ _ (by omega)
      rw [Nat.cast_sub (by omega)]; push_cast; exact hx)
  refine le_trans this (le_of_eq ?_)
  rw [total_eq, ← Finset.sum_div]
  congr 1
  rw [Nat.zero_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum]
  generalize (2 : ℝ) ^ 64 = E at hE
  field_simp

/-- An X with X^(2^e) < q^(2(2^e - r)). -/
def sX (e r : ℕ) : ℕ := search (fun X => X ^ 2 ^ e) (8380417 ^ (2 * (2 ^ e - r))) 46 0

theorem sX_ok (e r : ℕ) : sX e r ^ 2 ^ e < q ^ (2 * (2 ^ e - r)) := by
  rw [q_val]
  apply search_ok (fun X => X ^ 2 ^ e)
  rw [Nat.zero_pow (Nat.two_pow_pos e)]
  exact Nat.pow_pos (by omega)

/-- 2^64 times a bound on the weight of a nonzero group of 2^e coefficients with r classes. -/
def om (an ad e r : ℕ) : ℕ :=
  force (sX e r) fun X => force (min 4190208 (search (fun y => y ^ 2) X 23 0)) fun Y => force (lin an ad Y) fun C =>
  force (X * 2 ^ 20 - (2 ^ e - 1) * C ^ 2) fun G =>
  force (max (ub2 an ad (Y + 1)) (search (fun x => x ^ 2 * G) (2 ^ 128 * C ^ 2) 65 0 + 1)) fun V =>
    if (2 ^ e - 1) * C ^ 2 ≤ X * 2 ^ 20 ∧ 2 ^ 128 * C ^ 2 ≤ V ^ 2 * G ∧ V ≤ 2 ^ 64 then V else 2 ^ 64

theorem om_ok (an ad : ℕ) (han : 0 < an) (had : 0 < ad) (e r : ℕ) :
    GB ((an : ℝ) / ad) (2 ^ e) (sX e r) ((om an ad e r : ℝ) / 2 ^ 64) := by
  have ha : (0 : ℝ) < (an : ℝ) / ad := div_pos (by exact_mod_cast han) (by exact_mod_cast had)
  have hE : (0 : ℝ) < 2 ^ 64 := by positivity
  unfold om
  simp only [force_eq]
  generalize sX e r = X
  have hY : min 4190208 (search (fun y => y ^ 2) X 23 0) ≤ 4190208 := Nat.min_le_left _ _
  generalize min 4190208 (search (fun y => y ^ 2) X 23 0) = Y at hY ⊢
  have hl := lin_ok an ad Y han had hY
  have hC : 0 < lin an ad Y := Nat.succ_pos _
  generalize lin an ad Y = C at hl hC ⊢
  have hV := Nat.le_max_left (ub2 an ad (Y + 1))
    (search (fun x => x ^ 2 * (X * 2 ^ 20 - (2 ^ e - 1) * C ^ 2)) (2 ^ 128 * C ^ 2) 65 0 + 1)
  generalize max (ub2 an ad (Y + 1))
    (search (fun x => x ^ 2 * (X * 2 ^ 20 - (2 ^ e - 1) * C ^ 2)) (2 ^ 128 * C ^ 2) 65 0 + 1) = V at hV ⊢
  split_ifs with h
  · obtain ⟨h1, h2, _⟩ := h
    have hC' : (0 : ℝ) < C := by exact_mod_cast hC
    refine gb ha _ X Y ((C : ℝ) / 1024) _ (by positivity) (by positivity) hl (fun x hx => ?_) ?_
    · refine le_trans (ub2_ok an ad han had (Y + 1) x (by omega) (by push_cast; exact hx)) ?_
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 hV) hE.le
    · have h3 := (Nat.cast_le (α := ℝ)).2 h2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (Nat.one_le_two_pow)] at h3
      generalize ((2 ^ e : ℕ) : ℝ) = m at h3 ⊢
      push_cast at h3
      have e1 : ((V : ℝ) / 2 ^ 64) ^ 2 * (X - (m - 1) * ((C : ℝ) / 1024) ^ 2)
          = (V : ℝ) ^ 2 * (X * 1048576 - (m - 1) * C ^ 2) / (340282366920938463463374607431768211456 * 1048576) := by
        field_simp; ring
      rw [e1, le_div_iff₀ (by norm_num)]
      refine le_trans (le_of_eq ?_) h3
      ring
  · rw [Nat.cast_pow, Nat.cast_ofNat, div_self hE.ne']; exact gb_one ha _ _

/-- The sum in place of the maximum of the cases of groups3. -/
def grp (an ad e1 e r : ℕ) : ℕ :=
  2 ^ 1024 + 8380417 ^ r * total (fun r' => if r' = 1 then up (om an ad e1 1) (2 ^ (8 - e1) / r)
    else up (om an ad e r') (2 ^ (8 - e) / (r / r'))) r 0

theorem grp_le (an ad : ℕ) (han : 0 < an) (had : 0 < ad) (e1 e : ℕ) (he1 : e1 ≤ e) (he : e ≤ 8)
    (T : Finset (Fin 256)) (hT : T.Nonempty) :
    Ssum ((an : ℝ) / ad) T ≤ (grp an ad e1 e T.card : ℝ) / 2 ^ 1024 := by
  have ha : (0 : ℝ) < (an : ℝ) / ad := div_pos (by exact_mod_cast han) (by exact_mod_cast had)
  have hK : (0 : ℝ) < 2 ^ 1024 := by positivity
  have hr : 1 ≤ T.card := Finset.card_pos.2 hT
  unfold grp
  rw [total_eq, Nat.zero_add]
  generalize hF : (fun r' => if r' = 1 then up (om an ad e1 1) (2 ^ (8 - e1) / T.card)
    else up (om an ad e r') (2 ^ (8 - e) / (T.card / r'))) = F
  have hle : ∀ r', 1 ≤ r' → r' ≤ T.card → (F r' : ℝ) / 2 ^ 1024 ≤ ((∑ j ∈ Icc 1 T.card, F j : ℕ) : ℝ) / 2 ^ 1024 :=
    fun r' h1 h2 => div_le_div_of_nonneg_right (Nat.cast_le.2
      (Finset.single_le_sum (f := F) (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.2 ⟨h1, h2⟩))) hK.le
  have := groups3 ha e1 e he1 he T hT (sX e1 1) ((om an ad e1 1 : ℝ) / 2 ^ 64) (sX e)
    (fun r' => (om an ad e r' : ℝ) / 2 ^ 64)
    (((∑ j ∈ Icc 1 T.card, F j : ℕ) : ℝ) / 2 ^ 1024) (sX_ok e1 1) (by positivity) (om_ok an ad han had e1 1)
    (le_trans (up_le _ _) (by have := hle 1 le_rfl hr; rw [← hF] at this ⊢; simpa using this))
    (fun r' h2 h3 => ⟨sX_ok e r', by positivity, om_ok an ad han had e r',
      le_trans (up_le _ _) (by
        have := hle r' (by omega) h3
        have e2 : F r' = up (om an ad e r') (2 ^ (8 - e) / (T.card / r')) := by
          rw [← hF]; exact if_neg (by omega)
        rwa [e2] at this)⟩)
  refine le_trans this (le_of_eq ?_)
  have hq : ((q : ℕ) : ℝ) = 8380417 := by rw [q_val]; norm_num
  rw [hq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, add_div,
    div_self hK.ne', mul_div_assoc]

end Numeric
end Rejected
