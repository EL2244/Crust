import Moulin.Proof.Nonce.TabVec
open Moulin.Proof.Renyi

open Finset

namespace Moulin.Proof.Nonce.Htab
open Moulin.Proof.Renyi.Tab (low)

def Good (W n x : ℕ) (f : ℕ → ℝ) (B : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, x = vsum W n a ∧ ∀ i < n, f i ≤ a i ∧ a i ≤ B

lemma Good.mono {W n x B B' : ℕ} {f f' : ℕ → ℝ} (h : Good W n x f B) (hf : ∀ i < n, f' i ≤ f i)
    (hB : B ≤ B') : Good W n x f' B' := by
  obtain ⟨a, rfl, ha⟩ := h
  exact ⟨a, rfl, fun i hi => ⟨(hf i hi).trans (ha i hi).1, (ha i hi).2.trans hB⟩⟩

lemma cdiv_eq (P x : ℕ) : H.Htab.cdiv P x = (x + (2 ^ P - 1)) / 2 ^ P := by
  unfold H.Htab.cdiv
  rw [Nat.shiftRight_eq_div_pow]
  congr 1
  have : 1 ≤ 2 ^ P := Nat.one_le_two_pow
  omega

lemma cdiv_ge_real (P x : ℕ) : (x : ℝ) / 2 ^ P ≤ (H.Htab.cdiv P x : ℝ) := by
  rw [div_le_iff₀ (by positivity), cdiv_eq]
  have h := Nat.lt_div_mul_add (a := x + (2 ^ P - 1)) (show 0 < 2 ^ P by positivity)
  have h1 : 1 ≤ 2 ^ P := Nat.one_le_two_pow
  have : x ≤ (x + (2 ^ P - 1)) / 2 ^ P * 2 ^ P := by
    generalize (x + (2 ^ P - 1)) / 2 ^ P * 2 ^ P = Y at h ⊢
    generalize 2 ^ P = R at h h1 ⊢
    omega
  exact_mod_cast this

lemma cdiv_mono (P : ℕ) {x y : ℕ} (h : x ≤ y) :
    H.Htab.cdiv P x ≤ H.Htab.cdiv P y := by
  rw [cdiv_eq, cdiv_eq]; exact Nat.div_le_div_right (by omega)

lemma cdiv_zero (P : ℕ) : H.Htab.cdiv P 0 = 0 := by
  rw [cdiv_eq, zero_add]; exact Nat.div_eq_of_lt (Nat.sub_lt (by positivity) one_pos)

lemma room {P W x : ℕ} (hPW : P ≤ W) (h : H.Htab.cdiv P x < 2 ^ (W - P)) :
    x + (2 ^ P - 1) < 2 ^ W := by
  rw [cdiv_eq, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hPW] at h
  exact h

lemma lo_fits {W P n : ℕ} (hPW : P ≤ W) : Fits W n (fun _ => 2 ^ P - 1) := fun _ _ =>
  lt_of_lt_of_le (Nat.sub_lt (by positivity) one_pos) (Nat.pow_le_pow_right (by norm_num) hPW)

theorem vmul_eq {W P n c : ℕ} {a : ℕ → ℕ} (hW : 0 < W) (hPW : P ≤ W)
    (h : ∀ i < n, a i * c + (2 ^ P - 1) < 2 ^ W) :
    vmul P (vsum W n (fun _ => 2 ^ P - 1)) c (vsum W n a) =
      vsum W n (fun i => H.Htab.cdiv P (a i * c)) := by
  unfold vmul
  simp only []
  rw [vsum_mul, vsum_add, vsum_and hW h (lo_fits hPW)]
  rw [vsum_sub (fun i _ => by simp only [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_le _ _)]
  rw [vsum_shiftRight (fun i _ => by simp only [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.dvd_sub_mod _)]
  refine vsum_congr fun i _ => ?_
  simp only [Nat.and_two_pow_sub_one_eq_mod]
  rw [cdiv_eq]
  have h1 := Nat.div_add_mod (a i * c + (2 ^ P - 1)) (2 ^ P)
  have h2 : a i * c + (2 ^ P - 1) - (a i * c + (2 ^ P - 1)) % 2 ^ P =
      2 ^ P * ((a i * c + (2 ^ P - 1)) / 2 ^ P) := by omega
  rw [h2, Nat.mul_div_cancel_left _ (by positivity)]

theorem cmul_eq {W P n n' c : ℕ} {a : ℕ → ℕ} (p : ℕ → Prop) [DecidablePred p] (hW : 0 < W)
    (hPW : P ≤ W) (hn : n ≤ n') (ha : Fits W n a) (h : ∀ i < n, p i → a i * c + (2 ^ P - 1) < 2 ^ W) :
    cmul P (vsum W n (fun _ => 2 ^ P - 1)) (vsum W n' (fun i => if p i then 2 ^ W - 1 else 0)) c
      (vsum W n a) = vsum W n (fun i => if p i then H.Htab.cdiv P (a i * c) else a i) := by
  have hm : Fits W n' (fun i => if p i then 2 ^ W - 1 else 0) := fun i _ => by
    dsimp only
    split_ifs
    · exact Nat.sub_lt (by positivity) one_pos
    · positivity
  unfold cmul
  simp only []
  rw [vsum_and_pad hW hn ha hm]
  have hz : ∀ i < n, (a i &&& if p i then 2 ^ W - 1 else 0) = if p i then a i else 0 := by
    intro i hi
    split_ifs
    · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (ha i hi)]
    · exact Nat.and_zero _
  rw [vsum_congr hz, vsum_sub (fun i _ => by split_ifs <;> omega)]
  rw [vmul_eq hW hPW (fun i hi => by
    split_ifs with hp
    · exact h i hi hp
    · rw [zero_mul, zero_add]; exact (lo_fits hPW) i hi)]
  rw [vsum_add]
  refine vsum_congr fun i _ => ?_
  split_ifs
  · omega
  · rw [zero_mul, cdiv_zero]; omega

lemma bmul_ge (P c b : ℕ) : b ≤ bmul P c b := by unfold bmul; omega
lemma bmul_ge' (P c b : ℕ) : H.Htab.cdiv P (b * c) ≤ bmul P c b := by unfold bmul; omega

lemma geoB_mono (P : ℕ) (g : ℕ → ℕ) (b : ℕ) {j j' : ℕ} (h : j ≤ j') : geoB P g b j ≤ geoB P g b j' := by
  induction j' with
  | zero => rw [Nat.le_zero.1 h]
  | succ j' ih =>
    rcases Nat.lt_or_ge j (j' + 1) with h' | h'
    · exact (ih (by omega)).trans (bmul_ge _ _ _)
    · rw [show j = j' + 1 by omega]

theorem vmul_good {W P n x c B : ℕ} {f : ℕ → ℝ} {κ : ℝ} (hW : 0 < W) (hPW : P ≤ W)
    (hx : Good W n x f B) (hc : Real.exp κ * 2 ^ P ≤ c)
    (hB : H.Htab.cdiv P (B * c) < 2 ^ (W - P)) :
    Good W n (vmul P (vsum W n (fun _ => 2 ^ P - 1)) c x) (fun i => f i * Real.exp κ)
      (H.Htab.cdiv P (B * c)) := by
  obtain ⟨a, rfl, ha⟩ := hx
  have hr := room hPW hB
  refine ⟨_, vmul_eq hW hPW (fun i hi => lt_of_le_of_lt (by
    have := Nat.mul_le_mul_right c (ha i hi).2; omega) hr), fun i hi => ⟨?_, cdiv_mono P
      (Nat.mul_le_mul_right c (ha i hi).2)⟩⟩
  refine le_trans ?_ (cdiv_ge_real P _)
  rw [le_div_iff₀ (by positivity)]
  push_cast
  calc f i * Real.exp κ * 2 ^ P = f i * (Real.exp κ * 2 ^ P) := by ring
    _ ≤ a i * c := mul_le_mul (ha i hi).1 hc (by positivity) (by positivity)

theorem geo_good {W P K m lo B x : ℕ} {g : ℕ → ℕ} {f : ℕ → ℝ} {α : ℝ} (hW : 0 < W) (hPW : P ≤ W)
    (hmK : m ≤ K) (hlo : lo = vsum W (2 ^ m) (fun _ => 2 ^ P - 1))
    (hg : ∀ j < m, Real.exp (α * 2 ^ j) * 2 ^ P ≤ g j) (hx : Good W (2 ^ m) x f B)
    (hf : ∀ i, 0 ≤ f i) (hB : geoB P g B m < 2 ^ (W - P)) :
    ∀ j ≤ m, Good W (2 ^ m) (geo W P K lo g x j) (fun s => f s * Real.exp (α * ((s % 2 ^ j : ℕ) : ℝ)))
      (geoB P g B j) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine hx.mono (fun i _ => ?_) le_rfl
    simp [Nat.mod_one]
  | succ j ih =>
    intro hj
    obtain ⟨a, ha, hb⟩ := ih (by omega)
    have hBj : H.Htab.cdiv P (geoB P g B j * g j) < 2 ^ (W - P) :=
      lt_of_le_of_lt ((bmul_ge' _ _ _).trans (geoB_mono P g B (show j + 1 ≤ m by omega))) hB
    have hr := room hPW hBj
    have hfit : Fits W (2 ^ m) a := fun i hi => lt_of_le_of_lt (hb i hi).2 (lt_of_lt_of_le
      (lt_of_le_of_lt (geoB_mono P g B (show j ≤ m by omega)) hB)
      (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)))
    have e := cmul_eq (W := W) (P := P) (c := g j) (fun i => i / 2 ^ j % 2 = 1) hW hPW
      (Nat.pow_le_pow_right (by norm_num) hmK) hfit (fun i hi _ =>
        lt_of_le_of_lt (by have := Nat.mul_le_mul_right (g j) (hb i hi).2; omega) hr)
    show Good W (2 ^ m) (cmul P lo (msk W K j) (g j) (geo W P K lo g x j)) _ _
    rw [msk_eq (show j < K by omega), ha, hlo, e]
    refine ⟨_, rfl, fun s hs => ?_⟩
    dsimp only
    have hmod := Nat.mod_pow_succ (x := s) (b := 2) (k := j)
    have hexp : Real.exp (α * ((s % 2 ^ (j + 1) : ℕ) : ℝ)) =
        Real.exp (α * ((s % 2 ^ j : ℕ) : ℝ)) * (if s / 2 ^ j % 2 = 1 then Real.exp (α * 2 ^ j) else 1) := by
      rw [hmod]
      split_ifs with hbit
      · rw [hbit]; push_cast; rw [← Real.exp_add]; congr 1; ring
      · have : s / 2 ^ j % 2 = 0 := by have := Nat.mod_lt (s / 2 ^ j) (show 0 < 2 by norm_num); omega
        rw [this]; simp
    have hfs : 0 ≤ f s * Real.exp (α * ((s % 2 ^ j : ℕ) : ℝ)) := mul_nonneg (hf s) (Real.exp_pos _).le
    split_ifs with hbit
    · rw [if_pos hbit] at hexp
      refine ⟨?_, (cdiv_mono P (Nat.mul_le_mul_right _ (hb s hs).2)).trans (bmul_ge' _ _ _)⟩
      refine le_trans ?_ (cdiv_ge_real P _)
      rw [hexp, le_div_iff₀ (by positivity)]
      push_cast
      calc f s * (Real.exp (α * ((s % 2 ^ j : ℕ) : ℝ)) * Real.exp (α * 2 ^ j)) * 2 ^ P
          = (f s * Real.exp (α * ((s % 2 ^ j : ℕ) : ℝ))) * (Real.exp (α * 2 ^ j) * 2 ^ P) := by ring
        _ ≤ a s * g j := mul_le_mul (hb s hs).1 (hg j (by omega)) (by positivity) (by positivity)
    · rw [if_neg hbit, mul_one] at hexp
      rw [hexp]
      exact ⟨(hb s hs).1, (hb s hs).2.trans (bmul_ge _ _ _)⟩

end Moulin.Proof.Nonce.Htab
