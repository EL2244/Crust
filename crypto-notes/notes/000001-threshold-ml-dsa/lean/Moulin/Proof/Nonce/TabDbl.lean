import Moulin.Proof.Nonce.TabOps

open Finset

namespace Moulin.Proof.Nonce.Htab
open Moulin.Proof.Renyi.Tab (low)
open Moulin.Proof.Renyi.H.Htab (cdiv mulU pwU)

lemma vsum_one (W : ℕ) (a : ℕ → ℕ) : vsum W 1 a = a 0 := by simp [vsum]

theorem dbl_good {W P K k m B x c : ℕ} {g : ℕ → ℕ} {f : ℕ → ℝ} {α κ : ℝ} (hW : 0 < W) (hPW : P ≤ W)
    (hmk : m ≤ k) (hmK : m ≤ K) (hg : ∀ n, Real.exp (α * 2 ^ n) * 2 ^ P ≤ g n)
    (hc : Real.exp κ * 2 ^ P ≤ c) (hx : Good W (2 ^ k) x f B) (hf : ∀ i, 0 ≤ f i)
    (hB : dblB P g c k m B < 2 ^ (W - P)) :
    Good W (2 ^ k + 2 ^ m) (dbl W P K g c k m x)
      (fun s => if s < 2 ^ k then f s else
        f (s - 2 ^ k) * Real.exp (α * 2 ^ (k + 1) * ((s - 2 ^ k : ℕ) : ℝ)) * Real.exp κ)
      (dblB P g c k m B) := by
  obtain ⟨a, rfl, ha⟩ := hx
  have hmax1 : B ≤ dblB P g c k m B := le_max_left _ _
  have hmax2 : bmul P c (geoB P (fun j => g (k + 1 + j)) B m) ≤ dblB P g c k m B := le_max_right _ _
  have hgB : geoB P (fun j => g (k + 1 + j)) B m < 2 ^ (W - P) :=
    lt_of_le_of_lt ((bmul_ge _ _ _).trans hmax2) hB
  have hcB : cdiv P (geoB P (fun j => g (k + 1 + j)) B m * c) < 2 ^ (W - P) :=
    lt_of_le_of_lt ((bmul_ge' _ _ _).trans hmax2) hB
  have hW2 : 2 ^ (W - P) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have hfit : Fits W (2 ^ k) a := fun i hi =>
    lt_of_le_of_lt ((ha i hi).2.trans hmax1) (lt_of_lt_of_le hB hW2)
  have hkm : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hmk
  have hG : Good W (2 ^ m) (vsum W (2 ^ m) a) f B :=
    ⟨a, rfl, fun i hi => ha i (lt_of_lt_of_le hi hkm)⟩
  have hgeo := geo_good (α := α * 2 ^ (k + 1)) (g := fun j => g (k + 1 + j)) (K := K) hW hPW hmK rfl
    (fun j _ => by
      have := hg (k + 1 + j)
      rw [pow_add] at this
      simpa only [mul_assoc] using this) hG hf hgB m le_rfl
  obtain ⟨b, hb, hbb⟩ := vmul_good hW hPW hgeo hc hcB
  unfold dbl
  simp only []
  rw [rep_eq, low_vsum hfit hkm, hb, Nat.shiftLeft_eq, vsum_append]
  refine ⟨_, rfl, fun s hs => ?_⟩
  dsimp only
  split_ifs with h
  · exact ⟨(ha s h).1, (ha s h).2.trans hmax1⟩
  · have hs' : s - 2 ^ k < 2 ^ m := by omega
    refine ⟨?_, (hbb _ hs').2.trans ((bmul_ge' _ _ _).trans hmax2)⟩
    have := (hbb _ hs').1
    dsimp only at this
    rwa [Nat.mod_eq_of_lt hs'] at this

theorem qv_good {W P K x0 : ℕ} {g kc : ℕ → ℕ} {F : ℕ → ℝ} {α : ℝ} {κ : ℕ → ℝ} (hW : 0 < W)
    (hPW : P ≤ W) (hg : ∀ n, Real.exp (α * 2 ^ n) * 2 ^ P ≤ g n)
    (hk : ∀ i ≤ K, Real.exp (κ i) * 2 ^ P ≤ kc i)
    (hF : ∀ i s, F (2 ^ i + s) = F s * Real.exp (α * 2 ^ (i + 1) * s) * Real.exp (κ i))
    (hF0 : ∀ s, 0 ≤ F s) (hx0 : F 0 ≤ x0) :
    ∀ i ≤ K + 1, qB P g kc x0 i < 2 ^ (W - P) → Good W (2 ^ i) (qv W P K g kc x0 i) F (qB P g kc x0 i) := by
  intro i
  induction i with
  | zero =>
    intro _ _
    exact ⟨fun _ => x0, by simp [qv, vsum_one], fun s hs => by
      have : s = 0 := by simpa using hs
      subst this; exact ⟨hx0, le_rfl⟩⟩
  | succ i ih =>
    intro hi hB
    have hle : qB P g kc x0 i ≤ qB P g kc x0 (i + 1) := le_max_left _ _
    have h := dbl_good (K := K) (m := i) (k := i) hW hPW le_rfl (by omega) hg (hk i (by omega))
      (ih (by omega) (lt_of_le_of_lt hle hB)) hF0 hB
    rw [show 2 ^ (i + 1) = 2 ^ i + 2 ^ i by ring]
    refine h.mono (fun s hs => ?_) le_rfl
    split_ifs with h'
    · exact le_rfl
    · have := hF i (s - 2 ^ i)
      rw [show 2 ^ i + (s - 2 ^ i) = s by omega] at this
      rw [this]

lemma one_testBit (j : ℕ) : (1 : ℕ).testBit j = decide (j = 0) := by
  have := @Nat.testBit_two_pow 0 j
  simpa [eq_comm] using this

theorem shr_and_ones {W n N b : ℕ} {c : ℕ → ℕ} (hW : 0 < W) (hb : b < W) (hn : n ≤ N) (hc : Fits W n c) :
    (vsum W n c >>> b) &&& vsum W N (fun _ => 1) = vsum W n (fun s => if (c s).testBit b then 1 else 0) := by
  have h1 : Fits W N (fun _ => 1) := fun _ _ => Nat.one_lt_two_pow (by omega)
  have h2 : Fits W n (fun s => if (c s).testBit b then 1 else 0) := fun s _ => by
    dsimp only
    split_ifs
    · exact Nat.one_lt_two_pow (by omega)
    · positivity
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_vsum hW hc, testBit_vsum hW h1, testBit_vsum hW h2,
    one_testBit]
  by_cases hr : i % W = 0
  · have hi : i = W * (i / W) := by have := Nat.div_add_mod i W; omega
    have hq : (b + i) / W = i / W := by
      rw [hi, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hb, zero_add, Nat.mul_div_cancel_left _ hW]
    have hm : (b + i) % W = b := by rw [hi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    rw [hq, hm, hr]
    by_cases hin : i / W < n
    · have : i / W < N := by omega
      cases (c (i / W)).testBit b <;> simp [hin, this]
    · simp [hin]
  · have : ∀ x : ℕ, x = 0 ∨ x = 1 → x.testBit (i % W) = false := by
      rintro x (rfl | rfl)
      · simp
      · rw [one_testBit]; simp [hr]
    rw [this _ (by split_ifs <;> simp)]
    simp [hr]

theorem pmul_eq {W n N ne nb : ℕ} {c e : ℕ → ℕ} (hW : 0 < W) (hnb : nb ≤ W) (hn : n ≤ N) (hne : n ≤ ne)
    (hc : ∀ s < n, c s < 2 ^ nb) (he : Fits W ne e) :
    pmul W (vsum W N (fun _ => 1)) (vsum W n c) (vsum W ne e) nb = vsum W n (fun s => c s * e s) := by
  have hcW : Fits W n c := fun s hs => lt_of_lt_of_le (hc s hs) (Nat.pow_le_pow_right (by norm_num) hnb)
  have key : ∀ b ≤ nb, pmul W (vsum W N (fun _ => 1)) (vsum W n c) (vsum W ne e) b =
      vsum W n (fun s => c s % 2 ^ b * e s) := by
    intro b
    induction b with
    | zero => intro _; simp [pmul, vsum, Nat.mod_one]
    | succ b ih =>
      intro hb
      have hmk : Fits W n (fun s => if (c s).testBit b then 2 ^ W - 1 else 0) := fun s _ => by
        dsimp only
        split_ifs
        · exact Nat.sub_lt (by positivity) one_pos
        · positivity
      rw [pmul, ih (by omega), shr_and_ones hW (by omega) hn hcW, vsum_mul]
      rw [vsum_congr (a := fun i => (if (c i).testBit b then 1 else 0) * (2 ^ W - 1))
        (b := fun s => if (c s).testBit b then 2 ^ W - 1 else 0) (fun s _ => by split_ifs <;> simp)]
      rw [vsum_and_pad' hW hne he hmk, Nat.shiftLeft_eq, vsum_mul, vsum_add]
      refine vsum_congr fun s hs => ?_
      have hm := Nat.mod_pow_succ (x := c s) (b := 2) (k := b)
      have hbit := Nat.testBit_eq_decide_div_mod_eq (x := c s) (i := b)
      have h2 : c s / 2 ^ b % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have hes : e s &&& (2 ^ W - 1) = e s := by
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (he s (by omega))]
      by_cases h1 : c s / 2 ^ b % 2 = 1
      · rw [if_pos (by rw [hbit]; simp [h1]), hes, hm, h1]; ring
      · have h0 : c s / 2 ^ b % 2 = 0 := by omega
        rw [if_neg (by rw [hbit]; simp [h1]), Nat.and_zero, hm, h0]; ring
  rw [key nb le_rfl]
  exact vsum_congr fun s hs => by rw [Nat.mod_eq_of_lt (hc s hs)]

lemma mulU_eq (P x y : ℕ) : mulU P x y = cdiv P (x * y) := rfl

lemma mulU_ge {Q x y : ℕ} {u v : ℝ} (hx : u * 2 ^ Q ≤ x) (hy : v * 2 ^ Q ≤ y) (hv : 0 ≤ v) :
    u * v * 2 ^ Q ≤ (mulU Q x y : ℝ) := by
  rw [mulU_eq]
  refine le_trans ?_ (cdiv_ge_real Q _)
  rw [le_div_iff₀ (by positivity)]
  push_cast
  calc u * v * 2 ^ Q * 2 ^ Q = (u * 2 ^ Q) * (v * 2 ^ Q) := by ring
    _ ≤ x * y := mul_le_mul hx hy (by positivity) (by positivity)

theorem pwU_ge {Q b : ℕ} {x : ℝ} (hb : Real.exp x * 2 ^ Q ≤ b) :
    ∀ f (n : ℕ), n < 2 ^ f → Real.exp (x * (n : ℝ)) * 2 ^ Q ≤ (pwU Q f b n : ℝ) := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this; simp [pwU]
  | succ f ih =>
    intro n hn
    unfold pwU
    by_cases h0 : n = 0
    · subst h0; simp
    · rw [if_neg h0]
      simp only []
      have hh := ih (n / 2) (by rw [pow_succ] at hn; omega)
      have hsq := mulU_ge hh hh (Real.exp_pos _).le
      rw [← Real.exp_add] at hsq
      have hn2 := Nat.div_add_mod n 2
      split_ifs with h1
      · have := mulU_ge hsq hb (Real.exp_pos _).le
        rw [← Real.exp_add] at this
        refine le_trans (le_of_eq ?_) this
        congr 2
        have : (n : ℝ) = 2 * (n / 2 : ℕ) + 1 := by rw [h1] at hn2; exact_mod_cast hn2.symm
        rw [this]; ring
      · refine le_trans (le_of_eq ?_) hsq
        congr 2
        have h0' : n % 2 = 0 := by omega
        have : (n : ℝ) = 2 * (n / 2 : ℕ) := by rw [h0'] at hn2; exact_mod_cast (by omega : n = 2 * (n / 2))
        rw [this]; ring

theorem sqs_ge {Q b : ℕ} {x : ℝ} (hb : Real.exp x * 2 ^ Q ≤ b) :
    ∀ n, Real.exp (x * 2 ^ n) * 2 ^ Q ≤ (sqs Q b n : ℝ) := by
  intro n
  induction n with
  | zero => simpa [sqs] using hb
  | succ n ih =>
    unfold sqs
    simp only []
    have := mulU_ge ih ih (Real.exp_pos _).le
    rw [← Real.exp_add] at this
    refine le_trans (le_of_eq ?_) this
    congr 2; ring

lemma cdiv_shift {P Q y : ℕ} {u : ℝ} (hPQ : P ≤ Q) (hy : u * 2 ^ Q ≤ y) : u * 2 ^ P ≤ (cdiv (Q - P) y : ℝ) := by
  refine le_trans ?_ (cdiv_ge_real _ _)
  rw [le_div_iff₀ (by positivity), mul_assoc, ← pow_add, Nat.add_sub_cancel' hPQ]
  exact hy

end Moulin.Proof.Nonce.Htab
