import Rime.Proof.Lemmas.Sampler.SCoreA
import Rime.Proof.Lemmas.Sampler.SEx
import Rime.Proof.Lemmas.Sampler.SHaarBasic
import Rime.Proof.Lemmas.Sampler.SHermBasic
import Rime.Proof.Lemmas.Sampler.SStmt

open scoped BigOperators Nat

namespace Rime.Lemmas.Sampler.S.Core
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

noncomputable def aY (m : List ℕ) (V : ℝ) (y : ℤ) : ℝ :=
  ∑ n ∈ Finset.range (NN + 1),
    PowerSeries.coeff n (PS m * ES m m.length (y + half m) - 1) * psi (4 * V) (2 * (y : ℝ)) n

theorem TT_pos (m : List ℕ) : 0 < TT m := by unfold TT; positivity

theorem V_pos {m : List ℕ} {V : ℝ} (hP : Par m (4 * V)) : 0 < V := by
  have h := hP.lo
  have := pow_pos (TT_pos m) 2
  nlinarith

noncomputable def Lf (m : List ℕ) (W X : ℝ) : PowerSeries ℝ →ₗ[ℝ] ℝ :=
  ∑ n ∈ Finset.range (NN + 1), psi W X n • ((PowerSeries.coeff n).comp (LinearMap.mulLeft ℝ (PS m)))

theorem Lf_apply (m : List ℕ) (W X : ℝ) (f : PowerSeries ℝ) :
    Lf m W X f = ∑ n ∈ Finset.range (NN + 1), PowerSeries.coeff n (PS m * f) * psi W X n := by
  unfold Lf
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun n _ => mul_comm _ _

theorem po_div (m : List ℕ) {V : ℝ} (hV : 0 < V) (y : ℤ) :
    Po m V y / gN V y = ex m 0 m.length (fun u => if (2 : ℤ) ^ m.length ∣ u - (y + half m) then
      (2 : ℝ) ^ m.length * (Fr m (4 * V) (2 * (y : ℝ) - (2 * (u : ℝ) - (mu m 0 m.length : ℝ))) /
        gN (4 * V) (2 * (y : ℝ))) else 0) := by
  have hW : (0 : ℝ) < 4 * V := by linarith
  have hgW := gN_pos' hW (2 * (y : ℝ))
  have hg2 : gN V y = 2 * gN (4 * V) (2 * (y : ℝ)) := by rw [gN_four hV]; ring
  unfold Po
  rw [div_eq_inv_mul, ← smul_eq_mul, ← ex_smul]
  congr 1
  funext u
  split_ifs with hd
  · rw [smul_eq_mul, hg2]
    unfold TT
    field_simp
    ring
  · simp

theorem lf_ES (m : List ℕ) (W X : ℝ) (s : ℤ) :
    ∑ n ∈ Finset.range (NN + 1), PowerSeries.coeff n (PS m * ES m m.length s) * psi W X n =
      ex m 0 m.length (fun u => if (2 : ℤ) ^ m.length ∣ u - s then (2 : ℝ) ^ m.length *
        ∑ n ∈ Finset.range (NN + 1),
          PowerSeries.coeff n (PS m * eS (2 * (u : ℝ) - (mu m 0 m.length : ℝ))) * psi W X n else 0) := by
  rw [← Lf_apply]
  unfold ES
  rw [LinearMap.map_smul, ex_map, ← ex_smul]
  congr 1
  funext u
  split_ifs with hd
  · rw [smul_eq_mul, Lf_apply]
  · simp

theorem aY_eq (m : List ℕ) (V : ℝ) (y : ℤ) :
    aY m V y = ∑ n ∈ Finset.range (NN + 1),
      PowerSeries.coeff n (PS m * ES m m.length (y + half m)) * psi (4 * V) (2 * (y : ℝ)) n - 1 := by
  unfold aY
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib, PowerSeries.coeff_one, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_range]
  simp [psi]

theorem po_split (hT : TailB) {m : List ℕ} {V : ℝ} (hP : Par m (4 * V)) (y : ℤ)
    (hy : |2 * (y : ℝ)| ≤ Xw m (4 * V)) :
    |Po m V y / gN V y - 1 - aY m V y| ≤ 1 / 2 ^ 65 := by
  have hV := V_pos hP
  have hpos : ∀ i < m.length, 1 ≤ m.getD (0 + i) 0 := fun i hi => by
    rw [Nat.zero_add]; exact hP.pos i hi
  have hU := ex_uniform m 0 m.length hpos (y + half m)
  rw [po_div m hV, aY_eq, lf_ES, sub_sub_sub_cancel_right, ← ex_sub]
  refine (abs_ex_le _ _ _ _).trans ?_
  have hle : ex m 0 m.length (fun u => |(if (2 : ℤ) ^ m.length ∣ u - (y + half m) then (2 : ℝ) ^ m.length *
        (Fr m (4 * V) (2 * (y : ℝ) - (2 * (u : ℝ) - (mu m 0 m.length : ℝ))) / gN (4 * V) (2 * (y : ℝ))) else 0) -
      (if (2 : ℤ) ^ m.length ∣ u - (y + half m) then (2 : ℝ) ^ m.length *
        ∑ n ∈ Finset.range (NN + 1), PowerSeries.coeff n (PS m * eS (2 * (u : ℝ) - (mu m 0 m.length : ℝ))) *
          psi (4 * V) (2 * (y : ℝ)) n else 0)|) ≤
      ex m 0 m.length (fun u => ((2 : ℝ) ^ m.length / 2 ^ 65) •
        (if (2 : ℤ) ^ m.length ∣ u - (y + half m) then (1 : ℝ) else 0)) := by
    apply ex_mono
    intro u hu0 hu1
    split_ifs with hd
    · rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m.length), smul_eq_mul, mul_one,
        div_eq_mul_one_div ((2 : ℝ) ^ m.length)]
      have hu0' : (0 : ℝ) ≤ u := by exact_mod_cast hu0
      have hu1' : (u : ℝ) ≤ (mu m 0 m.length : ℝ) := by exact_mod_cast hu1
      have hl : |2 * (u : ℝ) - (mu m 0 m.length : ℝ)| ≤ (mu m 0 m.length : ℝ) := by
        rw [abs_le]; constructor <;> linarith
      have := hT m (4 * V) (2 * (u : ℝ) - (mu m 0 m.length : ℝ)) (2 * (y : ℝ)) hP hl hy
      exact mul_le_mul_of_nonneg_left this (by positivity)
    · simp
  refine hle.trans (le_of_eq ?_)
  rw [ex_smul, smul_eq_mul, div_mul_eq_mul_div, hU]

theorem aY_abs_le (hS : HaarSup) {m : List ℕ} {V : ℝ} (hP : Par m (4 * V)) (y : ℤ)
    (hy : |2 * (y : ℝ)| ≤ Xw m (4 * V)) : |aY m V y| ≤ dbR m (4 * V) (Xw m (4 * V)) := by
  have hW : (0 : ℝ) < 4 * V := by linarith [V_pos hP]
  unfold aY dbR
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [abs_mul]
  have h1 := hS m hP.pos n (y + half m)
  have h2 := abs_psi_le hW hy n
  exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

theorem core_pt (hT : TailB) (hS : HaarSup) {m : List ℕ} {V : ℝ} (hP : Par m (4 * V)) (y : ℤ)
    (hy : |2 * (y : ℝ)| ≤ Xw m (4 * V)) :
    |Po m V y - gN V y| ≤ (dbR m (4 * V) (Xw m (4 * V)) + 1 / 2 ^ 65) * gN V y := by
  have hV := V_pos hP
  have hg := gN_pos' hV (y : ℝ)
  have h1 := po_split hT hP y hy
  have h2 := aY_abs_le hS hP y hy
  have he : Po m V y - gN V y = gN V y * (Po m V y / gN V y - 1) := by field_simp
  rw [he, abs_mul, abs_of_pos hg, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hg.le
  calc |Po m V y / gN V y - 1| = |aY m V y + (Po m V y / gN V y - 1 - aY m V y)| := by ring_nf
    _ ≤ |aY m V y| + |Po m V y / gN V y - 1 - aY m V y| := abs_add_le _ _
    _ ≤ _ := add_le_add h2 h1

theorem class_eq {m : List ℕ} {V : ℝ} (hP : Par m (4 * V)) (s : ℕ) (g : ℤ) :
    gN V (((s : ℤ) - half m + 2 ^ m.length * g : ℤ) : ℝ) * aY m V ((s : ℤ) - half m + 2 ^ m.length * g) ^ 2 =
      2 * (gN (4 * V) ((2 * (s : ℝ) - (mu m 0 m.length : ℝ)) + TT m * g) *
        (∑ n ∈ Finset.range (NN + 1), PowerSeries.coeff n (PS m * ES m m.length (s : ℤ) - 1) *
          psi (4 * V) ((2 * (s : ℝ) - (mu m 0 m.length : ℝ)) + TT m * g) n) ^ 2) := by
  have hV := V_pos hP
  have hh : (2 : ℝ) * (half m : ℝ) = (mu m 0 m.length : ℝ) := by
    have := two_half m hP.even
    exact_mod_cast this
  have hX : 2 * ((((s : ℤ) - half m + 2 ^ m.length * g : ℤ)) : ℝ) =
      (2 * (s : ℝ) - (mu m 0 m.length : ℝ)) + TT m * g := by
    unfold TT; push_cast; rw [← hh]; ring
  have hs : (s : ℤ) - half m + 2 ^ m.length * g + half m = (s : ℤ) + 2 ^ m.length * g := by ring
  unfold aY
  rw [hs, ES_add, ← hX, gN_four hV]
  ring

theorem core_l2 (hT : TailB) (hO : Orth) (hL : HaarL2) {m : List ℕ} {V : ℝ} (hP : Par m (4 * V))
    (Wn : Finset ℤ) (hWn : ∀ y ∈ Wn, |2 * (y : ℝ)| ≤ Xw m (4 * V)) :
    ∑ y ∈ Wn, (Po m V y - gN V y) ^ 2 / gN V y ≤ 1.001 * chiR m (4 * V) + 1 / 2 ^ 118 := by
  have hV := V_pos hP
  have hW : (0 : ℝ) < 4 * V := by linarith
  have hT0 := TT_pos m
  have hT4 : (4 : ℝ) ≤ TT m := by
    unfold TT
    have : (2 : ℝ) ^ 2 ≤ 2 ^ (m.length + 1) := pow_le_pow_right₀ (by norm_num) (by have := hP.j1; omega)
    linarith
  have h100 : 100 * TT m ^ 2 ≤ 4 * V := by have := hP.lo; nlinarith
  have hmass : ∑ y ∈ Wn, gN V y ≤ 1 + 1 / 2 ^ 100 := by
    have hV100 : 100 * (1 : ℝ) ^ 2 ≤ V := by nlinarith
    obtain ⟨hsum, hb⟩ := hO V 1 0 (fun n => if n = 0 then 1 else 0) one_pos hV100
    have hsum' : Summable (fun g : ℤ => gN V g) := hsum.congr (fun g => by simp [psi])
    have hb' : ∑' g : ℤ, gN V g ≤ 1 + 1 / 2 ^ 100 := by
      convert hb using 1
      · rw [one_mul]; exact tsum_congr (fun g => by simp [psi])
      · simp
    calc ∑ y ∈ Wn, gN V y ≤ ∑' g : ℤ, gN V g :=
          Summable.sum_le_tsum _ (fun g _ => (gN_pos' hV _).le) hsum'
      _ ≤ 1 + 1 / 2 ^ 100 := hb'
  have hchi : ∑ y ∈ Wn, gN V y * aY m V y ^ 2 ≤ (1 + 1 / 2 ^ 100) * chiR m (4 * V) := by
    have hcls : ∀ s : ℕ, s < 2 ^ m.length →
        Summable (fun g : ℤ => gN V (((s : ℤ) - half m + 2 ^ m.length * g : ℤ) : ℝ) *
          aY m V ((s : ℤ) - half m + 2 ^ m.length * g) ^ 2) ∧
        ∑' g : ℤ, gN V (((s : ℤ) - half m + 2 ^ m.length * g : ℤ) : ℝ) *
          aY m V ((s : ℤ) - half m + 2 ^ m.length * g) ^ 2 ≤
        (1 + 1 / 2 ^ 100) * (∑ n ∈ Finset.range (NN + 1),
          PowerSeries.coeff n (PS m * ES m m.length (s : ℤ) - 1) ^ 2 * ((n ! : ℝ) / (4 * V) ^ n)) /
            2 ^ m.length := by
      intro s _
      obtain ⟨hsum, hb⟩ := hO (4 * V) (TT m) (2 * (s : ℝ) - (mu m 0 m.length : ℝ))
        (fun n => PowerSeries.coeff n (PS m * ES m m.length (s : ℤ) - 1)) hT0 h100
      simp_rw [class_eq hP s]
      refine ⟨hsum.mul_left 2, ?_⟩
      rw [tsum_mul_left]
      have key : ∀ t B : ℝ, TT m * t ≤ B → 2 * t ≤ B / 2 ^ m.length := by
        intro t B ht
        have hTT : TT m = 2 * 2 ^ m.length := by unfold TT; ring
        have h2 : (0 : ℝ) < 2 ^ m.length := by positivity
        rw [hTT] at ht
        rw [le_div_iff₀ h2]
        linarith
      exact key _ _ hb
    calc ∑ y ∈ Wn, gN V y * aY m V y ^ 2
        ≤ ∑ s ∈ Finset.range (2 ^ m.length), ∑' g : ℤ, gN V (((s : ℤ) - half m + 2 ^ m.length * g : ℤ) : ℝ) *
            aY m V ((s : ℤ) - half m + 2 ^ m.length * g) ^ 2 :=
          sum_le_classes m.length (half m) (fun y => gN V (y : ℝ) * aY m V y ^ 2)
            (fun y => mul_nonneg (gN_pos' hV _).le (sq_nonneg _)) (fun s hs => (hcls s hs).1) Wn
      _ ≤ ∑ s ∈ Finset.range (2 ^ m.length), (1 + 1 / 2 ^ 100) * (∑ n ∈ Finset.range (NN + 1),
            PowerSeries.coeff n (PS m * ES m m.length (s : ℤ) - 1) ^ 2 * ((n ! : ℝ) / (4 * V) ^ n)) /
              2 ^ m.length :=
          Finset.sum_le_sum fun s hs => (hcls s (Finset.mem_range.1 hs)).2
      _ = (1 + 1 / 2 ^ 100) * ∑ n ∈ Finset.range (NN + 1), ((n ! : ℝ) / (4 * V) ^ n) *
            ((∑ s ∈ Finset.range (2 ^ m.length), PowerSeries.coeff n (PS m * ES m m.length (s : ℤ) - 1) ^ 2) /
              2 ^ m.length) := by
          simp only [Finset.mul_sum, Finset.sum_div]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => by ring
      _ ≤ (1 + 1 / 2 ^ 100) * chiR m (4 * V) := by
          unfold chiR
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
          rw [mul_comm ((n ! : ℝ) / (4 * V) ^ n)]
          exact mul_le_mul_of_nonneg_right (hL m hP.pos n) (by positivity)
  have hchi0 : 0 ≤ chiR m (4 * V) := by
    unfold chiR
    refine Finset.sum_nonneg fun n _ => mul_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun l _ => ?_))
      (by positivity)
    unfold lev2
    exact div_nonneg (Finset.sum_nonneg fun s _ => sq_nonneg _) (by positivity)
  have hterm : ∀ y ∈ Wn, (Po m V y - gN V y) ^ 2 / gN V y ≤
      (1 + 1 / 2 ^ 10) * (gN V y * aY m V y ^ 2) + 1025 * (1 / 2 ^ 65) ^ 2 * gN V y := by
    intro y hy
    have hg := gN_pos' hV (y : ℝ)
    have h1 := po_split hT hP y (hWn y hy)
    set R := Po m V y / gN V y - 1 - aY m V y with hR
    have he : (Po m V y - gN V y) ^ 2 / gN V y = gN V y * (aY m V y + R) ^ 2 := by
      rw [hR]; field_simp; ring
    have hR2 : R ^ 2 ≤ (1 / 2 ^ 65) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [he]
    have := sq_add_le (aY m V y) R
    nlinarith
  calc ∑ y ∈ Wn, (Po m V y - gN V y) ^ 2 / gN V y
      ≤ ∑ y ∈ Wn, ((1 + 1 / 2 ^ 10) * (gN V y * aY m V y ^ 2) + 1025 * (1 / 2 ^ 65) ^ 2 * gN V y) :=
        Finset.sum_le_sum hterm
    _ = (1 + 1 / 2 ^ 10) * ∑ y ∈ Wn, gN V y * aY m V y ^ 2 + 1025 * (1 / 2 ^ 65) ^ 2 * ∑ y ∈ Wn, gN V y := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (1 + 1 / 2 ^ 10) * ((1 + 1 / 2 ^ 100) * chiR m (4 * V)) + 1025 * (1 / 2 ^ 65) ^ 2 * (1 + 1 / 2 ^ 100) := by
        gcongr
    _ ≤ 1.001 * chiR m (4 * V) + 1 / 2 ^ 118 := by nlinarith

theorem core_of (hT : TailB) (hO : Orth) (hL : HaarL2) (hS : HaarSup) : Core := by
  intro m V hP
  exact ⟨fun y hy => core_pt hT hS hP y hy, fun Wn hWn => core_l2 hT hO hL hP Wn hWn⟩

end Rime.Lemmas.Sampler.S.Core
