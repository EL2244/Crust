import Moulin.Proof.Renyi.HTabAsm1
import Moulin.Proof.Renyi.HTabAsm2
import Moulin.Proof.Renyi.HTabAsm4
import Moulin.Proof.Renyi.HTabAsm5
import Moulin.Proof.Renyi.HTabPack

open Finset

namespace Moulin.Proof.Renyi.H.Asm
open Moulin.Proof.Renyi.H.Htab

lemma M_values (hN : SpecCounts Nlit) (K : ℝ → ℝ → ℝ) :
    ∑ ω : Om, ∑ ω' : Om, K (tv ω) (tv ω') =
      ∑ s ∈ range (2 * T + 1), ∑ s' ∈ range (2 * T + 1),
        (Nlit.getD s 0 : ℝ) * Nlit.getD s' 0 * K ((s : ℝ) - T) ((s' : ℝ) - T) := by
  rw [hN.2.2 (fun t => ∑ ω' : Om, K t (tv ω'))]
  refine sum_congr rfl fun s _ => ?_
  rw [hN.2.2 (fun u => K (((s : ℤ) - T : ℤ) : ℝ) u), mul_sum]
  refine sum_congr rfl fun s' _ => ?_
  push_cast; ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem Xbound (hM : SpecMehlerSum) (hN : SpecCounts Nlit) {y : ℚ} {D dG r0 q s0 qg cnum m e : ℕ}
    (hp : PtOK y D dG r0 q s0 qg cnum) (hchk : chkM Nlit 64 256 D dG r0 q s0 qg cnum 120 m e = true)
    (n : ℕ) : ∑ k ∈ range n, law.d rho k ^ 2 * (y : ℝ) ^ k ≤ (m : ℝ) / 2 ^ e := by
  set z : ℝ := (y : ℝ) * rho ^ 2 with hzdef
  have hz : z = ((zz y : ℚ) : ℝ) := by rw [hzdef, rho_sq]; unfold zz; push_cast; ring
  have hy0 : (0 : ℝ) ≤ y := by exact_mod_cast hp.y0
  have hz0 : 0 ≤ z := by rw [hz]; exact_mod_cast zz_nonneg hp.y0
  have hz1 : z < 1 := by rw [hz]; exact_mod_cast zz_lt hp.y1
  have hMs := hM (y : ℝ) hy0 hz1
  have h1 := partial_le hy0 hMs n
  set M := ∑ ω : Om, ∑ ω' : Om, 1 / 2 ^ 34 * mehler (↑y * rho ^ 2) (law.val ω) (law.val ω') with hMdef
  suffices hMle : M ≤ 1 + (m : ℝ) / 2 ^ e by linarith
  simp only [chkM, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hchk
  obtain ⟨hcarry, hfin⟩ := hchk
  set aR : ℝ := z / ((1 + z) * V) with haR
  set gR : ℝ := z / ((1 - z ^ 2) * V) with hgR
  have haa : ((aa y : ℚ) : ℝ) = aR := by rw [haR, hz]; unfold aa; push_cast; ring
  have hgg : ((gg y : ℚ) : ℝ) = gR := by rw [hgR, hz]; unfold gg; push_cast; ring
  have hgR0 : 0 ≤ gR := by rw [← hgg]; exact_mod_cast gg_nonneg hp.y0 hp.y1
  have ha1 : aa y ≤ 1 := by have := hp.a1; have := aa_nonneg hp.y0; linarith
  have hg1 : gg y ≤ 1 := by have := hp.g1; have := gg_nonneg hp.y0 hp.y1; linarith
  have er0 : Real.exp aR * 2 ^ 64 ≤ r0 := by rw [← haa]; exact exp_up (aa_nonneg hp.y0) ha1 hp.r0
  have eq' : Real.exp (2 * aR) * 2 ^ 64 ≤ q := by
    have := exp_up (x := 2 * aa y) (by have := aa_nonneg hp.y0; linarith) hp.a1 hp.q
    rw [← haa]; push_cast at this ⊢; exact this
  have es0 : Real.exp (-gR) * 2 ^ 64 ≤ s0 := by rw [← hgg]; exact exp_dn (gg_nonneg hp.y0 hp.y1) hg1 hp.s0
  have eqg : Real.exp (-(2 * gR)) * 2 ^ 64 ≤ qg := by
    have := exp_dn (x := 2 * gg y) (by have := gg_nonneg hp.y0 hp.y1; linarith) hp.g1 hp.qg
    rw [← hgg]; push_cast at this ⊢; exact this
  have hM1 : M = (√(1 - z ^ 2))⁻¹ / 2 ^ 34 * ∑ s ∈ range (2 * T + 1), ∑ s' ∈ range (2 * T + 1),
      (Nlit.getD s 0 : ℝ) * Nlit.getD s' 0 *
        Real.exp (aR * (((s : ℝ) - T) ^ 2 + ((s' : ℝ) - T) ^ 2) - gR * (((s : ℝ) - T) - ((s' : ℝ) - T)) ^ 2) := by
    rw [hMdef]
    have := M_values hN (fun t u => 1 / 2 ^ 34 * mehler z (t / σ) (u / σ))
    simp only [← hzdef]
    rw [show (∑ ω : Om, ∑ ω' : Om, 1 / 2 ^ 34 * mehler z (law.val ω) (law.val ω')) =
      ∑ ω : Om, ∑ ω' : Om, 1 / 2 ^ 34 * mehler z ((tv ω : ℝ) / σ) ((tv ω' : ℝ) / σ) from rfl, this,
      mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s' _ => ?_
    rw [mehler_eq z _ _ hz0 hz1, expo z _ _ hz0 hz1]
    ring
  set A := Alist Nlit 64 q r0 with hA
  set G := Glist 64 qg s0 D with hG
  have hAlen : A.length = 2 * T + 1 := Alist_len 64 q r0
  have hGlen : G.length = 2 * D + 1 := (specSym.2 64 qg s0 D).1
  have hsum : ∑ s ∈ range (2 * T + 1), ∑ s' ∈ range (2 * T + 1),
      (Nlit.getD s 0 : ℝ) * Nlit.getD s' 0 *
        Real.exp (aR * (((s : ℝ) - T) ^ 2 + ((s' : ℝ) - T) ^ 2) - gR * (((s : ℝ) - T) - ((s' : ℝ) - T)) ^ 2) ≤
      (∑ s ∈ range (2 * T + 1), ∑ s' ∈ range (2 * T + 1), (A.getD s 0 : ℝ) * A.getD s' 0 *
          (if ((s : ℤ) - s').natAbs ≤ D then (G.getD ((D : ℤ) + s' - s).toNat 0 : ℝ) else 0) +
        (G.headD 0 : ℝ) * (∑ s ∈ range (2 * T + 1), (A.getD s 0 : ℝ)) ^ 2) / 2 ^ (3 * 64) := by
    have hterm : ∀ s ∈ range (2 * T + 1), ∀ s' ∈ range (2 * T + 1),
        (Nlit.getD s 0 : ℝ) * Nlit.getD s' 0 *
          Real.exp (aR * (((s : ℝ) - T) ^ 2 + ((s' : ℝ) - T) ^ 2) - gR * (((s : ℝ) - T) - ((s' : ℝ) - T)) ^ 2) ≤
        ((A.getD s 0 : ℕ) : ℝ) * ((A.getD s' 0 : ℕ) : ℝ) *
          (Gt D (fun j => G.getD j 0) (G.headD 0) s s' : ℝ) / 2 ^ (3 * 64) := by
      intro s hs s' hs'
      have hs1 := mem_range.1 hs
      have hs2 := mem_range.1 hs'
      rw [Alist_getD 64 q r0 s hs1, Alist_getD 64 q r0 s' hs2]
      refine term 64 D _ _ _ _ _ aR gR _ _ (Elist_ge 64 q r0 aR er0 eq' s (by omega))
        (Elist_ge 64 q r0 aR er0 eq' s' (by omega)) ?_
      have := gfac 64 D (fun j => G.getD j 0) (G.headD 0) gR hgR0
        (fun j hj => Glist_ge 64 qg s0 D gR es0 eqg j hj) (GD_ge 64 qg s0 D gR es0 eqg) s s'
      rw [show ((s : ℝ) - T) - ((s' : ℝ) - T) = (s : ℝ) - s' by ring]
      exact this
    calc _ ≤ ∑ s ∈ range (2 * T + 1), ∑ s' ∈ range (2 * T + 1),
          ((A.getD s 0 : ℕ) : ℝ) * ((A.getD s' 0 : ℕ) : ℝ) *
            (Gt D (fun j => G.getD j 0) (G.headD 0) s s' : ℝ) / 2 ^ (3 * 64) :=
          sum_le_sum fun s hs => sum_le_sum fun s' hs' => hterm s hs s' hs'
      _ = (∑ s ∈ range (2 * T + 1), ∑ s' ∈ range (2 * T + 1), ((A.getD s 0 : ℕ) : ℝ) * ((A.getD s' 0 : ℕ) : ℝ) *
            (Gt D (fun j => G.getD j 0) (G.headD 0) s s' : ℝ)) / 2 ^ (3 * 64) := by
          rw [sum_div]; exact sum_congr rfl fun s _ => by rw [sum_div]
      _ ≤ _ := by
          gcongr
          exact split D (fun j => G.getD j 0) (G.headD 0) (fun s => A.getD s 0) (range (2 * T + 1))
  have hcentral : (central 256 D dG A G : ℝ) = ∑ s ∈ range (2 * T + 1), ∑ s' ∈ range (2 * T + 1),
      (A.getD s 0 : ℝ) * A.getD s' 0 *
        (if ((s : ℤ) - s').natAbs ≤ D then (G.getD ((D : ℤ) + s' - s).toNat 0 : ℝ) else 0) := by
    have hA15 : A.length ≤ 2 ^ 15 := by rw [hAlen]; decide
    have hG16 : G.length ≤ 2 ^ dG := by rw [hGlen]; exact hp.dG
    have e1 := Hpack.specCentral 256 D dG A G hA15 hG16 hcarry
    have e2 := central_sum D (fun i => A.getD i 0) (fun j => G.getD j 0) A.length G.length hAlen hGlen
      (fun s hs => Alist_sym 64 q r0 s hs)
    rw [e1, e2]
    push_cast
    try rfl
  have hAsum : (A.sum : ℝ) = ∑ s ∈ range (2 * T + 1), (A.getD s 0 : ℝ) := by
    rw [Hpack.sum_eq_range A, hAlen]; push_cast; rfl
  have hc : (√(1 - z ^ 2))⁻¹ ≤ (cnum : ℝ) / 2 ^ 120 := by
    refine c_le hz0 hz1 ?_
    have := hp.c
    have h' := (Rat.cast_le (K := ℝ)).2 this
    rw [hz]
    simpa only [Rat.cast_pow, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat] using h'
  have hfin' : (cnum : ℝ) * ((central 256 D dG A G : ℝ) + (G.headD 0 : ℝ) * (A.sum : ℝ) ^ 2) * 2 ^ e ≤
      (2 ^ e + m) * 2 ^ (120 + 34 + 3 * 64) := by
    have h := (Nat.cast_le (α := ℝ)).2 hfin
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at h
    rw [show (120 + 34 + 3 * 64 : ℕ) = 346 from rfl]
    exact h
  have hS0 : 0 ≤ ∑ s ∈ range (2 * T + 1), ∑ s' ∈ range (2 * T + 1),
      (Nlit.getD s 0 : ℝ) * Nlit.getD s' 0 *
        Real.exp (aR * (((s : ℝ) - T) ^ 2 + ((s' : ℝ) - T) ^ 2) - gR * (((s : ℝ) - T) - ((s' : ℝ) - T)) ^ 2) :=
    sum_nonneg fun s _ => sum_nonneg fun s' _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.exp_pos _).le
  rw [hM1]
  calc (√(1 - z ^ 2))⁻¹ / 2 ^ 34 * _ ≤ ((cnum : ℝ) / 2 ^ 120) / 2 ^ 34 *
        (((central 256 D dG A G : ℝ) + (G.headD 0 : ℝ) * (A.sum : ℝ) ^ 2) / 2 ^ (3 * 64)) := by
        have hcc : (√(1 - z ^ 2))⁻¹ / 2 ^ 34 ≤ ((cnum : ℝ) / 2 ^ 120) / 2 ^ 34 :=
          div_le_div_of_nonneg_right hc (by norm_num)
        have hss := hsum
        rw [← hcentral, ← hAsum] at hss
        exact mul_le_mul hcc hss hS0 (div_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (by norm_num))
    _ = (cnum : ℝ) * ((central 256 D dG A G : ℝ) + (G.headD 0 : ℝ) * (A.sum : ℝ) ^ 2) * 2 ^ e /
          (2 ^ (120 + 34 + 3 * 64) * 2 ^ e) := by
        rw [pow_add, pow_add]; field_simp
    _ ≤ (2 ^ e + m) * 2 ^ (120 + 34 + 3 * 64) / (2 ^ (120 + 34 + 3 * 64) * 2 ^ e) := by
        gcongr
    _ = 1 + (m : ℝ) / 2 ^ e := by field_simp

end Moulin.Proof.Renyi.H.Asm
