import Nunatak.Band.Proof.Mean.Defs
/-! # The constants of the bounds by squares, and the tail

Each constant is a power of a rational number. The check that it is below a power of 2 clears denominators and compares two
natural numbers, which the kernel does by its arithmetic on large numbers. -/
noncomputable section
namespace Nunatak.Band.Mean
open Common

theorem cap_le {T Z R : ℝ} {k m n E t u a b c d : ℕ} (hT : T = t / u) (hZ : Z = a / b) (hR : R = c / d) (t0 : 0 < t)
    (b0 : 0 < b) (d0 : 0 < d) (h : u ^ k * a ^ m * c ^ n ≤ 2 ^ E * (t ^ k * b ^ m * d ^ n)) :
    T⁻¹ ^ k * Z ^ m * R ^ n ≤ 2 ^ E := by
  subst hT hZ hR
  rw [inv_div, div_pow, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm, div_le_iff₀ (by positivity)]
  exact_mod_cast h

theorem cap2_le {T Z : ℝ} {k m E t u a b : ℕ} (hT : T = t / u) (hZ : Z = a / b) (t0 : 0 < t) (b0 : 0 < b)
    (h : u ^ k * a ^ m ≤ 2 ^ E * (t ^ k * b ^ m)) : T⁻¹ ^ k * Z ^ m ≤ 2 ^ E := by
  subst hT hZ
  rw [inv_div, div_pow, div_pow, div_mul_div_comm, div_le_iff₀ (by positivity)]
  exact_mod_cast h

theorem tail_le {T Z : ℝ} {k m E t u a b : ℕ} (hT : T = t / u) (hZ : Z = a / b) (t0 : 0 < t) (b0 : 0 < b)
    (h : u ^ k * a ^ m * 2 ^ E ≤ t ^ k * b ^ m) : T⁻¹ ^ k * Z ^ m ≤ 1 / 2 ^ E := by
  subst hT hZ
  rw [inv_div, div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

/-- The exponents of 2 that bound the constants of the opened views. -/
def capOpen : Fin 7 → ℕ := ![1046, 1110, 1337, 1727, 2179, 2608, 2726]
/-- The exponents of 2 that bound the constants of the stopped views. -/
def capStop : Fin 5 → ℕ := ![500, 613, 885, 1670, 2150]

theorem capC_le_0 : Env.capC (openW 0) ≤ 2 ^ capOpen 0 := by
  rw [show openW 0 = ⟨5 / 128, 1 / 128, 5 / 128, 1 / 128, 11 / 256⟩ from rfl, show capOpen 0 = 1046 from rfl]
  exact cap_le (t := 11) (u := 256) (a := 684650022592) (b := 654552469785)
    (c := 228222566976) (d := 218184156595)
    (by norm_num) (by norm_num [Env.perZ, Env.chiZ, Env.crossFine, q])
    (by norm_num [Env.perR, Env.chiR, Env.crossFine, q]) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem capC_le_1 : Env.capC (openW 1) ≤ 2 ^ capOpen 1 := by
  rw [show openW 1 = ⟨13 / 512, 1 / 128, 13 / 512, 1 / 128, 7 / 256⟩ from rfl, show capOpen 1 = 1110 from rfl]
  exact cap_le (t := 7) (u := 256) (a := 7116960509696) (b := 6904198165033)
    (c := 7117123235584) (d := 6904198165033)
    (by norm_num) (by norm_num [Env.perZ, Env.chiZ, Env.crossFine, q])
    (by norm_num [Env.perR, Env.chiR, Env.crossFine, q]) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem capC_le_2 : Env.capC (openW 2) ≤ 2 ^ capOpen 2 := by
  rw [show openW 2 = ⟨9 / 1024, 1 / 128, 9 / 1024, 1 / 128, 19 / 2048⟩ from rfl, show capOpen 2 = 1337 from rfl]
  exact cap_le (t := 19) (u := 2048) (a := 1094685303232) (b := 1080277653385)
    (c := 9852380082112) (d := 9722498880465)
    (by norm_num) (by norm_num [Env.perZ, Env.chiZ, Env.crossFine, q])
    (by norm_num [Env.perR, Env.chiR, Env.crossFine, q]) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem capC_le_3 : Env.capC (openW 3) ≤ 2 ^ capOpen 3 := by
  rw [show openW 3 = ⟨1 / 512, 1 / 256, 1 / 512, 1 / 256, 17 / 8192⟩ from rfl, show capOpen 3 = 1727 from rfl]
  exact cap_le (t := 17) (u := 8192) (a := 4316940080) (b := 4282393087)
    (c := 64755751888) (d := 64235896305)
    (by norm_num) (by norm_num [Env.perZ, Env.chiZ, Env.crossFine, q])
    (by norm_num [Env.perR, Env.chiR, Env.crossFine, q]) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem capC_le_4 : Env.capC (openW 4) ≤ 2 ^ capOpen 4 := by
  rw [show openW 4 = ⟨3 / 8192, 1 / 256, 3 / 8192, 1 / 256, 25 / 65536⟩ from rfl, show capOpen 4 = 2179 from rfl]
  exact cap_le (t := 25) (u := 65536) (a := 1172753196896) (b := 1166662991821)
    (c := 10554968015456) (d := 10499966926389)
    (by norm_num) (by norm_num [Env.perZ, Env.chiZ, Env.crossFine, q])
    (by norm_num [Env.perR, Env.chiR, Env.crossFine, q]) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem capC_le_5 : Env.capC (openW 5) ≤ 2 ^ capOpen 5 := by
  rw [show openW 5 = ⟨5 / 65536, 1 / 256, 5 / 65536, 1 / 256, 21 / 262144⟩ from rfl, show capOpen 5 = 2608 from rfl]
  exact cap_le (t := 21) (u := 262144) (a := 46936375446208) (b := 46680054046295)
    (c := 234686886163904) (d := 233400270231475)
    (by norm_num) (by norm_num [Env.perZ, Env.chiZ, Env.crossFine, q])
    (by norm_num [Env.perR, Env.chiR, Env.crossFine, q]) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem capC_le_6 : Env.capC (openW 6) ≤ 2 ^ capOpen 6 := by
  rw [show openW 6 = ⟨13 / 262144, 1 / 256, 13 / 262144, 1 / 256, 27 / 524288⟩ from rfl, show capOpen 6 = 2726 from rfl]
  exact cap_le (t := 27) (u := 524288) (a := 487774435530368) (b := 485485526586567)
    (c := 812971043775872) (d := 809142544310945)
    (by norm_num) (by norm_num [Env.perZ, Env.chiZ, Env.crossFine, q])
    (by norm_num [Env.perR, Env.chiR, Env.crossFine, q]) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem capS_le_0 : Env.capS (stopTh 0) (stopTau 0) ≤ 2 ^ capStop 0 := by
  rw [show stopTh 0 = 5 / 64 from rfl, show stopTau 0 = 5 / 8 from rfl, show capStop 0 = 500 from rfl]
  exact cap2_le (t := 5) (u := 8) (a := 589823656) (b := 494444603)
    (by norm_num) (by norm_num [Env.crossR, q]) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem capS_le_1 : Env.capS (stopTh 1) (stopTau 1) ≤ 2 ^ capStop 1 := by
  rw [show stopTh 1 = 1 / 32 from rfl, show stopTau 1 = 15 / 64 from rfl, show capStop 1 = 613 from rfl]
  exact cap2_le (t := 15) (u := 64) (a := 588906159) (b := 519585854)
    (by norm_num) (by norm_num [Env.crossR, q]) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem capS_le_2 : Env.capS (stopTh 2) (stopTau 2) ≤ 2 ^ capStop 2 := by
  rw [show stopTh 2 = 1 / 128 from rfl, show stopTau 2 = 29 / 512 from rfl, show capStop 2 = 885 from rfl]
  exact cap2_le (t := 29) (u := 512) (a := 4706399645) (b := 4257251836)
    (by norm_num) (by norm_num [Env.crossR, q]) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem capS_le_3 : Env.capS (stopTh 3) (stopTau 3) ≤ 2 ^ capStop 3 := by
  rw [show stopTh 3 = 1 / 4096 from rfl, show stopTau 3 = 29 / 16384 from rfl, show capStop 3 = 1670 from rfl]
  exact cap2_le (t := 29) (u := 16384) (a := 2392422563) (b := 2178908420)
    (by norm_num) (by norm_num [Env.crossR, q]) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem capS_le_4 : Env.capS (stopTh 4) (stopTau 4) ≤ 2 ^ capStop 4 := by
  rw [show stopTh 4 = 1 / 32768 from rfl, show stopTau 4 = 29 / 131072 from rfl, show capStop 4 = 2150 from rfl]
  exact cap2_le (t := 29) (u := 131072) (a := 172258225595) (b := 156914927908)
    (by norm_num) (by norm_num [Env.crossR, q]) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem capC_le (j : Fin 7) : Env.capC (openW j) ≤ 2 ^ capOpen j := by
  fin_cases j
  exacts [capC_le_0, capC_le_1, capC_le_2, capC_le_3, capC_le_4, capC_le_5, capC_le_6]

theorem capS_le (j : Fin 5) : Env.capS (stopTh j) (stopTau j) ≤ 2 ^ capStop j := by
  fin_cases j
  exacts [capS_le_0, capS_le_1, capS_le_2, capS_le_3, capS_le_4]

/-- The chance that more than 160 coefficients are opened whole is below `2^-253`. -/
theorem tailS_le : Env.tailS tailLa ≤ 1 / 2 ^ 253 :=
  tail_le (t := 15) (u := 2) (a := 18464757) (b := 16760834) (by norm_num [tailLa])
    (by norm_num [tailLa, Env.crossR, q]) (by norm_num) (by norm_num) (by decide +kernel)

theorem tailSmall : 1 ≤ tailLa ∧ Env.tailS tailLa ≤ 1 / 2 ^ 210 :=
  ⟨by norm_num [tailLa], tailS_le.trans (by norm_num)⟩

/-- The values of the squared envelopes at 0 raise a part by a factor of at most 2. -/
theorem top_le {w : Env.Weights} (h : w.Ok) : topZ w ^ 1280 * topR w ^ 1536 ≤ 2 := by
  have z0 := (topZ_pos h).le
  have r0 := (topR_pos h).le
  obtain ⟨t0, t1, s0, s1, u0, u1, v0, v1, -⟩ := h
  have q0 : (0 : ℝ) < q := by norm_num [q]
  have hz : topZ w ≤ 1 + 1 / q := by
    unfold topZ
    gcongr
    nlinarith
  have hr : topR w ≤ 1 + 1 / q := by
    unfold topR
    gcongr
    nlinarith
  calc topZ w ^ 1280 * topR w ^ 1536 ≤ (1 + 1 / q) ^ 1280 * (1 + 1 / q) ^ 1536 := by gcongr
    _ = ((q + 1 : ℕ) : ℝ) ^ 2816 / (q : ℝ) ^ 2816 := by
        rw [← pow_add, ← div_pow]
        congr 1
        push_cast
        field_simp
    _ ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        exact_mod_cast (by decide +kernel : (q + 1) ^ 2816 ≤ 2 * q ^ 2816)

end Nunatak.Band.Mean
