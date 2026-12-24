import MoulinProg.KStepGB
/-! Key generation: the relations of rounds 5 to 9. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {R : Par} {i : Place} {hd px a d z g : Vec} {sh : Val → FP} {cs : List Common} (hg : R.kind = .keygen) (hh : HdrK R i hd px a) (hd' : IsD R d)
theorem IsSeg.cong {lt eq : Vec} {c m n S S'} (h : IsSeg lt eq c m n S) (e : ∀ k, k < m → S k = S' k) : IsSeg lt eq c m n S' := by
  obtain ⟨f, g, a, b, h⟩ := h
  exact ⟨f, g, a, b, fun k hk => e k hk ▸ h k hk⟩
theorem IsSeg.start {n S} : IsSeg (zeros 3504) (zeros 3504) 3504 0 n S := ⟨fun _ => 0, fun _ => 0, IsV.zeros, IsV.zeros, nofun⟩
/-- The first c entries of z are the opened values from t on. -/
def OpenedG (z : Vec) (f : Nat → FP) (t c : Nat) : Prop := z.size = 9364 ∧ ∀ j, j < c → rd z j = (f (t + j)).val
theorem OpenedG.isP {f t c m} (h : OpenedG z f t c) (hm : m ≤ c ∧ m ≤ 9364) : IsP (slice z 0 m) m fun j => f (t + j) :=
  ⟨size_slice (by have := h.1; omega), fun k hk => by rw [rd_slice_lt hk, Nat.zero_add]; exact h.2 k (by omega)⟩
include hg hh hd'
theorem form2 (hk : KeepG R cs sh 9364 28092 a) (hr : RestG sh (R.zp cs) 2 a) (sz : z.size = 9364) (hG : Is g 5632 (pairK (R.zp cs))) :
    j_keyForm.Does O [2] [a, z, g, px, d] fun _ out => FormedG R cs sh 3 16036 28092 33030 31233 1797 a (out 0) := by
  obtain ⟨sd, d1, d3, d4, d5, d6, d11⟩ := dG hg hd'
  obtain ⟨hw, s1, s2, ba, p1, p2, bp⟩ := sizeG hg hh
  obtain ⟨-, hB, -, hX, hY, hZ, hN, -⟩ := placesG hg
  have ok := hh.ok
  have sg := hG.1
  have pk := prodK cs sh hg ok
  vc_start
  vc_split
  rotate_left
  · omega
  vc_call key5_spec O hg hh hd' (sh := sh) hG
    (by rw [hX]; exact (hk.x.part 0 7800 _ (by decide) rfl).cong fun n hn => by rw [Nat.zero_add, pk.1 n (by omega)])
    (by rw [hY]; exact (hk.y.part 0 7800 _ (by decide) rfl).cong fun n hn => by rw [Nat.zero_add, pk.1 n (by omega)])
  simp only [hX, hY, hZ] at h_j_key5
  obtain ⟨o1, v1, x1, y1, x2, y2⟩ := h_j_key5
  have e1 := o1.1
  have k1 := ((hk.only o1 (by decide) (by decide)).grow x1 y1 (by decide) (by decide) fun n hn => by
    have := pk.2.1 (n / 11) (n % 11) (by omega) (by omega)
    rwa [Nat.add_assoc, Nat.div_add_mod] at this).grow x2 y2 (by decide) (by decide) fun n hn => by
    have := pk.2.2.1 (n / 5) (n % 5) (by omega) (by omega)
    rwa [Nat.add_assoc, Nat.div_add_mod] at this
  vc_call submask_spec O o1.2.1 (by omega) (k1.B.part 98 2816 _ (by decide) (by omega)) (by omega) (fun _ => v1) (by omega)
  simp only [if_true] at h_j_submask
  obtain ⟨o2, v2⟩ := h_j_submask
  have e2 := o2.1
  have k2 := k1.only o2 (by decide) (by decide)
  vc_call submask_spec O (f := fun _ => 0) (keep := 0) o2.2.1 (by omega) (k2.B.part 2914 325 _ (by decide) (by omega)) (by omega) nofun (by omega)
  simp only [Nat.zero_ne_one, if_false] at h_j_submask
  obtain ⟨o3, v3⟩ := h_j_submask
  have k3 := k2.only o3 (by decide) (by decide)
  have O3 := (((Only.refl ba [(642728, 696104), (820304, 873680), (1147704, 1172832), (1260168, 1316232)]).step o1 (by decide)).step o2
    (by decide)).step o3 (by decide)
  have hh3 := hh.only O3
  have b3 := o3.w8 (o2.w8 (o1.w8 (hr.bits (by decide) (by decide)) (by decide)) (by decide)) (by decide)
  have w3 := (wireG hg ok k3 (t0 := 26528) (c := 0) (j := 1564) (k := 0) (m := 1564) (x := 1135192) (by decide) (by decide) (by decide)
    (by decide)).cong (g := fun t => wireK sh (R.zp cs) t (26528 + t)) fun _ _ => by simp only [Nat.zero_add, Nat.add_zero]
  vc_for IsSeg lt eq 3504 c (fun _ => 17) fun j => less1 sh (R.zp cs) j 0
  · exact IsSeg.start
  · vc_call keySeg_spec O hg hh3 hd' inv (by omega) hi_c (by decide) (by rw [hN]; exact b3) (by rw [hZ]; exact w3)
    vc
    exact h_j_keySeg.cong fun k _ => by
      split
      · subst_vars; simp only [less1, primeP]
      · rfl
  vc_call less_new O hg hh3 hd' (G := less1 sh (R.zp cs)) (L := 1472) (.inl ⟨rfl, by decide⟩) (by decide) k3 inv (by decide) (by decide) (by decide)
    fun k j b c => (prodLessK cs sh hg ok).1 0 k j (by decide) b c
  vc
  obtain ⟨o4, k4, g4⟩ := h_j_keyLess
  refine ⟨(Only.refl ba _).step (O3.step o4 (by decide)) (by decide), k4, fun n h1 h2 h3 => ?_, fun _ _ => o4.w8 b3 (by decide), fun _ _ => g4,
    nofun, nofun, nofun⟩
  obtain ⟨-, l1, l2, -⟩ := linK cs sh hg ok
  by_cases c : n < 30908
  · refine ((o4.w8 (o3.w8 v2 (by decide)) (by decide)).each (k := n - 28092) (by omega) (by omega)).cong fun _ _ => ?_
    rw [← l1 (n - 28092) (by omega), show 28092 + (n - 28092) = n by omega]
  · refine ((o4.w8 v3 (by decide)).each (k := n - 30908) (by omega) (by omega)).cong fun _ _ => ?_
    have := l2 (n - 30908) (by omega)
    rw [show 30908 + (n - 30908) = n by omega] at this
    rw [this]; grind
theorem form3 (hk : KeepG R cs sh 16036 33030 a) (hr : RestG sh (R.zp cs) 3 a) (sz : z.size = 9364) (sg : g.size = 5632)
    (hΓ : W8 a 30720 128 (gamV sh (R.zp cs))) :
    j_keyForm.Does O [3] [a, z, g, px, d] fun _ out => FormedG R cs sh 4 17027 33030 33831 33030 801 a (out 0) := by
  obtain ⟨sd, d1, d3, d4, d5, d6, d11⟩ := dG hg hd'
  obtain ⟨hw, s1, s2, ba, p1, p2, bp⟩ := sizeG hg hh
  obtain ⟨-, hB, -, hX, hY, hZ, hN, -⟩ := placesG hg
  have ok := hh.ok
  have w0 := (wireG hg ok hk (t0 := 31233) (c := 1564) (j := 3242) (k := 0) (m := 325) (x := 1172832) (by decide) (by decide) (by decide)
    (by decide)).cong (g := fun k => wireK sh (R.zp cs) (1564 + k) (31233 + k)) fun _ _ => by simp only [Nat.add_zero]
  vc_start
  vc_split
  · omega
  vc_split
  rotate_left
  · omega
  vc_split
  rotate_left
  · omega
  vc_call key6_spec O hg hh hd' hΓ (by rw [hZ]; exact w0)
  simp only [hX, hY, hZ] at h_j_key6
  obtain ⟨o1, x1, y1, v1⟩ := h_j_key6
  have k1 := (hk.only o1 (by decide) (by decide)).grow x1 y1 (by decide) (by decide) (prodK cs sh hg ok).2.2.2.1
  vc_call less_on O hg (hh.only o1) hd' (G := less1 sh (R.zp cs)) (t := 0) (L := 736) (mk := 1889) (rl := 31558) (.inl ⟨rfl, by decide⟩) (by decide) k1
    (by decide) ⟨size_zeros, size_zeros⟩ (by decide) (o1.seg (hr.one (by decide) (by decide)) (by decide))
    (wireG hg ok k1 (t0 := 31233) (c := 1564) (j := 3242) (k := 325) (m := 1472) (by decide) (by decide) (by decide) (by decide)) (fun _ => rfl)
    (by decide) (by decide) (by decide) fun k j b c => (prodLessK cs sh hg ok).1 1 k j (by decide) b c
  vc
  obtain ⟨o4, k4, g4⟩ := h_j_keyLess
  exact ⟨((Only.refl ba _).step o1 (by decide)).step o4 (by decide), k4, fun n h1 h2 h3 => by omega,
    fun _ _ => o4.w8 (o1.w8 (hr.bits (by decide) (by decide)) (by decide)) (by decide), fun _ _ => g4, fun _ _ => o4.w8 v1 (by decide), nofun, nofun⟩
theorem form6 {r t k T p L : Nat}
    (h : (r, t, k, T, p, L) ∈ [(4, 1, 1862, 33831, 17027, 368), (5, 2, 2598, 34199, 17395, 184), (6, 3, 2966, 34383, 17579, 92)])
    (hk : KeepG R cs sh p T a) (hr : RestG sh (R.zp cs) r a) (sz : z.size = 9364) (sg : g.size = 5632) :
    j_keyForm.Does O [r] [a, z, g, px, d] fun _ out => FormedG R cs sh (r + 1) (p + L) T (T + L) T L a (out 0) := by
  obtain ⟨sd, d1, d3, d4, d5, d6, d11⟩ := dG hg hd'
  obtain ⟨hw, s1, s2, ba, p1, p2, bp⟩ := sizeG hg hh
  obtain ⟨-, hB, -, hX, hY, hZ, hN, -⟩ := placesG hg
  have ok := hh.ok
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  have w := wireG hg ok hk (t0 := 31233) (c := 1564) (j := 3242) (k := k) (m := 92 * (segs 17 t - 1)) (by decide)
    (by rcases h with ⟨-, rfl, rfl, -⟩ | ⟨-, rfl, rfl, -⟩ | ⟨-, rfl, rfl, -⟩ <;> decide)
    (by rcases h with ⟨-, rfl, rfl, rfl, -⟩ | ⟨-, rfl, rfl, rfl, -⟩ | ⟨-, rfl, rfl, rfl, -⟩ <;> decide) rfl
  have hP := (prodLessK cs sh hg ok).1 (t + 1)
  rw [show pr1 (t + 1) = p by rcases h with ⟨-, rfl, -, -, rfl, -⟩ | ⟨-, rfl, -, -, rfl, -⟩ | ⟨-, rfl, -, -, rfl, -⟩ <;> rfl] at hP
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    vc_start
    vc_split
    · omega
    vc_split
    rotate_left
    · omega
    vc_split
    · omega
    vc_step
    vc_call less_on O hg hh hd' (G := less1 sh (R.zp cs)) (.inl ⟨rfl, by decide⟩) (by decide) hk (by decide) ⟨size_zeros, size_zeros⟩ (by decide)
      (hr.one (by decide) (by decide)) w (fun _ => rfl) (by decide) rfl (by decide) fun k j b c => hP k j (by decide) b c
    vc
    obtain ⟨o4, k4, g4⟩ := h_j_keyLess
    exact ⟨(Only.refl ba _).step o4 (by decide), k4, fun n h1 h2 h3 => by omega, fun _ _ => o4.w8 (hr.bits (by decide) (by decide)) (by decide),
      fun _ _ => g4, fun _ _ => o4.w8 (hr.gam (by decide) (by decide)) (by decide), nofun, nofun⟩
end Threshold.JPf
