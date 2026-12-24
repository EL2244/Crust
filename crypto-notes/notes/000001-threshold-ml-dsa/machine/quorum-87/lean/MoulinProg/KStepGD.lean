import MoulinProg.KStepGC
/-! Key generation: the relations of rounds 10 to 16. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {R : Par} {i : Place} {hd px a d z g : Vec} {sh : Val → FP} {cs : List Common} (hg : R.kind = .keygen) (hh : HdrK R i hd px a) (hd' : IsD R d)
  (sz : z.size = 8064) (sg : g.size = 3840)
include hg hh hd' sz sg
theorem form7 (hk : KeepG R cs sh 18321 38099 a) (hr : RestG sh (R.zp cs) 7 a) :
    j_keyForm.Does O [7] [a, z, g, px, d] fun _ out => FormedG R cs sh 8 18321 38099 38191 0 0 a (out 0) := by
  obtain ⟨sd, d1, d3, d4, d5, d6, d11⟩ := dG hg hd'
  obtain ⟨hw, s1, s2, ba, p1, p2, bp⟩ := sizeG hg hh
  obtain ⟨-, hB, -, hX, hY, hZ, hN, -⟩ := placesG hg
  have ok := hh.ok
  vc_start
  vc_split
  · omega
  vc_split
  · omega
  vc_split
  rotate_left
  · omega
  vc_call less_last O hg hh hd' (G := less1 sh (R.zp cs)) (t := 4) (mk := 4714) (rl := 38007) (.inl ⟨rfl, by decide⟩) (by decide)
    (by decide) ⟨size_zeros, size_zeros⟩ (by decide) (hr.one (by decide) (by decide))
    (wireG hg ok hk (t0 := 34857) (c := 1564) (j := 3242) (k := 3150) (m := 92) (by decide) (by decide) (by decide) (by decide)) (fun _ => rfl)
  obtain ⟨o1, f, f', l1, -, l3⟩ := h_j_keyLess
  have e1 := o1.1
  have bl : Bnd lt 16291530649 := IsV.bnd (isP_iff.1 l1)
  vc_for Only a₀ a [(1295664, 1296400)] ∧ W8 a 1295664 c fun k => (less1 sh (R.zp cs) k 5).1 0
  · exact ⟨Only.refl o1.2.1 _, by omega, nofun⟩
  · vc_call j_st8.spec O _ _ (size_slice (by omega)) (by have := bl (24 * c); omega)
    vc
    obtain ⟨o2, v2⟩ := W8.put1 (o := 1295664 + 8 * c) (v := (less1 sh (R.zp cs) c 5).1 0) inv.1.2.1 h_j_st8
      ((l1.2 _ (by omega)).trans (congrArg (·.val) (l3 c hi_c 0 (by dsimp only; decide)).1)) (by omega)
    refine ⟨inv.1.step o2 ?_, (o2.w8 inv.2 ?_).glue (v2.cong fun k hk => by rw [show k = 0 by omega]; rfl) (by omega)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]; omega
  vc
  have O2 := ((Only.refl ba [(1357064, 1413128), (1295664, 1296400)]).step o1 (by decide)).step inv.1 (by decide)
  refine ⟨(Only.refl ba _).step O2 (by decide), hk.only O2 (by decide) (by decide), fun n h1 h2 _ => ?_,
    fun _ _ => O2.w8 (hr.bits (by decide) (by decide)) (by decide), nofun, fun _ _ => O2.w8 (hr.gam (by decide) (by decide)) (by decide), nofun, nofun, nofun⟩
  refine (inv.2.each (k := n - 38099) (by omega) (by omega)).cong fun _ _ => ?_
  rw [← (linK cs sh hg ok).2.2.2.1 (n - 38099) (by omega), show 38099 + (n - 38099) = n by omega]
theorem form8 (hk : KeepG R cs sh 18321 38191 a) (hr : RestG sh (R.zp cs) 8 a) (hΓ : W8 a 38912 128 (gamV sh (R.zp cs)))
    (hp : ∀ n, n < 73 → rd px (292896 + n) = pickK (R.zp cs) n) :
    j_keyForm.Does O [8] [a, z, g, px, d] fun _ out => FormedG R cs sh 9 18321 38191 38264 0 0 a (out 0) := by
  obtain ⟨sd, d1, d3, d4, d5, d6, d11⟩ := dG hg hd'
  obtain ⟨hw, s1, s2, ba, p1, p2, bp⟩ := sizeG hg hh
  obtain ⟨-, hB, -, hX, hY, hZ, hN, -⟩ := placesG hg
  have ok := hh.ok
  have b0 := hr.bits (by decide) (by decide)
  have w0 : W8 a 1284104 65 (xK sh (R.zp cs)) :=
    wireG hg ok hk (t0 := 34857) (c := 1564) (j := 3242) (k := 1797) (m := 65) (by decide) (by decide) (by decide) (by decide)
  vc_start
  vc_split
  · omega
  vc_split
  · omega
  vc_split
  · omega
  vc_split
  rotate_left
  · omega
  vc_call key11_spec O hg hh hd' ((hΓ.part 0 1 _ (by decide) rfl).cong fun _ _ => by rw [Nat.zero_add]) (by rw [hZ]; exact w0)
    (by rw [hZ]; exact hr.gam (by decide) (by decide)) (by rw [hN]; exact b0) hp
  vc
  simp only [hZ] at h_j_key11
  obtain ⟨o1, v1⟩ := h_j_key11
  refine ⟨(Only.refl ba _).step o1 (by decide), hk.only o1 (by decide) (by decide), fun n h1 h2 _ => ?_,
    fun _ _ => o1.w8 b0 (by decide), nofun, nofun, nofun, nofun, nofun⟩
  refine (v1.each (k := n - 38191) (by omega) (by omega)).cong fun _ _ => ?_
  rw [← (linK cs sh hg ok).2.2.2.2.1 (n - 38191) (by omega), show 38191 + (n - 38191) = n by omega]
theorem form9 (hk : KeepG R cs sh 18321 38264 a) (hr : RestG sh (R.zp cs) 9 a) (hz : OpenedG z (R.zp cs) 38191 73)
    (hp : ∀ n, n < 73 → rd px (292896 + n) = pickK (R.zp cs) n) :
    j_keyForm.Does O [9] [a, z, g, px, d] fun _ out => FormedG R cs sh 10 20657 38264 40600 38264 2336 a (out 0) := by
  obtain ⟨sd, d1, d3, d4, d5, d6, d11⟩ := dG hg hd'
  obtain ⟨hw, s1, s2, ba, p1, p2, bp⟩ := sizeG hg hh
  obtain ⟨-, hB, -, hX, hY, hZ, hN, -⟩ := placesG hg
  have ok := hh.ok
  have b0 := hr.bits (by decide) (by decide)
  have w0 := (wireG hg ok hk (t0 := 29128) (c := 0) (j := 1564) (k := 0) (m := 1564) (x := 1223896) (by decide) (by decide) (by decide)
    (by decide)).cong (g := fun t => wireK sh (R.zp cs) t (29128 + t)) fun _ _ => by simp only [Nat.zero_add, Nat.add_zero]
  vc_start
  vc_split
  · omega
  vc_split
  · omega
  vc_split
  · omega
  vc_split
  · omega
  vc_split
  rotate_left
  · omega
  vc_call key12_spec O hg hh hd' (S := fun _ => (fun _ => 0, fun _ => 0)) IsSeg.start (hz.isP (m := 73) (by decide)) (by rw [hN]; exact b0)
    (by rw [hZ]; exact w0) hp
  simp only [hZ] at h_j_key12
  obtain ⟨o1, v1, g1⟩ := h_j_key12
  vc_call less_new O hg (hh.only o1) hd' (G := less2 sh (R.zp cs)) (L := 2336) (.inr ⟨rfl, by decide⟩) (by decide) (hk.only o1 (by decide) (by decide)) g1
    (by decide) (by decide) (by decide) fun k j b c => (prodLessK cs sh hg ok).2 0 k j (by decide) b c
  vc
  obtain ⟨o4, k4, g4⟩ := h_j_keyLess
  exact ⟨((Only.refl ba _).step o1 (by decide)).step o4 (by decide), k4, fun n h1 h2 h3 => by omega, nofun, nofun, nofun, fun _ _ => g4,
    fun _ _ => o4.w8 v1 (by decide), nofun⟩
theorem form12 {r t k T p L : Nat}
    (h : (r, t, k, T, p, L) ∈ [(10, 0, 0, 40600, 20657, 1168), (11, 1, 2336, 41768, 21825, 584), (12, 2, 3504, 42352, 22409, 292)])
    (hk : KeepG R cs sh p T a) (hr : RestG sh (R.zp cs) r a) :
    j_keyForm.Does O [r] [a, z, g, px, d] fun _ out => FormedG R cs sh (r + 1) (p + L) T (T + L) T L a (out 0) := by
  obtain ⟨sd, d1, d3, d4, d5, d6, d11⟩ := dG hg hd'
  obtain ⟨hw, s1, s2, ba, p1, p2, bp⟩ := sizeG hg hh
  obtain ⟨-, hB, -, hX, hY, hZ, hN, -⟩ := placesG hg
  have ok := hh.ok
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  have w := wireG hg ok hk (t0 := 38264) (c := 4806) (j := 4380) (k := k) (m := 146 * (segs 17 t - 1)) (by decide)
    (by rcases h with ⟨-, rfl, rfl, -⟩ | ⟨-, rfl, rfl, -⟩ | ⟨-, rfl, rfl, -⟩ <;> decide)
    (by rcases h with ⟨-, rfl, rfl, rfl, -⟩ | ⟨-, rfl, rfl, rfl, -⟩ | ⟨-, rfl, rfl, rfl, -⟩ <;> decide) rfl
  have hP := (prodLessK cs sh hg ok).2 (t + 1)
  rw [show pr2 (t + 1) = p by rcases h with ⟨-, rfl, -, -, rfl, -⟩ | ⟨-, rfl, -, -, rfl, -⟩ | ⟨-, rfl, -, -, rfl, -⟩ <;> rfl] at hP
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    vc_start
    vc_split
    · omega
    vc_split
    · omega
    vc_split
    · omega
    vc_split
    · omega
    vc_split
    · omega
    vc_split
    rotate_left
    · omega
    vc_call less_on O hg hh hd' (G := less2 sh (R.zp cs)) (.inr ⟨rfl, by decide⟩) (by decide) hk (by decide) ⟨size_zeros, size_zeros⟩ (by decide)
      (hr.two (by decide) (by decide)) w (fun _ => rfl) (by decide) rfl (by decide) fun k j b c => hP k j (by decide) b c
    vc
    obtain ⟨o4, k4, g4⟩ := h_j_keyLess
    exact ⟨(Only.refl ba _).step o4 (by decide), k4, fun n h1 h2 h3 => by omega, nofun, nofun, nofun, fun _ _ => g4,
      fun _ _ => o4.w8 (hr.con (by decide) (by decide)) (by decide), nofun⟩
theorem form13 (hk : KeepG R cs sh 22701 42644 a) (hr : RestG sh (R.zp cs) 13 a) :
    j_keyForm.Does O [13] [a, z, g, px, d] fun _ out => FormedG R cs sh 14 22847 42644 42646 0 0 a (out 0) := by
  obtain ⟨sd, d1, d3, d4, d5, d6, d11⟩ := dG hg hd'
  obtain ⟨hw, s1, s2, ba, p1, p2, bp⟩ := sizeG hg hh
  obtain ⟨-, hB, -, hX, hY, hZ, hN, -⟩ := placesG hg
  have ok := hh.ok
  vc_start
  vc_split
  · omega
  vc_split
  · omega
  vc_split
  · omega
  vc_split
  · omega
  vc_split
  · omega
  vc_split
  · omega
  vc_call less_last O hg hh hd' (G := less2 sh (R.zp cs)) (t := 3) (mk := 8894) (rl := 42352) (.inr ⟨rfl, by decide⟩) (by decide)
    (by decide) ⟨size_zeros, size_zeros⟩ (by decide) (hr.two (by decide) (by decide))
    (wireG hg ok hk (t0 := 38264) (c := 4806) (j := 4380) (k := 4088) (m := 292) (by decide) (by decide) (by decide) (by decide)) (fun _ => rfl)
  obtain ⟨o1, l1⟩ := h_j_keyLess
  have k1 := hk.only o1 (by decide) (by decide)
  vc_call key16_spec O hg (hh.only o1) hd' l1 (by rw [hZ]; exact o1.w8 (hr.con (by decide) (by decide)) (by decide)) (by rw [hB]; exact k1.B)
  vc
  simp only [hX, hY, hZ] at h_j_key16
  obtain ⟨o2, x2, y2, z2⟩ := h_j_key16
  refine ⟨((Only.refl ba _).step o1 (by decide)).step o2 (by decide),
    (k1.only o2 (by decide) (by decide)).grow x2 y2 (by decide) (by decide) (prodK cs sh hg ok).2.2.2.2,
    fun n h1 h2 _ => ?_, nofun, nofun, nofun, nofun, nofun, nofun⟩
  refine (z2.each (k := n - 42644) (by omega) (by omega)).cong fun _ _ => ?_
  rw [← (linK cs sh hg ok).2.2.2.2.2 (n - 42644) (by omega), show 42644 + (n - 42644) = n by omega]
end Threshold.JPf
