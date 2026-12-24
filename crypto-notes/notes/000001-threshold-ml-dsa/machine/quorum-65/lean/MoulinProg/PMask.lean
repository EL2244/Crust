import MoulinProg.PWordsB
/-! The packed deal: targets and masks of full degree. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {sx : Vec} (bs : Bnd sx 256) (ss : sx.size < 2 ^ 40)
theorem unit_at {c k u e : Nat} (h1 : 256 ≤ k * c) (he : e < 256) : (k * (c * u + e % c) + e / c) / k / c = u ∧
    c * ((k * (c * u + e % c) + e / c) % k) + (k * (c * u + e % c) + e / c) / k % c = e ∧ e / c < k ∧ e % c < c := by
  have hc : 0 < c := Nat.pos_of_ne_zero fun z => by rw [z] at h1; omega
  have a : e / c < k := Index.div_lt_of_lt_mul' (by rw [Nat.mul_comm]; omega)
  have b := Nat.mod_lt e hc
  rw [Index.divmod_div _ a, Index.divmod_mod _ a, Index.divmod_div _ b, Index.divmod_mod _ b]
  exact ⟨rfl, Nat.div_add_mod e c, a, b⟩
theorem unit_back {c k : Nat} (hc : 0 < c) (x : Nat) :
    k * (c * (x / k / c) + (c * (x % k) + x / k % c) % c) + (c * (x % k) + x / k % c) / c = x := by
  have b := Nat.mod_lt (x / k) hc
  rw [Index.divmod_div _ b, Index.divmod_mod _ b, Nat.div_add_mod, Nat.div_add_mod]
theorem inv256 : 3553354140 = (sc Fields.P * ((2 : FP) ^ 8)⁻¹).val := by
  have h : (2 : FP) ^ 8 ≠ 0 := by decide +kernel
  have e : sc Fields.P * ((2 : FP) ^ 8)⁻¹ = 2 ^ 36 := by
    rw [sc_P, show (2 : FP) ^ 44 = 2 ^ 36 * 2 ^ 8 by decide +kernel, Lean.Grind.Semiring.mul_assoc, Lean.Grind.Field.mul_inv_cancel h,
      Lean.Grind.Semiring.mul_one]
  rw [e]; decide +kernel
include bs ss
theorem pmix_spec {tg c k nu : Nat} {f : Nat → FP} (h1 : 256 ≤ k * c) (h2 : k ≤ 63) (h3 : c ≤ 256) (h4 : nu ≤ 2 ^ 17) (hf : W8 sx tg (k * (c * nu)) f) :
    j_pmix.Does O [tg, c, k, nu] [sx] fun _ out => But (Ico tg (tg + 8 * (k * (c * nu)))) sx (out 0) ∧
      W8 (out 0) tg (k * (c * nu)) fun x => Packed.mix 8 ((2 : FP) ^ 8)⁻¹ (fun e => f (k * (c * (x / k / c) + e % c) + e / c)) (c * (x % k) + x / k % c) := by
  have hc : 0 < c := Nat.pos_of_ne_zero fun z => by rw [z] at h1; omega
  have sf := hf.1
  obtain ⟨M, hM⟩ : ∃ M : Nat → FP, M = fun x => Packed.mix 8 ((2 : FP) ^ 8)⁻¹ (fun e => f (k * (c * (x / k / c) + e % c) + e / c))
    (c * (x % k) + x / k % c) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Nat → Nat → Nat → FP, V = fun u e x => if x / k / c < u ∨ x / k / c = u ∧ c * (x % k) + x / k % c < e then M x else f x := ⟨_, rfl⟩
  have lt : ∀ u e, u < nu → e < 256 → k * (c * u + e % c) + e / c < k * (c * nu) := fun u e hu he =>
    Index.divmod_lt (unit_at (u := u) h1 he).2.2.1 (Index.divmod_lt (Nat.mod_lt _ hc) hu)
  rw [← hM]
  vc_start
  vc_for But (Ico tg (tg + 8 * (k * (c * nu)))) sx₀ sx ∧ Wd 8 sx tg (k * (c * nu)) (V u 0)
  · exact ⟨but_refl bs, (w8_iff.1 hf).congr fun x _ => by simp [hV]⟩
  · obtain ⟨i1, i2⟩ := inv
    have bb := i1.bnd
    vc_for ∀ j, j < e → rd a j = (f (k * (c * u + j % c) + j / c)).val
    · exact nofun
    · have l := lt u e hi_u hi_e
      have l1 : c * u + e % c ≤ k * (c * u + e % c) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero fun z => by rw [z] at h1; omega)
      vc
      intro j hj
      by_cases q : j = e
      · subst q
        rw [rd_wr_same (by omega), h_load64.1, le_slice_zero (Nat.le_refl _), wd_get i2 l, hV]
        simp only [(unit_at h1 hi_e).1]
        rw [if_neg (by omega)]
      · rw [rd_wr_ne q]; exact inv j (by omega)
    have ha : IsV a (1 * 256) fun j => f (k * (c * u + j % c) + j / c) := ⟨sz_a, inv⟩
    vc_call (had_spec O ha (by omega))
    vc_call (args (xs' := [3553354140, 16291530649]) (vscale_spec O Md.P h_j_had inv256) rfl)
    have hA : ∀ j, j < 256 → rd a j = (M (k * (c * u + j % c) + j / c)).val := fun j hj => by
      rw [h_j_vscale.get (by omega), hM]
      simp only [(unit_at h1 hj).1, (unit_at h1 hj).2.1, Packed.mix, Nat.div_one, Nat.one_mul, Nat.mod_one, Nat.add_zero]
      rw [if_pos (by omega)]
    vc_for But (Ico tg (tg + 8 * (k * (c * nu)))) sx_0 sx ∧ Wd 8 sx tg (k * (c * nu)) (V u e)
    · exact ⟨i1, i2⟩
    · obtain ⟨j1, j2⟩ := inv
      have bb := j1.bnd
      have l := lt u e hi_u hi_e
      have l1 : c * u + e % c ≤ k * (c * u + e % c) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero fun z => by rw [z] at h1; omega)
      have e1 := hA e hi_e
      have := Nat.zero_le (e / c)
      have := md_lt Md.P (M (k * (c * u + e % c) + e / c))
      vc
      have k1 := but_splice (o := tg + 8 * (k * (c * u + e % c) + e / c)) bb h_j_st8.2.1 (by omega)
      rw [sz_sx'] at k1
      refine ⟨but_trans j1 k1 fun x hx => by unfold Ico at *; omega,
        (wd_put j2 l k1 ((le_put sz_sx' (by omega)).trans (h_j_st8.2.2.trans e1))).congr fun x _ => ?_⟩
      split
      · next q => subst q; simp only [hV, (unit_at h1 hi_e).1, (unit_at h1 hi_e).2.1]; rw [if_pos (by simp)]
      · next q =>
        have : ¬ (x / k / c = u ∧ c * (x % k) + x / k % c = e) := fun z => q (by rw [← z.1, ← z.2, unit_back hc])
        simp only [hV]
        congr 1; exact propext (by omega)
    · vc
      refine ⟨inv.1, inv.2.congr fun x _ => ?_⟩
      simp only [hV]
      by_cases q : x / k / c = u ∧ 256 ≤ c * (x % k) + x / k % c
      · rw [if_neg (by omega), if_pos (by omega), hM]
        simp only [Packed.mix]
        rw [if_neg (by omega), unit_back hc]
      · congr 1; exact propext (by omega)
  · vc
    refine ⟨inv.1, w8_iff.2 (inv.2.congr fun x hx => ?_)⟩
    have : x / k / c < nu := Index.div_lt_of_lt_mul' (Index.div_lt_of_lt_mul' hx)
    simp only [hV]; rw [if_pos (.inl this)]
omit bs ss in
theorem skip_eq {l : List Place} {i : Place} (hn : l.Nodup) (hi : i ∈ l) :
    l.filter (· ≠ i) = (List.range (l.length - 1)).map fun j => l[if j < l.idxOf i then j else j + 1]! := by
  have e : l.filter (· ≠ i) = l.eraseIdx (l.idxOf i) := by
    rw [← List.erase_eq_eraseIdx_of_idxOf rfl, hn.erase_eq_filter]; congr 1; funext j; simp [bne]; by_cases h : j = i <;> simp [h]
  have p := List.idxOf_lt_length_of_mem hi
  rw [e]
  refine List.ext_getElem (by simp [List.length_eraseIdx, p]) fun j a b => ?_
  rw [List.length_eraseIdx, if_pos p] at a
  rw [List.getElem_eraseIdx, List.getElem_map, List.getElem_range]
  split
  · rw [getElem!_pos l j (by omega)]
  · rw [getElem!_pos l (j + 1) (by omega)]
theorem pmask0 {R : Par} {i : Place} {hd : Vec} (hh : Params R i hd) (hn : R.places.Nodup) (hl : R.places.length ≤ 128)
    (h128 : ∀ j ∈ R.places, j.val < 128) {v ow tg f k nd lim : Nat} {st : Place → Nat → FP} {tf : Nat → FP} (h1 : 1 ≤ k) (h2 : k ≤ 63) (h3 : nd ≤ 2 ^ 20)
    (h4 : lim ≤ nd) (hv : W8 sx v (nd * R.places.length) fun x => if R.places[x % R.places.length]! = i then 0
      else st R.places[x % R.places.length]! (x / R.places.length)) (ht : W8 sx tg (k * lim) tf)
    (h5 : ow + 8 * nd ≤ tg) (h6 : tg + 8 * (k * lim) ≤ v) (h7 : v + 8 * (nd * R.places.length) ≤ f) (h8 : f + 8 * (nd * (k - 1)) ≤ sx.size) :
    j_pmask.Does O [v, ow, tg, f, R.places.length, k, nd, lim] [sx, hd] fun _ out =>
      But (fun x => Ico ow (ow + 8 * nd) x ∨ Ico f (f + 8 * (nd * (k - 1))) x) sx (out 0) ∧
      W8 (out 0) ow nd (fun d => maskPoly ptP slP R.places i (st · d) (if d < lim then tf (k * d) else 0) (ptP i)) ∧
      W8 (out 0) f (nd * (k - 1)) fun x => maskPoly ptP slP R.places i (st · (x / (k - 1))) (if x / (k - 1) < lim then tf (k * (x / (k - 1))) else 0)
        (slP (x % (k - 1) + 1)) - if x / (k - 1) < lim then tf (k * (x / (k - 1)) + (x % (k - 1) + 1)) else 0 := by
  letI : Inhabited (Place ⊕ Nat) := ⟨.inr 0⟩
  have hp := Md.P
  have sh := hh.size
  have bh := hh.bnd
  have p10 := hh.par.2.2.2.2.2.2.2.2
  have p2 := hh.par.2.1
  have pm : R.places.idxOf i < R.places.length := List.idxOf_lt_length_of_mem hh.me
  have pa : ∀ k, k < R.places.length → rd hd (16 + k) % 128 + 1 = (ptP R.places[k]!).val := fun k hk => by rw [place_at hh hk]; exact pt_val hp _
  have pe : ∀ k, k < R.places.length → k ≠ R.places.idxOf i → R.places[k]! ≠ i := fun k hk c e => c ((pos_eq hn hh.me hk).1 e)
  obtain ⟨G, hG⟩ : ∃ G, G = Packed.both (R.places.filter (· ≠ i)) 1 := ⟨_, rfl⟩
  have dG : Distinct (Packed.pts ptP slP) G := hG ▸ Packed.Sep.distinct (S := R.places) (κ := 1) ⟨distinct_pt hp hn (.inl h128),
    fun a ha b hb _ => by omega, fun j _ h hh => by rw [show h = 0 by omega]; exact placePt_ne (by decide) j⟩
    (hn.sublist List.filter_sublist) List.filter_sublist.subset (Nat.le_refl _)
  have mp : ∀ (u : Place → FP) (t0 y : FP), maskPoly ptP slP R.places i u t0 y = interp (Packed.pts ptP slP) G (Sum.elim u fun _ => t0) y :=
    fun _ _ _ => hG ▸ rfl
  rw [skip_eq hn hh.me] at hG
  have lG : G.length = R.places.length := by rw [hG, Packed.length_both]; simp; omega
  have g1 : ∀ j, j < R.places.length - 1 → G[j]! = .inl R.places[if j < R.places.idxOf i then j else j + 1]! := fun j hj => by
    rw [getElem!_pos G j (by omega)]; subst hG; simp [Packed.both, List.getElem_append_left, hj]
  have g2 : G[R.places.length - 1]! = .inr 0 := by
    rw [getElem!_pos G _ (by omega)]; subst hG; simp [Packed.both]
  clear hG
  simp only [mp]
  rw [← p10] at pm pe g1
  obtain ⟨T, hT⟩ : ∃ T : Nat → Nat → FP, T = fun d g => if d < lim then tf (k * d + g) else 0 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Nat → FP → FP, Z = fun d => interp (Packed.pts ptP slP) G (Sum.elim (st · d) fun _ => T d 0) := ⟨_, rfl⟩
  obtain ⟨yp, hy⟩ : ∃ yp : Nat → FP, yp = fun g => if g = 0 then ptP i else slP g := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Nat → Prop, q = fun x => Ico ow (ow + 8 * nd) x ∨ Ico f (f + 8 * (nd * (k - 1))) x := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Nat → Nat, B = fun x => (Z (x / (k - 1)) (slP (x % (k - 1) + 1)) - T (x / (k - 1)) (x % (k - 1) + 1)).val := ⟨_, rfl⟩
  rw [← hq]
  have sv := hv.1
  have pP : Fields.P = 16291530649 := rfl
  generalize R.places.length = m at *
  vc_start
  vc_for (∀ j', j' < j → rd x j' = (ptP R.places[if j' < rd hd 10 then j' else j' + 1]!).val) ∧ rd x (m - 1) = 0
  · exact ⟨nofun, rd_zeros⟩
  · have : (if j < rd hd 10 then j else j + 1) < m := by split <;> omega
    vc
    refine ⟨fun j' hj => ?_, by rw [rd_wr_ne (by omega)]; exact inv.2⟩
    by_cases c : j' = j
    · subst c; rw [rd_wr_same (by omega)]; exact pa _ this
    · rw [rd_wr_ne c]; exact inv.1 j' (by omega)
  have hx : IsPts (slice x 0 m) (Packed.pts ptP slP) G := ⟨by rw [lG]; exact size_slice (by omega), fun j hj => by
    rw [lG] at hj
    rw [rd_slice_lt hj, Nat.zero_add]
    by_cases c : j = m - 1
    · rw [c, inv.2]; dsimp only; rw [g2]; rfl
    · rw [inv.1 j (by omega)]; dsimp only; rw [g1 j (by omega)]; rfl⟩
  vc_call (fun d t hd ht => args (xs' := [16291530649]) (dens_spec O hp (d := d) (t := t) hx dG hd ht (by omega)) rfl)
  · have hD := h_j_dens.1
    have sD : slice (splice (Lang.zeros 128) 0 d') 0 m = d' := slice_splice_same sz_d' (by simp; omega)
    vc_for Wts w 128 (Packed.pts ptP slP) G yp g
    · exact nofun
    · vc_call (fun w d x yn a b c e => args (xs' := [yn, 16291530649]) (numsN O hp dG (by omega) (yp g) w d x yn a b c e) rfl)
      · vc
        exact inv.push (by omega) (by omega) h_j_nums
      all_goals first
        | omega
        | exact hx
        | exact hD
        | (rw [sD]; exact hD)
        | (rw [size_slice (by omega)]; omega)
        | (simp only [hy]; split
           · rw [p2]; exact pt_val hp _
           · next c => rw [slP, val_nat (by unfold Index.sl; split <;> omega), Index.sl, if_neg c])
    · have W := inv
      unfold Wts at W
      rw [lG] at W
      vc_for But q sx₀ sx ∧ Cells sx ow (fun d => (Z d (ptP i)).val) (· < n) ∧ Cells sx f B (· < (k - 1) * n) ∧ Bnd y Fields.P ∧ Bnd t Fields.P
      · exact ⟨but_refl bs, nofun, nofun, Bnd.zeros (by decide), Bnd.zeros (by decide)⟩
      · obtain ⟨i1, i2, i3, i4, i5⟩ := inv
        have bb := i1.bnd
        have rl := row_le (n := m) hi_n
        have rk := row_le (n := k - 1) hi_n
        have v1 := wd_but (w8_iff.1 hv) i1 fun x a b => by rw [hq]; unfold Ico; omega
        have t1 := wd_but (w8_iff.1 ht) i1 fun x a b => by rw [hq]; unfold Ico; omega
        vc_call (fun a s ha e => ldN O hp _ m v (nd * m) (m * n) sx a s ha v1 bb rl e (by omega))
        · have r0 : ∀ j, j < m → j ≠ rd hd 10 → rd (splice row 0 row') j = (st R.places[j]! n).val := fun j hj c => by
            rw [rd_splice_in (by omega) (by omega) (by omega), Nat.sub_zero, h_j_ld.get hj]
            simp only [Index.divmod_div _ hj, Index.divmod_mod _ hj]
            rw [if_neg (pe j hj c)]
          generalize er : splice row 0 row' = rw at *
          have sr : rw.size = 128 := by rw [← er]; simpa using sz_row
          vc_cut Bnd t Fields.P ∧ ∀ g, g < k → rd t g = (T n g).val
          · vc_split
            · have cl := row_le (n := k) hc
              rw [Nat.mul_comm lim k] at cl
              vc_call (fun a s ha e => ldN O hp _ k tg (k * lim) (k * n) sx a s ha t1 bb cl e (by omega))
              · vc
                refine ⟨i5.splice h_j_ld.bnd, fun g hg => ?_⟩
                rw [rd_splice_in (by omega) (by omega) (by omega), Nat.sub_zero, h_j_ld.get hg, hT]; simp only [if_pos hc]
              all_goals first | omega | rfl | exact size_slice (by omega)
            · vc
              exact ⟨Bnd.zeros (by decide), fun g _ => by rw [rd_zeros, hT]; simp only [if_neg hc, val_zero]⟩
          obtain ⟨t2, t3⟩ := hcut
          vc_for Bnd y Fields.P ∧ ∀ j', j' < j → rd y j' = (st R.places[if j' < rd hd 10 then j' else j' + 1]! n).val
          · exact ⟨i4, nofun⟩
          · have a1 : (if j < rd hd 10 then j else j + 1) < m := by split <;> omega
            have e := r0 _ a1 (by split <;> omega)
            vc
            refine ⟨inv.1.wr (by rw [e]; exact val_lt _), fun j' hj => ?_⟩
            by_cases c : j' = j
            · subst c; rw [rd_wr_same (by omega), e]
            · rw [rd_wr_ne c]; exact inv.2 j' (by omega)
          vc_step
          have y1 : Bnd (wr y (m - 1) (rd t 0)) Fields.P := inv.1.wr (t2 0)
          have y2 : ∀ j, j < m → rd (wr y (m - 1) (rd t 0)) j = (Sum.elim (st · n) (fun _ => T n 0) G[j]!).val := fun j hj => by
            by_cases c : j = m - 1
            · rw [c, rd_wr_same (by omega), g2, t3 0 (by omega)]; rfl
            · rw [rd_wr_ne c, inv.2 j (by omega), g1 j (by omega)]; rfl
          generalize ey : wr y (m - 1) (rd t 0) = yy at *
          have sy : yy.size = 128 := by rw [← ey]; simpa using sz_y
          have dt : ∀ g, g < k → j_dot1.Does O [0, 1, 16291530649] [slice w (128 * g) m, yy] fun r _ => r = (Z n (yp g)).val := fun g hg =>
            (dotN O hp m _ _ _ yy (W g hg) y1 (by omega) (by omega) y2 (by omega)).mono fun r _ h => by rw [h, hZ, ← lG, lsum_lag]
          vc_call (show j_dot1.Does O [0, 1, 16291530649] [slice w 0 m, yy] fun r _ => r = (Z n (ptP i)).val by simpa [hy] using dt 0 (by omega))
          have := md_lt hp (Z n (ptP i))
          vc_step
          have k1 := but_splice (o := ow + 8 * n) bb h_j_st8.2.1 (by omega)
          rw [sz_sx'] at k1
          have l1 := but_st8 i1 sz_sx' h_j_st8.2.1 (y := ow + 8 * n) (by omega) fun x a b => by rw [hq]; left; unfold Ico; omega
          have l2 : Cells _ ow _ (· < n + 1) := i2.put sz_sx' (by omega) (h_j_st8.2.2.trans h_j_dot1) fun x hx => by omega
          have l3 := i3.but k1 fun x k a b => by unfold Ico; omega
          generalize splice sx (ow + 8 * n) sx' = s1 at *
          have z1 := l1.size
          vc_for But q sx_0 sx ∧ Cells sx ow (fun d => (Z d (ptP i)).val) (· < n + 1) ∧ Cells sx f B (· < (k - 1) * n + g - 1)
          · exact ⟨l1, l2, l3.mono fun x hx => by omega⟩
          · obtain ⟨j1, j2, j3⟩ := inv
            have bb := j1.bnd
            vc_call (dt g hi_g)
            vc_call (fun a b ha hb => args (xs' := [a, b, 16291530649]) (j_sub.spec O a b hp ha hb) rfl)
            · have := h_j_sub.1
              vc
              have k1 := but_splice (o := f + 8 * ((k - 1) * n + g - 1)) bb h_j_st8.2.1 (by omega)
              rw [sz_sx'] at k1
              refine ⟨but_st8 j1 sz_sx' h_j_st8.2.1 (by omega) fun x a b => by rw [hq]; right; unfold Ico; omega,
                j2.but k1 fun x k a b => by unfold Ico; omega, j3.put sz_sx' (by omega) ?_ fun x hx => by omega⟩
              have g0 : g - 1 < k - 1 := by omega
              rw [h_j_st8.2.2, hB, show (k - 1) * n + g - 1 = (k - 1) * n + (g - 1) by omega]
              simp only [Index.divmod_div _ g0, Index.divmod_mod _ g0, show g - 1 + 1 = g by omega]
              rw [← val_nat h_j_sub.1, h_j_sub.2, h_j_dot1, t3 g hi_g, nat_val, nat_val, hy]
              simp only [if_neg (show ¬ g = 0 by omega)]
            all_goals first | exact t2 _ | (rw [h_j_dot1]; exact val_lt _)
          · vc
            exact ⟨inv.1, inv.2.1, inv.2.2.mono fun x hx => by rw [Nat.mul_succ] at hx; omega, y1, t2⟩
        all_goals first | omega | rfl | exact size_slice (by omega)
      · vc
        obtain ⟨i1, i2, i3, -⟩ := inv
        have z := i1.size
        refine ⟨i1, ⟨by omega, fun d h => by rw [i2 d h, hZ, hT]; rfl⟩, by omega, fun x h => ?_⟩
        rw [i3 x (Nat.mul_comm nd _ ▸ h), hB, hZ, hT]; rfl
  all_goals first | omega | (rw [size_slice (by simp; omega)]; omega)
theorem pmask_spec {R : Par} {i : Place} {hd : Vec} (hh : Params R i hd) (hn : R.places.Nodup) (hl : R.places.length ≤ 128)
    (h128 : ∀ j ∈ R.places, j.val < 128) {v ow tg f k nd lim : Nat} {st : Place → Nat → FP} {t : Nat → FP} (h1 : 1 ≤ k) (h2 : k ≤ 63) (h3 : nd ≤ 2 ^ 20)
    (h4 : lim ≤ nd) (hv : W8 sx v (nd * R.places.length) fun x => if R.places[x % R.places.length]! = i then 0
      else st R.places[x % R.places.length]! (x / R.places.length)) (ht : W8 sx tg (k * lim) t)
    (h5 : ow + 8 * nd ≤ tg) (h6 : tg + 8 * (k * lim) ≤ v) (h7 : v + 8 * (nd * R.places.length) ≤ f) (h8 : f + 8 * (nd * (k - 1)) ≤ sx.size) :
    j_pmask.Does O [v, ow, tg, f, R.places.length, k, nd, lim] [sx, hd] fun _ out =>
      But (fun x => Ico ow (ow + 8 * nd) x ∨ Ico f (f + 8 * (nd * (k - 1))) x) sx (out 0) ∧
      W8 (out 0) ow nd (fun d => maskPoly ptP slP R.places i (st · d) (if d < lim then t (k * d) else 0) (ptP i)) ∧
      W8 (out 0) f (nd * (k - 1)) fun x => maskPoly ptP slP R.places i (st · (x / (k - 1))) (if x / (k - 1) < lim then t (k * (x / (k - 1))) else 0)
        (slP (x % (k - 1) + 1)) - if x / (k - 1) < lim then t (k * (x / (k - 1)) + (x % (k - 1) + 1)) else 0 :=
  pmask0 O bs ss hh hn hl h128 h1 h2 h3 h4 hv ht h5 h6 h7 h8
end Threshold.JPf.Pk
