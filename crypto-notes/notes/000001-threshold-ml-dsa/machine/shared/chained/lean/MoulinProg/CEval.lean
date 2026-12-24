import MoulinProg.CEvalA
/-! The vectors after the first fold. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
theorem piece_spec {D : RowD} {xs ys u sx tl l g gam q : Vec} {γ ℓ : EP} {j i0 B : Nat} {F F' : Nat → EP} (H : RowOk D sx tl q) (hγ : IsE XP gam γ)
    (hg : IsW g (scE * γ)) (hl : IsE XP l (scE * ℓ)) (hu : IsE XP u (scE * γ ^ (D.w0 + i0) * ℓ)) (hi : D.m * j < D.n → i0 = D.ι (D.m * j))
    (hj : j < 972) (hx : AccC xs B F (fun p => ℓ * D.x γ (D.m * j + p)) D.m 0) (hy : AccC ys B F' (fun p => ℓ * D.y (D.m * j + p)) D.m 0)
    (hB : B < 2 ^ 60) : j_piece.Does O [j, i0] [xs, ys, u, sx, tl, l, g, gam, q] fun _ out =>
      AccC (out 0) B F (fun p => ℓ * D.x γ (D.m * j + p)) D.m (8 * D.m) ∧ AccC (out 1) B F' (fun p => ℓ * D.y (D.m * j + p)) D.m (8 * D.m) ∧
        (out 2).size = 8 := by
  have su : u.size = 8 := hu.size8
  have sl : l.size = 8 := hl.size8
  have sg : gam.size = 8 := hγ.size8
  have sgm : g.size = 128 := hg.1
  have sxs := hx.1
  have sys := hy.1
  obtain ⟨p7, p8, p9, p11⟩ := H.par
  obtain ⟨z3, z4, z5, z6, z7⟩ := H.sizes
  have st := H.tail.1
  have sq : q.size = 128 := by obtain ⟨_, h, _⟩ := H.seg; exact h.size
  have mj : D.m * j ≤ 2559 * 972 := Nat.mul_le_mul z4 (by omega)
  have bl := hl.bnd
  vc_start
  vc
  vc_for AccC xs B F (fun p => ℓ * D.x γ (D.m * j + p)) D.m (8 * p) ∧ AccC ys B F' (fun p => ℓ * D.y (D.m * j + p)) D.m (8 * p) ∧
    IsE XP u (scE * γ ^ (D.w0 + i) * ℓ) ∧ (D.m * j + p < D.n → i ≤ D.ι (D.m * j + p))
  · exact ⟨hx, hy, hu, fun h => Nat.le_of_eq (hi h)⟩
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    have hp : p < D.m := by omega
    vc_step 1
    have et : t = D.m * j + p := by rw [ht]; try rw [p11]
    vc_split
    · have tn : t < D.n := by omega
      vc_call wnext_spec O H i3 hg hγ tn (by rw [et]; exact i4 (by omega))
      obtain ⟨w1, w2⟩ := h_j_wnext
      have w3 : IsE XP u (scE * (γ ^ (D.w0 + D.ι t) * ℓ)) := by
        rw [ring1 _ _ _ (show i_0 ≤ D.ι t by rw [et]; exact i4 (by omega))]; exact w2
      vc_call pair_spec O H t sz_v (by omega)
      obtain ⟨_, v0, v1⟩ := h_j_pair
      rw [if_pos tn] at v0 v1
      have b0 : rd v 0 < 16291530649 := by rw [v0]; exact val_lt _
      have b1 : rd v 1 < 16291530649 := by rw [v1]; exact val_lt _
      have bu := w3.bnd
      vc_for AccC xs B F (fun p => ℓ * D.x γ (D.m * j + p)) D.m (8 * p + k) ∧ AccC ys B F' (fun p => ℓ * D.y (D.m * j + p)) D.m (8 * p + k)
      · exact ⟨i1, i2⟩
      · have l1 := inv.1.le
        have l2 := inv.2.le
        have bu' : rd u k < 16291530649 := bu k
        have bl' : rd l k < 16291530649 := bl k
        vc
        refine ⟨inv.1.step hp (by omega) hi_k (by have := h_j_montw_0.1; omega) ?_, inv.2.step hp (by omega) hi_k (by have := h_j_montw.1; omega) ?_⟩
        · rw [mont_coord h_j_montw_0.2 v0 (w3.get8 hi_k) hi_k, ← et, RowD.x, if_pos tn, ring2]
        · rw [mont_coord h_j_montw.2 v1 (hl.get8 hi_k) hi_k, ← et, RowD.y, if_pos tn]
      · vc
        refine ⟨inv.1, inv.2, by rw [w1, Lean.Grind.Semiring.mul_assoc]; exact w3, fun h => ?_⟩
        rw [w1]; exact (H.mono (by omega) h).1
    · vc_split
      · have T := H.tail.2 (t - D.n) (by omega)
        have ex : ℓ * D.x γ (D.m * j + p) = D.tx (t - D.n) * ℓ := by
          rw [← et, RowD.x, if_neg (by omega), if_pos (by omega), Lean.Grind.CommSemiring.mul_comm]
        have ey : ℓ * D.y (D.m * j + p) = D.ty (t - D.n) * ℓ := by
          rw [← et, RowD.y, if_neg (by omega), if_pos (by omega), Lean.Grind.CommSemiring.mul_comm]
        have T1 : IsE XP (slice tl (16 * (t - rd q 7)) 8) (D.tx (t - D.n)) := by rw [p7]; exact T.1
        have T2 : IsE XP (slice tl (16 * (t - rd q 7) + 8) 8) (D.ty (t - D.n)) := by rw [p7]; exact T.2
        vc_call emont8 O sz_e T1 hl
        have be := h_j_emont.bnd
        vc_for AccC xs B F (fun p => ℓ * D.x γ (D.m * j + p)) D.m (8 * p + k)
        · exact i1
        · have l1 := inv.le
          have be' : rd e k < 16291530649 := be k
          vc
          exact inv.step hp (by omega) hi_k (by omega) (by rw [ex, h_j_emont.get8 hi_k, nat_val])
        · have j1 := inv
          vc_call emont8 O sz_e T2 hl
          have be := h_j_emont.bnd
          vc_for AccC ys B F' (fun p => ℓ * D.y (D.m * j + p)) D.m (8 * p + k)
          · exact i2
          · have l1 := inv.le
            have be' : rd e k < 16291530649 := be k
            vc
            exact inv.step hp (by omega) hi_k (by omega) (by rw [ey, h_j_emont.get8 hi_k, nat_val])
          · vc
            exact ⟨j1, inv, i3, fun h => by omega⟩
      · vc
        refine ⟨i1.skip ?_, i2.skip ?_, i3, fun h => by omega⟩
        · show ℓ * D.x γ (D.m * j + p) = 0
          rw [← et, RowD.x, if_neg (by omega), if_neg (by omega), Lean.Grind.Semiring.mul_zero]
        · show ℓ * D.y (D.m * j + p) = 0
          rw [← et, RowD.y, if_neg (by omega), if_neg (by omega), Lean.Grind.Semiring.mul_zero]
  · vc
    try rw [p11] at inv
    exact ⟨inv.1, inv.2.1, inv.2.2.1.size8⟩
theorem flat_spec {D : RowD} {sx tl q : Vec} (H : RowOk D sx tl q) {t : Nat} (ht : t < 2 ^ 30) :
    j_flat.Does O [t] [q] fun r _ => r = 1 → ∀ p, p < D.m → t + p < D.n ∧ D.ι (t + p) = D.ι t + p := by
  obtain ⟨l, g, ln, b, e, k⟩ := H.seg
  obtain ⟨p7, p8, p9, p11⟩ := H.par
  obtain ⟨z3, z4, z5, z6, z7⟩ := H.sizes
  have sq := g.size; have cnt := g.cnt; have pr := g.prods
  have nb : D.n < 2 ^ 30 := by omega
  have fin : ∀ s c, (s = 0 ∨ s < rd q 12 ∧ rd q (16 + s) ≤ t) → c = (if s + 1 < rd q 12 then rd q (16 + (s + 1)) else rd q 13) → t < D.n →
      rd q (80 + s) = 1 → t + D.m ≤ c → ∀ p, p < D.m → t + p < D.n ∧ D.ι (t + p) = D.ι t + p := fun s c h1 h2 h3 h4 h5 p hp => by
    have z : 0 < rd q 12 := Nat.pos_of_ne_zero fun c => by have := g.none c; omega
    have f := g.first z
    have s1 : s < rd q 12 ∧ rd q (16 + s) ≤ t := h1.elim (fun x => by subst x; exact ⟨z, by rw [Nat.add_zero, f]; omega⟩) id
    obtain ⟨-, -, -, -, a5⟩ := g.step s s1.1
    have cn : c ≤ D.n := by
      rw [h2]; split
      · next y => have := (g.step (s + 1) y).2.1; omega
      · omega
    have a6 := a5 t s1.2 (by rw [← h2]; omega)
    have a7 := a5 (t + p) (by omega) (by rw [← h2]; omega)
    rw [h4, Nat.div_one] at a6 a7
    refine ⟨by omega, ?_⟩
    rw [k _ (by omega), k _ h3, a6, a7]; omega
  vc_start
  vc_step 1
  vc_for s < 32 ∧ (s = 0 ∨ s < rd q 12 ∧ rd q (16 + s) ≤ t)
  · exact ⟨by omega, .inl (by omega)⟩
  · vc_split
    · vc!
      exact ⟨by omega, .inr ⟨by omega, by simpa using hc⟩⟩
    · vc!
      exact inv
  · vc_step 1
    vc_cut e = if s + 1 < rd q 12 then rd q (16 + (s + 1)) else rd q 13
    · vc_split
      · have c : s + 1 < rd q 12 := by simpa using hc
        vc!
        rw [if_pos c]; congr 1; omega
      · have c : ¬ s + 1 < rd q 12 := by simpa using hc
        vc!
        rw [if_neg c]; exact he
    · vc
      intro h
      have an : ∀ {a b : Prop} [Decidable a] [Decidable b], bit a &&& bit b = bit (a ∧ b) := fun {a b} _ _ => by
        by_cases a <;> by_cases b <;> simp [bit, *]
      simp only [an, bit_eq_one] at h
      exact fin s e inv.2 hcut (by omega) (by omega) (by omega)
theorem even_spec {D : RowD} {xr ys u sx tl l q : Vec} {ω ℓ : EP} {j B : Nat} {F F' : Nat → EP} (H : RowOk D sx tl q)
    (hl : IsE XP l (scE * ℓ)) (hu : IsE XP u (scE * ω)) (hj : j < 972) (hn : ∀ p, p < D.m → D.m * j + p < D.n)
    (hx : AccC xr B F (fun p => ω * XP.emb (D.u (D.m * j + p))) D.m 0) (hy : AccC ys B F' (fun p => ℓ * D.y (D.m * j + p)) D.m 0)
    (hB : B < 2 ^ 60) : j_even.Does O [j] [xr, ys, sx, u, l, q] fun _ out =>
      AccC (out 0) B F (fun p => ω * XP.emb (D.u (D.m * j + p))) D.m (8 * D.m) ∧ AccC (out 1) B F' (fun p => ℓ * D.y (D.m * j + p)) D.m (8 * D.m) := by
  have su : u.size = 8 := hu.size8
  have sl : l.size = 8 := hl.size8
  have sxs := hx.1
  have sys := hy.1
  obtain ⟨p7, p8, p9, p11⟩ := H.par
  obtain ⟨z3, z4, z5, z6, z7⟩ := H.sizes
  have sq : q.size = 128 := by obtain ⟨_, h, _⟩ := H.seg; exact h.size
  have mj : rd q 11 * j ≤ 2559 * 972 := Nat.mul_le_mul (by omega) (by omega)
  have bd : ∀ {x F G p}, AccC x B F G D.m (8 * p) → p < D.m → Bnd (slice x (8 * p) 8) (2 ^ 61) := fun {x F G p} h hp =>
    Bnd.of_lt (by decide) fun k hk => by
      have sx := h.1
      rw [size_slice (by omega)] at hk
      have := (h.2 (8 * p + k)).1
      rw [if_neg (by omega)] at this
      rw [rd_slice_lt hk]; omega
  vc_start
  vc_call tab3_spec O size_zeros hu
  have ta := h_j_tab3
  vc_call tab3_spec O size_zeros hl
  have tb := h_j_tab3
  vc_for AccC xr B F (fun p => ω * XP.emb (D.u (D.m * j + p))) D.m (8 * p) ∧ AccC ys B F' (fun p => ℓ * D.y (D.m * j + p)) D.m (8 * p)
  · exact ⟨hx, hy⟩
  · obtain ⟨i1, i2⟩ := inv
    have hp : p < D.m := by omega
    have tn := hn p hp
    vc_call pair_spec O H (rd q 11 * j + p) sz_v (by omega)
    obtain ⟨_, v0, v1⟩ := h_j_pair
    rw [p11, if_pos tn] at v0 v1
    vc_call add3_spec O (size_slice (by omega)) (bd i1 hp) (by rw [v0]; exact val_lt _) ta
    have r1 := h_j_add3
    vc_call add3_spec O (size_slice (by omega)) (bd i2 hp) (by rw [v1]; exact val_lt _) tb
    have r2 := h_j_add3
    vc
    rw [v0, nat_val] at r1
    rw [v1, nat_val] at r2
    exact ⟨i1.row hp (by omega) r1.1 r1.2, i2.row hp (by omega) r2.1 fun k hk => by rw [RowD.y, if_pos tn]; exact r2.2 k hk⟩
  · vc
    try rw [p11] at inv
    exact inv
theorem mixr_spec {xs xr g gam : Vec} {γ : EP} {m : Nat} {X R : Nat → EP} (s1 : xs.size = 20480) (s2 : xr.size = 20480) (hm : m ≤ 2559)
    (hx : RowsE xs m X) (hr : RowsE xr m R) (hg : IsW g (scE * γ)) (hγ : IsE XP gam γ) :
    j_mixr.Does O [m] [xs, xr, g, gam] fun _ out => (out 0).size = 20480 ∧ RowsE (out 0) m fun p => X p + R p * γ ^ p := by
  have sg : gam.size = 8 := hγ.size8
  have sw := hg.1
  generalize xs = x0 at *
  vc_start
  vc_call epow_spec O Md.P extOk_P (e := 0) (r := zeros 8) size_zeros hγ (by decide)
  vc_for IsE XP e (scE * γ ^ p) ∧ ∀ i, i < m → IsE XP (slice xs (8 * i) 8) (if i < p then X i + R i * γ ^ i else X i)
  · exact ⟨h_j_epow, fun i hi => by rw [if_neg (by omega)]; exact hx.row hi⟩
  · have a := inv.2 p hi_p
    rw [if_neg (by omega)] at a
    vc_call emont8 O sz_z (hr.row hi_p) inv.1
    vc_call vadd_spec O Md.P a h_j_emont
    have b := IsE.add Md.P extOk_P h_j_vadd
    have s8 := b.size8
    vc_call wmul_spec O inv.1 hg
    vc
    refine ⟨by rw [Lean.Grind.Semiring.pow_succ, ← Lean.Grind.Semiring.mul_assoc]; exact h_j_wmul, fun i hi => ?_⟩
    by_cases c : i = p
    · subst c; rw [slice_splice_same s8 (by omega), if_pos (by omega)]; exact b
    · have := inv.2 i hi
      rw [slice_congr (by rw [size_splice]) fun c hc => rd_splice_out (by omega)]
      by_cases d : i < p
      · rw [if_pos d] at this; rw [if_pos (by omega)]; exact this
      · rw [if_neg d] at this; rw [if_neg (by omega)]; exact this
  · vc
    exact ⟨by omega, RowsE.of_rows (by omega) fun i hi => by have := inv.2 i hi; rwa [if_pos hi] at this⟩
theorem WE.of_wd {a : Vec} {o o' n : Nat} {F : Nat → EP} (h : Wd 8 a o' (8 * n) fun z => XP.coord (F (z / 8)) (z % 8)) (e : o' = o) : WE a o n F := e ▸ h
theorem eval1_spec {D : RowD} {sx tl l gam q : Vec} {γ : EP} {ℓ : Nat → EP} {ox oy : Nat} (H : RowOk D sx tl q) (hγ : IsE XP gam γ)
    (hl : l.size = 7776) (hℓ : RowsE l 972 fun j => scE * ℓ j) (ho : ox + 64 * D.m ≤ oy ∧ oy + 64 * D.m ≤ sx.size) :
    j_eval1.Does O [ox, oy] [sx, tl, l, gam, q] fun _ out => But (fun n => Ico ox (ox + 64 * D.m) n ∨ Ico oy (oy + 64 * D.m) n) sx (out 0) ∧
      WE (out 0) ox D.m (fun p => lsum (List.range 972) fun j => ℓ j * D.x γ (D.m * j + p)) ∧
      WE (out 0) oy D.m fun p => lsum (List.range 972) fun j => ℓ j * D.y (D.m * j + p) := by
  have sg : gam.size = 8 := hγ.size8
  obtain ⟨p7, p8, p9, p11⟩ := H.par
  obtain ⟨z3, z4, z5, z6, z7⟩ := H.sizes
  have st := H.tail.1
  have sq : q.size = 128 := by obtain ⟨_, h, _⟩ := H.seg; exact h.size
  have bs := H.bnd
  have hs := H.small
  have z0 : ∀ G, AccC (zeros 20480) 0 (fun _ => 0) G D.m 0 := fun G => ⟨size_zeros, fun z => by
    rw [rd_zeros, if_neg (Nat.not_lt_zero _), if_neg (Nat.not_lt_zero _)]
    exact ⟨Nat.le_refl _, fun _ => (XP.coord_zero _ (show z % 8 < 8 by omega)).symm⟩⟩
  vc_start
  vc_call epow_spec O Md.P extOk_P (e := 1) (r := zeros 8) size_zeros hγ (by decide)
  vc_call wmat_spec O (y := scE * γ) size_zeros (by rw [Lean.Grind.Semiring.pow_one] at h_j_epow; exact h_j_epow)
  vc_call starts_spec O H size_zeros size_zeros hγ
  obtain ⟨sw, si, W⟩ := h_j_starts
  have hg : IsW g (scE * γ) := h_j_wmat
  vc_for u.size = 8 ∧ ∃ X R : Nat → EP, (∀ p, p < D.m → X p + R p * γ ^ p = lsum (List.range j) fun j => ℓ j * D.x γ (D.m * j + p)) ∧
    (∀ G, AccC xs (j * 32583061298) X G D.m 0) ∧ (∀ G, AccC xr (j * 32583061298) R G D.m 0) ∧
    ∀ G, AccC ys (j * 32583061298) (fun p => lsum (List.range j) fun j => ℓ j * D.y (D.m * j + p)) G D.m 0
  · exact ⟨h_j_epow.size8, fun _ => 0, fun _ => 0, fun p _ => by rw [List.range_zero, lsum_nil]; grind, by rw [Nat.zero_mul]; exact z0,
      by rw [Nat.zero_mul]; exact z0, by rw [Nat.zero_mul]; exact z0⟩
  · have hj : j < 972 := hi_j
    obtain ⟨i0, X, R, i1, i2, i3, i4⟩ := inv
    have mj : rd q 11 * j ≤ 2559 * 972 := Nat.mul_le_mul (by omega) (by omega)
    have s1 := (i2 X).1
    have s2 := (i3 X).1
    have s3 := (i4 X).1
    vc_call emont8 O i0 (W j hj).1 (hℓ.row hj)
    have hu := h_j_emont
    vc_call flat_spec O H (t := rd q 11 * j) (by omega)
    rw [p11] at h_j_flat
    vc_split
    · have fl := h_j_flat (by simpa using hc)
      have e0 := (W j hj).2 (fl 0 (by omega)).1
      vc_call even_spec O H (ω := γ ^ (D.w0 + rd ix j) * ℓ j) (hℓ.row hj) (by rw [← Lean.Grind.Semiring.mul_assoc]; exact hu) hj (fun p hp => (fl p hp).1)
        (i3 _) (i4 _) (by omega)
      vc
      refine ⟨hu.size8, X, fun p => R p + γ ^ (D.w0 + rd ix j) * ℓ j * XP.emb (D.u (D.m * j + p)), fun p hp => ?_, fun G => ?_, fun G => ?_, fun G => ?_⟩
      · rw [lsum_range_succ, ← i1 p hp, RowD.x, if_pos (fl p hp).1, (fl p hp).2, ← e0, ← Nat.add_assoc, Lean.Grind.Semiring.pow_add]
        grind
      · rw [Nat.succ_mul]; exact (i2 G).idle G
      · rw [Nat.succ_mul]; exact h_j_even.1.next G
      · simp only [lsum_range_succ, Nat.succ_mul]; exact h_j_even.2.next G
    · vc_call piece_spec O H hγ hg (hℓ.row hj) hu (W j hj).2 hj (i2 _) (i4 _) (by omega)
      vc
      refine ⟨h_j_piece.2.2, fun p => X p + ℓ j * D.x γ (D.m * j + p), R, fun p hp => ?_, fun G => ?_, fun G => ?_, fun G => ?_⟩
      · rw [lsum_range_succ, ← i1 p hp]; grind
      · rw [Nat.succ_mul]; exact h_j_piece.1.next G
      · rw [Nat.succ_mul]; exact (i3 G).idle G
      · simp only [lsum_range_succ, Nat.succ_mul]; exact h_j_piece.2.1.next G
  · obtain ⟨-, FX, FR, i1, X, Z, Y⟩ := inv
    have X := X (fun _ => 0)
    have Y := Y (fun _ => 0)
    have Z := Z (fun _ => 0)
    have bb : 972 * 32583061298 < 2 ^ 60 := by omega
    have X1 : ∀ z, rd xs z < 2 ^ 64 := fun z => by have := (X.2 z).1; rw [if_neg (Nat.not_lt_zero _)] at this; omega
    have Y1 : ∀ z, rd ys z < 2 ^ 64 := fun z => by have := (Y.2 z).1; rw [if_neg (Nat.not_lt_zero _)] at this; omega
    have Z1 : ∀ z, rd xr z < 2 ^ 64 := fun z => by have := (Z.2 z).1; rw [if_neg (Nat.not_lt_zero _)] at this; omega
    vc_for Fill xs xs₀ (fun z => rd xs₀ z % 16291530649) k ∧ Fill ys ys₀ (fun z => rd ys₀ z % 16291530649) k ∧
      Fill xr xr₀ (fun z => rd xr₀ z % 16291530649) k
    · exact ⟨Fill.start, Fill.start, Fill.start⟩
    · have a1 := inv.1.here
      have a2 := inv.2.1.here
      have a3 := inv.2.2.here
      have b1 : rd xs k < 2 ^ 64 := a1 ▸ X1 k
      have b2 : rd ys k < 2 ^ 64 := a2 ▸ Y1 k
      have b3 : rd xr k < 2 ^ 64 := a3 ▸ Z1 k
      have s1 := X.1
      have s2 := Y.1
      have s3 := Z.1
      vc_call j_redp.spec O _ b1
      have r1 := h_j_redp.1
      vc_step 1
      vc_call j_redp.spec O _ b2
      have r2 := h_j_redp.1
      vc_step 1
      vc_call j_redp.spec O _ b3
      have r3 := h_j_redp.1
      vc
      exact ⟨inv.1.wr (by omega) (by rw [← a1]; exact r1), inv.2.1.wr (by omega) (by rw [← a2]; exact r2), inv.2.2.wr (by omega) (by rw [← a3]; exact r3)⟩
    · have fin : ∀ {a a0 : Vec} {F : Nat → EP} {B c}, a.size = 20480 → c = 8 * D.m → AccC a0 B F (fun _ => 0) D.m 0 →
          Fill a a0 (fun z => rd a0 z % 16291530649) c → RowsE a D.m F :=
        fun sa e A f => ⟨by omega, fun z hz => by
          have := (A.2 z).2 hz
          rw [if_neg (Nat.not_lt_zero _)] at this
          rw [f.on (by omega), ← this]; rfl⟩
      have cut : ∀ {a : Vec} {F : Nat → EP}, a.size = 20480 → RowsE a D.m F →
          IsV (slice a 0 (8 * rd q 11)) (8 * D.m) fun z => XP.coord (F (z / 8)) (z % 8) := fun sa A => by
        rw [p11]; exact ⟨size_slice (by omega), fun z hz => by rw [rd_slice_lt hz, Nat.zero_add]; exact A.2 z hz⟩
      have s1 := X.1
      have s2 := Y.1
      have s3 := Z.1
      have fy' := cut (by omega) (fin (by omega) (by omega) Y inv.2.1)
      vc_call (show j_mixr.Does O [rd q 11] _ _ from p11 ▸ mixr_spec O (by omega) (by omega) z4 (fin (by omega) (by omega) X inv.1)
        (fin (by omega) (by omega) Z inv.2.2) hg hγ)
      have hm := h_j_mixr.2
      try rw [p11] at hm
      have fx' := cut h_j_mixr.1 (hm.congr i1)
      vc_call st_spec O Md.P fx' (by rw [size_slice (by omega)]; omega) (by omega)
      obtain ⟨c1, c2, c3⟩ := h_j_st
      vc_call st_spec O Md.P fy' (by rw [size_slice (by first | omega | (rw [size_splice]; omega))]; omega) (by omega)
      obtain ⟨d1, d2, d3⟩ := h_j_st
      vc
      have k1 := But.splice (o := ox) bs c2 (by omega)
      have k2 := But.splice (o := oy) k1.bnd d2 (by rw [size_splice]; omega)
      refine ⟨(k1.mono fun n h => .inl (by unfold Ico at *; omega)).trans (k2.mono fun n h => .inr (by unfold Ico at *; omega)), ?_, ?_⟩
      · have := Wd.splice (a := sx) (u := ox) c3 (by omega)
        exact WE.of_wd (Wd.keep this k2.size fun n h1 h2 => k2.same n (by unfold Ico; omega)) (Nat.add_zero _)
      · exact WE.of_wd (Wd.splice (u := oy) d3 (by rw [size_splice]; omega)) (Nat.add_zero _)
end Threshold.JPf
