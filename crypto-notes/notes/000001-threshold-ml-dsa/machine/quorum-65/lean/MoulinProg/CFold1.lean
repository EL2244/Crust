import MoulinProg.CFold1A
/-! The first fold at all its points. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)

/-- The product of column e at the point ε, without the tail. -/
noncomputable def RowD.term (D : RowD) (γ : EP) (ε : FP) (e : Nat) : EP := D.wt γ e * XP.emb
  (interp (fun j => zetaL ^ (2 * j)) (List.range 972) (D.get D.u e) ε * interp (fun j => zetaL ^ (2 * j)) (List.range 972) (D.get D.v e) ε)
theorem RowD.get_far (D : RowD) (f : Nat → FP) {e : Nat} (h : D.m ≤ e + bit (D.nt ≠ 0)) (j : Nat) : D.get f e j = 0 := by
  rw [RowD.get, RowD.col, if_neg (show ¬ _ < D.m by omega), if_neg (fun c => Nat.not_lt_zero _ c.1)]
theorem interp_far (D : RowD) (f : Nat → FP) {e : Nat} (h : D.m ≤ e + bit (D.nt ≠ 0)) (ε : FP) :
    interp (fun j => zetaL ^ (2 * j)) (List.range 972) (D.get f e) ε = 0 :=
  lsum_eq_zero fun j _ => by rw [D.get_far f h]; exact Lean.Grind.Semiring.mul_zero _
theorem RowD.x_at (D : RowD) (γ : EP) {e : Nat} (he : e < D.m) (j : Nat) : D.x γ (D.m * j + e) = D.wt γ e * XP.emb (D.get D.u e j) + D.tl D.tx e j ∧
    D.y (D.m * j + e) = XP.emb (D.get D.v e j) + D.tl D.ty e j := by
  rw [RowD.x, RowD.y, Nat.mul_add_mod, Nat.mod_eq_of_lt he, Nat.mul_add_div (by omega), Nat.div_eq_of_lt he, Nat.add_zero]
  exact ⟨rfl, rfl⟩
theorem itp_tl (D : RowD) (f : Nat → EP) {e : Nat} (h : e + 1 ≠ D.m ∨ D.nt = 0) (ε : FP) : itp (D.tl f e) ε = 0 :=
  lsum_eq_zero fun j _ => by rw [RowD.tl, if_neg (by omega)]; exact Lean.Grind.Semiring.mul_zero _
theorem ip1_cols (D : RowD) (γ : EP) (ε : FP) {n : Nat} (h1 : 1 ≤ D.m) (hn : D.m ≤ n) : ip1 D.m (D.x γ) D.y (XP.emb ε) =
    itp (fun r => if r < D.nt then D.tx r else 0) ε * itp (fun r => if r < D.nt then D.ty r else 0) ε + lsum (List.range n) (D.term γ ε) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have t : ∀ f, (fun r => if r < D.nt then f r else 0) = D.tl f (D.m - 1) := fun f => funext fun r => by
    simp only [RowD.tl, show D.m - 1 + 1 = D.m by omega, true_and]
  have s : lsum (List.range D.m) (fun e => itp (D.tl D.tx e) ε * itp (D.tl D.ty e) ε) = itp (D.tl D.tx (D.m - 1)) ε * itp (D.tl D.ty (D.m - 1)) ε :=
    lsum_single List.nodup_range (List.mem_range.2 (by omega)) fun e _ c => by rw [itp_tl D D.ty (.inl (by omega))]; exact Lean.Grind.Semiring.mul_zero _
  rw [t, t, ← s, lsum_range_add, lsum_eq_zero (l := List.range d) fun e _ => by
    rw [RowD.term, interp_far D D.v (by omega), Lean.Grind.Semiring.mul_zero, XP.hom.zero, Lean.Grind.Semiring.mul_zero],
    Lean.Grind.Semiring.add_zero, ← lsum_add, ip1]
  refine lsum_congr fun e he => ?_
  have he := List.mem_range.1 he
  rw [f1_itp, f1_itp, itp_split _ _ _ _ ε fun j => (D.x_at γ he j).1, itp_split 1 (D.get D.v e) (D.tl D.ty e) (fun j => D.y (D.m * j + e)) ε fun j => by rw [(D.x_at γ he j).2]; grind,
    RowD.term, XP.hom.mul]
  by_cases c : e + 1 ≠ D.m ∨ D.nt = 0
  · rw [itp_tl D D.tx c, itp_tl D D.ty c]; grind
  · have b : bit (D.nt ≠ 0) = 1 := bit_pos (by omega)
    rw [interp_far D D.u (by omega), interp_far D D.v (by omega), XP.hom.zero]; grind

variable (O : Oracle)
theorem eight_spec {D : RowD} {h o w x y u v sx tl rt tw big gam q : Vec} {γ : EP} {b B : Nat} {F : Nat → EP} (H : RowOk D sx tl q) (hh : AccE h 1944 B F)
    (hB : B ≤ 2 ^ 63 + 2 ^ 61) (ho : o.size = 4 ∧ rd o 3 < 2 ^ 30) (hw : IsE XP w (scE * γ ^ (D.w0 + rd o 3 + 1))) (s1 : x.size = 7776) (s2 : y.size = 7776)
    (s3 : u.size = 7776) (s4 : v.size = 7776) (T : IsOdd rt tw) (hb : IsE XP big (scE * γ ^ 972)) (hγ : IsE XP gam γ) (hn : b < 2 ^ 20) :
    j_eight.Does O [b] [h, o, w, x, y, u, v, sx, rt, tw, big, gam, q] fun _ out =>
      AccE (out 0) 1944 (B + 2 ^ 55) (fun j => F j + lsum (List.range 8) fun c => D.term γ (ptF j) (8 * b + c)) ∧
      ((out 1).size = 4 ∧ rd (out 1) 3 < 2 ^ 30) ∧ IsE XP (out 2) (scE * γ ^ (D.w0 + rd (out 1) 3 + 1)) := by
  have sq := H.seg.1.size
  have t1 : rt.size = 1944 := T.1.1
  have t2 : tw.size = 972 := T.2.1
  have sh : h.size = 23328 := hh.1
  have so := ho.1
  have sw := (isE_iff.1 hw).1; have sb := (isE_iff.1 hb).1; have sγ := (isE_iff.1 hγ).1
  have c20 : 8 < 2 ^ 20 := by decide
  have lo : AccE (slice h 0 11664) 972 B F := (hh.part 0 972 (by decide)).congr (Nat.le_refl _) fun j _ => by rw [Nat.zero_add]
  have hi : AccE (slice h 11664 11664) 972 B fun j => F (972 + j) := hh.part 972 972 (by decide)
  vc_start
  vc_for (o.size = 4 ∧ rd o 3 < 2 ^ 30) ∧ IsE XP w (scE * γ ^ (D.w0 + rd o 3 + 1)) ∧ (∀ k, k < c → IsTwo (slice g (24 * k) 24) (scE * D.wt γ (8 * b + k))) ∧
    ∀ j k, j < 972 → k < c → rd x (8 * j + k) = (D.get D.u (8 * b + k) j).val ∧ rd y (8 * j + k) = (D.get D.v (8 * b + k) j).val
  · exact ⟨ho, hw, fun k c => by omega, fun j k _ c => by omega⟩
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    vc_call col_spec O H (e := 8 * b + c) i1 i2 hb hγ (by omega)
    obtain ⟨C, W⟩ := h_j_col
    vc_call two_spec O (size_slice (by omega)) W
    have G := h_j_two
    have sG := G.1
    vc_call lane_spec O H sz_x sz_y C hi_c
    obtain ⟨-, -, L⟩ := h_j_lane
    vc
    refine ⟨⟨C.1, C.2.2.2.2.1 ▸ C.2.2.2.2.2.2.2.2⟩, by rw [C.2.2.2.2.1]; exact W, fun k hk => ?_, fun j k hj hk => ?_⟩
    · by_cases e : k = c
      · subst e; rw [slice_splice_same sG (by omega)]; exact G
      · rw [slice_splice_out (by omega)]; exact i3 k (by omega)
    · rw [(L j k hj (by omega)).1, (L j k hj (by omega)).2]
      by_cases e : k = c
      · subst e; rw [if_pos rfl, if_pos rfl]; exact ⟨rfl, rfl⟩
      · rw [if_neg e, if_neg e]; exact i4 j k hj (by omega)
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    vc_call crows_spec O (X := fun j c => D.get D.u (8 * b + c) j) (Y := fun j c => D.get D.v (8 * b + c) j) lo hB sz_x sz_y sz_g (fun j c hj hc => by
      rw [(i4 j c hj hc).1, nat_val]; exact ⟨Nat.lt_trans (c_val_lt _) (by decide), rfl, (i4 j c hj hc).2⟩) i3
    have a := h_j_crows
    have sa := a.1
    have V : ∀ {s : Vec} (f : Nat → FP), s.size = 7776 → (∀ j c, j < 972 → c < 8 → rd s (8 * j + c) = (D.get f (8 * b + c) j).val) →
        IsV s (8 * 972) fun z => D.get f (8 * b + z % 8) (z / 8) := fun f h1 h2 => ⟨h1, fun z hz => by
      have := h2 (z / 8) (z % 8) (by omega) (by omega)
      rwa [show 8 * (z / 8) + z % 8 = z by omega] at this⟩
    have I : ∀ (f : Nat → FP) j c ε, c < 8 → interp (fun j => zetaL ^ (2 * j)) (List.range 972)
        (fun i => D.get f (8 * b + (8 * i + (8 * j + c) % 8) % 8) ((8 * i + (8 * j + c) % 8) / 8)) ε =
        interp (fun j => zetaL ^ (2 * j)) (List.range 972) (D.get f (8 * b + c)) ε := fun f j c ε hc => interp_congr (fun i _ => by
      rw [show (8 * i + (8 * j + c) % 8) / 8 = i by omega, show (8 * i + (8 * j + c) % 8) % 8 = c by omega]) _
    vc_call oddl_spec O (c := 8) (V D.u sz_x fun j c hj hc => (i4 j c hj hc).1) s3 T c20
    have u1 := h_j_oddl.1
    vc_call odd_spec O (c := 8) (V D.v sz_y fun j c hj hc => (i4 j c hj hc).2) s4 T c20
    have v1 := h_j_odd.1
    vc_call crows_spec O (X := fun j c => interp (fun j => zetaL ^ (2 * j)) (List.range 972) (D.get D.u (8 * b + c)) (zetaL ^ (2 * j + 1)))
      (Y := fun j c => interp (fun j => zetaL ^ (2 * j)) (List.range 972) (D.get D.v (8 * b + c)) (zetaL ^ (2 * j + 1))) hi hB u1.1 v1.1 sz_g (fun j c hj hc => by
        rw [u1.2.2 _ (by omega), v1.get (by omega)]
        beta_goal
        rw [show (8 * j + c) / 8 = j by omega, I _ _ _ _ hc, I _ _ _ _ hc]
        exact ⟨u1.2.1 _, rfl, rfl⟩) i3
    vc
    refine ⟨AccE.join sh (a.congr (Nat.le_refl _) fun j hj => ?_) (h_j_crows.congr (Nat.le_refl _) fun j _ => by rw [ptF_hi]; rfl), i1, i2⟩
    refine congrArg (F j + ·) (lsum_congr fun c _ => ?_)
    rw [RowD.term, ptF_lo hj, interp_pt even_distinct _ (List.mem_range.2 hj), interp_pt even_distinct _ (List.mem_range.2 hj)]
theorem fold1_spec {D : RowD} {h sx tl gam q : Vec} {γ : EP} (H : RowOk D sx tl q) (hh : h.size = 122880) (hγ : IsE XP gam γ) :
    j_fold1.Does O [] [h, sx, tl, gam, q] fun _ out => (out 0).size = 122880 ∧
      RowsE (out 0) 1943 fun j => ip1 D.m (D.x γ) D.y (XP.emb (ptF j)) := by
  obtain ⟨q7, q8, q9, q11⟩ := H.par
  obtain ⟨m1, m2, nn, nt, w0⟩ := H.sizes
  have sq := H.seg.1.size
  have st := H.tail.1
  have sa : gam.size = 12 := hγ.1.trans dimP
  have tail := fun h rt tw a b => ctail_spec O (h := h) (rt := rt) (tw := tw) a b nt st H.tail.2
  have E := fun j => ip1_cols D γ (ptF j) (n := 8 * ((D.m + 7) / 2 ^ 3)) m1 (by omega)
  generalize (fun r => if r < D.nt then D.tx r else 0) = X at tail E
  generalize (fun r => if r < D.nt then D.ty r else 0) = Y at tail E
  rw [← q9] at tail
  vc_start
  vc_call oddtab_spec O size_zeros size_zeros
  have T := h_j_oddtab
  have t1 : rt.size = 1944 := T.1.1
  have t2 : tw.size = 972 := T.2.1
  vc_call epow_spec O Md.P extOk_P (e := 972) (size_zeros.trans dimP.symm) hγ (by decide)
  have hb : IsE XP big (scE * γ ^ 972) := h_j_epow
  vc_call epow_spec O Md.P extOk_P (e := rd q 8 + 1) (size_zeros.trans dimP.symm) hγ (by omega)
  have hw := h_j_epow
  vc_call tail _ _ _ (size_slice (by omega)) T
  have A := h_j_ctail
  have sA := A.1
  vc_for AccE (slice h 0 23328) 1944 (16291530649 + b % 256 * 2 ^ 55) (fun j => itp X (ptF j) * itp Y (ptF j) + lsum (List.range (8 * b)) (D.term γ (ptF j))) ∧
    (o.size = 4 ∧ rd o 3 < 2 ^ 30) ∧ IsE XP w (scE * γ ^ (D.w0 + rd o 3 + 1))
  · rw [slice_splice_same sA (by omega), rd_zeros, ← q8]
    exact ⟨A.congr (by omega) fun j _ => (Lean.Grind.Semiring.add_zero _).symm, ⟨size_zeros, by decide⟩, hw⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    vc_call eight_spec O H i1 (by omega) i2 i3 sz_x sz_y sz_u sz_v T hb hγ (by omega)
    obtain ⟨e1, e2, e3⟩ := h_j_eight
    have e4 := e1.congr (g := fun j => itp X (ptF j) * itp Y (ptF j) + lsum (List.range (8 * (b + 1))) (D.term γ (ptF j))) (Nat.le_refl _) fun j _ => by
      rw [Nat.mul_succ, lsum_range_add, Lean.Grind.Semiring.add_assoc]
    have s4 := e4.1
    vc_split
    · vc_call normw_spec O e4 (by omega)
      have s5 := h_j_norm.1
      vc
      rw [slice_splice_same s5 (by rw [size_splice]; omega)]
      exact ⟨h_j_norm.acc.congr (by omega) fun _ _ => rfl, e2, e3⟩
    · vc
      rw [slice_splice_same s4 (by omega)]
      exact ⟨e4.congr (by omega) fun _ _ => rfl, e2, e3⟩
  · vc_call normw_spec O inv.1 (by omega)
    have s5 := h_j_norm.1
    vc
    refine ⟨by rw [size_splice]; omega, by rw [size_splice]; omega, fun z hz => ?_⟩
    rw [rd_splice_in (by omega) (by omega) (by omega), Nat.sub_zero, h_j_norm.2 z (by omega)]
    beta_goal
    rw [E, q11]
end Threshold.JPf
