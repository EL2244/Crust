import MoulinProg.CEvalA
/-! The vectors after the first fold. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
theorem WE.of_wd {a : Vec} {o o' n : Nat} {F : Nat → EP} (h : Wd 8 a o' (12 * n) fun z => XP.coord (F (z / 12)) (z % 12)) (e : o' = o) : WE a o n F := e ▸ h
theorem eval1_spec {D : RowD} {sx tl l gam q : Vec} {γ : EP} {ℓ : Nat → EP} {ox oy : Nat} (H : RowOk D sx tl q) (hγ : IsE XP gam γ)
    (hl : l.size = 11664) (hℓ : RowsE l 972 fun j => scE * ℓ j) (ho : ox + 96 * D.m ≤ oy ∧ oy + 96 * D.m ≤ sx.size) :
    j_eval1.Does O [ox, oy] [sx, tl, l, gam, q] fun _ out => But (fun n => Ico ox (ox + 96 * D.m) n ∨ Ico oy (oy + 96 * D.m) n) sx (out 0) ∧
      WE (out 0) ox D.m (fun p => lsum (List.range 972) fun j => ℓ j * D.x γ (D.m * j + p)) ∧
      WE (out 0) oy D.m fun p => lsum (List.range 972) fun j => ℓ j * D.y (D.m * j + p) := by
  have sg : gam.size = 12 := hγ.size8
  obtain ⟨p7, p8, p9, p11⟩ := H.par
  obtain ⟨z3, z4, z5, z6, z7⟩ := H.sizes
  have st := H.tail.1
  have sq := H.seg.1.size
  have bs := H.bnd
  have hs := H.small
  generalize hX : (fun p => lsum (List.range 972) fun j => ℓ j * D.x γ (D.m * j + p)) = X
  generalize hY : (fun p => lsum (List.range 972) fun j => ℓ j * D.y (D.m * j + p)) = Y
  have E : ∀ p, p < D.m → X p = (lsum (List.range 972) fun j => ℓ j * XP.emb (D.get D.u p j)) * D.wt γ p + lsum (List.range 972) (fun j => ℓ j * D.tl D.tx p j) ∧
      Y p = (lsum (List.range 972) fun j => ℓ j * XP.emb (D.get D.v p j)) + lsum (List.range 972) fun j => ℓ j * D.tl D.ty p j := fun p hp => by
    rw [← hX, ← hY, Lean.Grind.CommSemiring.mul_comm _ (D.wt γ p), ← lsum_mul_left, ← lsum_add, ← lsum_add]
    exact ⟨lsum_congr fun j _ => by rw [(D.x_at γ hp j).1]; grind, lsum_congr fun j _ => by rw [(D.x_at γ hp j).2]; grind⟩
  have tx := fun a x (h : IsE XP a x) => tdot_spec O (s := 0) h st hl hℓ ⟨z6, by decide⟩ fun r hr => (H.tail.2 r hr).1
  have ty := fun a x (h : IsE XP a x) => tdot_spec O (s := 12) h st hl hℓ ⟨z6, by decide⟩ fun r hr => (H.tail.2 r hr).2
  have t1 : ∀ f p, p + 1 = D.m → (lsum (List.range 972) fun j => ℓ j * if j < D.nt then f j else 0) = lsum (List.range 972) fun j => ℓ j * D.tl f p j :=
    fun f p e => lsum_congr fun j _ => by simp only [RowD.tl, e, true_and]
  have t0 : ∀ f p, p + 1 ≠ D.m → (lsum (List.range 972) fun j => ℓ j * D.tl f p j) = 0 :=
    fun f p e => lsum_eq_zero fun j _ => by rw [RowD.tl, if_neg (by omega), Lean.Grind.Semiring.mul_zero]
  clear hX hY
  rw [← p9] at tx ty t1
  vc_start
  vc_call epow_spec O Md.P extOk_P (e := 972) (r := zeros 12) size_zeros hγ (by decide)
  have hb : IsE XP big (scE * γ ^ 972) := h_j_epow
  vc_call epow_spec O Md.P extOk_P (e := rd q 8 + 1) (r := zeros 12) size_zeros hγ (by omega)
  have hw := h_j_epow
  vc_for ∀ i, i < j → IsTwo (slice t (24 * i) 24) (scE * ℓ i)
  · intro i hi; omega
  · vc_call two_spec O (size_slice (by omega)) (hℓ.row hi_j)
    have sG := h_j_two.1
    vc
    intro i hi
    by_cases e : i = j
    · subst e; rw [slice_splice_same sG (by omega)]; exact h_j_two
    · rw [slice_splice_out (by omega)]; exact inv i (by omega)
  have ht := inv
  vc_for (o.size = 4 ∧ rd o 3 < 2 ^ 30) ∧ IsE XP w (scE * γ ^ (D.w0 + rd o 3 + 1)) ∧ (∀ i, i < p → IsE XP (slice xs (12 * i) 12) (X i)) ∧
    ∀ i, i < p → IsE XP (slice ys (12 * i) 12) (Y i)
  · rw [rd_zeros, ← p8]; exact ⟨⟨size_zeros, by decide⟩, hw, fun i hi => by omega, fun i hi => by omega⟩
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    have hp : p < D.m := by omega
    obtain ⟨eX, eY⟩ := E p hp
    vc_call col_spec O H (e := p) i1 i2 hb hγ (by omega)
    obtain ⟨C, W⟩ := h_j_col
    have o1 : o.size = 4 ∧ rd o 3 < 2 ^ 30 := ⟨C.1, C.2.2.2.2.1 ▸ C.2.2.2.2.2.2.2.2⟩
    have o2 : IsE XP w (scE * γ ^ (D.w0 + rd o 3 + 1)) := by rw [C.2.2.2.2.1]; exact W
    vc_call cdot_spec O H (size_slice (by omega)) (size_slice (by omega)) sz_t ht C
    obtain ⟨A, B⟩ := h_j_cdot
    have sA := A.size8
    have sB := B.size8
    vc_call eby_spec O Md.P extOk_P A W
    have A' := h_j_eby
    have sA' := A'.size8
    have kp : ∀ {x s : Vec} {F : Nat → EP}, s.size = 12 → (∀ i, i < p → IsE XP (slice x (12 * i) 12) (F i)) →
        ∀ i, i < p → IsE XP (slice (splice x (12 * p) s) (12 * i) 12) (F i) := fun hs h i hi => by rw [slice_splice_out (by omega)]; exact h i hi
    vc_split
    · vc_call tx _ _ A'
      have A2 := h_j_tdot
      vc_call ty _ _ B
      vc
      rw [t1 _ p (by omega), ← eX] at A2
      rw [t1 _ p (by omega), ← eY] at h_j_tdot
      exact ⟨o1, o2, rows_next (by simp only [size_splice]; omega) (kp sA' (kp sA i3)) A2, rows_next (by simp only [size_splice]; omega) (kp sB i4) h_j_tdot⟩
    · vc
      rw [t0 _ p (by omega), Lean.Grind.Semiring.add_zero] at eX eY
      exact ⟨o1, o2, rows_next (by simp only [size_splice]; omega) (kp sA i3) (A'.cast eX.symm), rows_next (by omega) i4 (B.cast eY.symm)⟩
  have cut : ∀ {a : Vec} {F : Nat → EP}, a.size = 61440 → (∀ i, i < rd q 11 → IsE XP (slice a (12 * i) 12) (F i)) →
      IsV (slice a 0 (12 * rd q 11)) (12 * D.m) fun z => XP.coord (F (z / 12)) (z % 12) := fun sa A => by
    rw [p11] at A ⊢
    exact ⟨size_slice (by omega), fun z hz => by rw [rd_slice_lt hz, Nat.zero_add]; exact (RowsE.of_rows (by omega) A).2 z hz⟩
  have fx' := cut sz_xs inv.2.2.1
  have fy' := cut sz_ys inv.2.2.2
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
