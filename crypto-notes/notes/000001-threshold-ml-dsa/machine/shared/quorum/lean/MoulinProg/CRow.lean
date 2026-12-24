import MoulinProg.CMul
/-! Columns, weights and factors of a row. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
open Lean.Grind Threshold.Num
variable (O : Oracle)
theorem W8.word {a : Vec} {o n k : Nat} {f : Nat → FP} (h : W8 a o n f) (hk : k < n) :
    o + 8 * k + 8 ≤ a.size ∧ Num.le (slice a (o + 8 * k) 8).toList 0 8 = (f k).val :=
  ⟨by have := h.1; omega, by rw [le_slice_zero (Nat.le_refl _)]; exact h.2 k hk⟩
theorem eq_valP {r : Nat} {v : FP} (h : r < 16291530649) (e : (nat r : FP) = v) : r = v.val := by rw [← e, val_nat h]
theorem seg_spec {q : Vec} {l} (n k : Nat) (h : SegOk q l) (hl : l.length < 32) (hb : rd q 13 + n * k < 2 ^ 40 ∧ rd q 14 + n < 2 ^ 40 ∧ k < 128) :
    j_cseg.Does O [n, k] [q] fun _ out => SegOk (out 0) (l ++ [(n, k)]) ∧ (∀ z, z < 12 → rd (out 0) z = rd q z) ∧
      rd (out 0) 13 = rd q 13 + n * k ∧ rd (out 0) 14 = rd q 14 + n := by
  have sq := h.size; have cnt := h.cnt
  obtain ⟨b1, b2, b3⟩ := hb
  have five : ∀ a b c d e z, rd (wr (wr (wr (wr (wr q (16 + rd q 12) a) (48 + rd q 12) b) 12 c) 13 d) 14 e) z = if z = 14 then e else if z = 13 then d else
      if z = 12 then c else if z = 48 + rd q 12 then b else if z = 16 + rd q 12 then a else rd q z := fun a b c d e z => by
    simp only [rd_wr, size_wr, sq, Nat.reduceLT, and_true, show 16 + rd q 12 < 128 by omega, show 48 + rd q 12 < 128 by omega]
  vc_start
  vc!
  · refine ⟨⟨by simp [sq], by rw [five]; simp [cnt], by rw [five]; simp [h.prods], by rw [five]; simp [h.rels], fun s hs => ?_⟩, fun z hz => ?_, by rw [five]; simp, by rw [five]; simp⟩
    · rw [List.length_append, List.length_singleton] at hs
      rw [five, five]
      by_cases c : s = l.length
      · subst c
        rw [List.getElem_concat_length rfl, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        exact ⟨rfl, rfl, b3⟩
      · rw [List.getElem_append_left (by omega)]
        repeat rw [if_neg (by omega)]
        exact h.seg s (by omega)
    · rw [five]; repeat rw [if_neg (by omega)]
  all_goals omega
theorem col_cut {n k e : Nat} (h : e < (n + 971) / 972 * k) : 0 < k ∧ 972 * (e / k) < n ∧ k * (972 * (e / k)) ≤ n * k ∧ e % k < k := by
  have k0 : 0 < k := Nat.pos_of_ne_zero fun c => by rw [c] at h; omega
  have a : e / k < (n + 971) / 972 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  exact ⟨k0, by omega, by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega), Nat.mod_lt _ k0⟩
/-- o holds the column z. -/
def IsCol (o : Vec) (z : Nat × Nat × Nat × Nat) : Prop := o.size = 4 ∧ rd o 0 = z.1 ∧ rd o 1 = z.2.1 ∧ rd o 2 = z.2.2.1 ∧ rd o 3 = z.2.2.2 ∧
  z.1 < 2 ^ 31 ∧ z.2.1 < 128 ∧ z.2.2.1 ≤ 972 ∧ z.2.2.2 < 2 ^ 30
theorem IsCol.zero : IsCol (zeros 4) (0, 0, 0, 0) := ⟨size_zeros, rd_zeros, rd_zeros, rd_zeros, rd_zeros, by decide⟩
section
variable {D : RowD} {sx tl q : Vec} (h : RowOk D sx tl q)
include h
theorem pair_spec {v : Vec} (t : Nat) (hv : v.size = 2) (ht : t < 2 ^ 40) : j_pair.Does O [t] [v, sx, q] fun _ out => (out 0).size = 2 ∧
    rd (out 0) 0 = (if t < D.n then D.u t else 0).val ∧ rd (out 0) 1 = (if t < D.n then D.v t else 0).val := by
  have bs := h.bnd; have sm := h.small; have sq := h.seg.1.size
  have p7 := h.par.1; have h1 := h.head.1; have h2 := h.head.2
  vc_start
  vc_split
  · have c : t < rd q 1 := by simpa using hc
    rw [if_pos (show t < D.n by omega), if_pos (show t < D.n by omega)]
    vc_split
    · rw [if_pos (by simpa using hc)] at h2
      obtain ⟨a1, a2⟩ := h2.1.word c
      vc
      · rw [h2.2 t c, ← a2, ← h_load64.1]
        refine ⟨by simp [hv], ?_, ?_⟩ <;> simp [rd_wr, hv]
      all_goals omega
    · rw [if_neg (by simpa using hc)] at h2
      obtain ⟨r', A, ρ, ρ', g1, g2, g3⟩ := h2
      have k : t / 2 ^ 1 < r' := by omega
      obtain ⟨w1, w2, w3⟩ := g2 (by omega)
      obtain ⟨a1, a2⟩ := w1.word k; obtain ⟨b1, b2⟩ := w2.word k; obtain ⟨c1, c2⟩ := w3.word k
      obtain ⟨e1, e2, e3, e4⟩ := g3 _ k
      have v1 := c_val_lt (A (t / 2 ^ 1)); have v2 := c_val_lt (ρ (t / 2 ^ 1))
      vc_step 1
      have er : r = (ρ (t / 2 ^ 1)).val := h_load64.1.trans b2
      vc_split
      · have d : t = 2 * (t / 2 ^ 1) := by omega
        rw [← d] at e1 e2
        vc_step 1
        have ea : a = (A (t / 2 ^ 1)).val := h_load64.1.trans a2
        vc
        · rw [e1, e2, ← eq_valP h_j_sub.1 (by rw [h_j_sub.2, ea, er, nat_val, nat_val]),
            ← eq_valP h_j_add.1 (by rw [h_j_add.2, ea, er, nat_val, nat_val])]
          refine ⟨by simp [hv], ?_, ?_⟩ <;> simp [rd_wr, hv]
        all_goals first | exact Md.P | omega
      · have d : t = 2 * (t / 2 ^ 1) + 1 := by omega
        rw [← d] at e3 e4
        vc
        · rw [e3, e4, ← er, ← c2, ← h_load64.1]
          refine ⟨by simp [hv], ?_, ?_⟩ <;> simp [rd_wr, hv]
        all_goals omega
  · have c : ¬ t < rd q 1 := by simpa using hc
    vc_split
    · have d : t < D.n := by rw [← p7]; simpa using hc
      obtain ⟨a1, a2⟩ := h.rest.1.word (k := t - rd q 1) (by omega)
      obtain ⟨b1, b2⟩ := h.rest.2.word (k := t - rd q 1) (by omega)
      rw [show rd q 1 + (t - rd q 1) = t by omega] at a2 b2
      vc
      · rw [if_pos d, if_pos d, ← a2, ← b2, ← h_load64.1, ← h_load64_0.1]
        refine ⟨by simp [hv], ?_, ?_⟩ <;> simp [rd_wr, hv]
      all_goals omega
    · have d : ¬ t < D.n := by rw [← p7]; simpa using hc
      vc
      rw [if_neg d, if_neg d]
      refine ⟨by simp [hv], ?_, ?_⟩ <;> simp [rd_wr, hv] <;> rfl
theorem cfind_spec {o : Vec} {e : Nat} (ho : o.size = 4) (he : e < 2 ^ 30) : j_cfind.Does O [e] [o, q] fun _ out => IsCol (out 0) (D.col e) := by
  obtain ⟨g, ln, b13, b14⟩ := h.seg
  obtain ⟨-, -, p9, p11⟩ := h.par
  have sq := g.size; have cnt := g.cnt
  have bl : bit (rd q 9 ≠ 0) ≤ 1 := bit_le
  vc_start
  vc_step 5
  vc_for (d = 0 ∧ o = zeros 4 ∧ D.col e = colOf (D.l.drop s) r p b ∧ p + ((D.l.drop s).map fun s => s.1 * s.2).sum = rd q 13 ∧
    b + ((D.l.drop s).map (·.1)).sum = rd q 14 ∧ r ≤ e) ∨ (d ≠ 0 ∧ IsCol o (D.col e))
  · rw [ho]
    by_cases c : e + bit (D.nt ≠ 0) < D.m
    · refine .inl ⟨?_, rfl, if_pos c, by rw [g.prods]; simp, by rw [g.rels]; simp, Nat.le_refl _⟩
      rw [← p9] at c; exact bit_neg (by omega)
    · refine .inr ⟨?_, by rw [RowD.col, if_neg c]; exact IsCol.zero⟩
      rw [← p9] at c; rw [bit_pos (by omega)]; decide
  · have sl : s < D.l.length := by omega
    vc_split
    · obtain ⟨-, i1, i2, i3, i4, i5⟩ := inv.resolve_right fun x => x.1 (by simpa using hc)
      obtain ⟨g1, g2, g3⟩ := g.seg s sl
      rw [List.drop_eq_getElem_cons sl] at i2 i3 i4
      rw [List.map_cons, List.sum_cons] at i3 i4
      rw [colOf] at i2
      generalize D.l[s].1 = n at *
      generalize D.l[s].2 = k at *
      have wb : (n + 971) / 972 * k ≤ 2 ^ 30 * 128 := Nat.mul_le_mul (by omega) (by omega)
      vc_step 3
      vc_split
      · have c : r < (n + 971) / 972 * k := by rw [← hw]; simpa using hc
        obtain ⟨c1, c2, c3, c4⟩ := col_cut c
        rw [if_pos c] at i2
        subst i1
        vc!
        · refine .inr ⟨by decide, ?_⟩
          rw [i2]
          refine ⟨by simp, by simp [rd_wr], by simp [rd_wr], ?_, by simp [rd_wr], ?_⟩
          · simp only [rd_wr, size_wr, size_zeros]; simp; split <;> omega
          · dsimp only; omega
        all_goals omega
      · have c : ¬ r < (n + 971) / 972 * k := by rw [← hw]; simpa using hc
        rw [if_neg c, ← hw] at i2
        vc!
        · exact .inl ⟨by simpa using hc_0, i1, i2, by omega, by omega, by omega⟩
        all_goals omega
    · vc
      exact .inr (inv.resolve_left fun x => hc (by simpa using x.1))
  · vc
    refine inv.elim (fun x => ?_) fun x => x.2
    rw [x.2.1, x.2.2.1, List.drop_eq_nil_of_le (by omega)]
    exact IsCol.zero
theorem col_spec {o w big gam : Vec} {γ : EP} {e : Nat} (ho : o.size = 4 ∧ rd o 3 < 2 ^ 30) (hw : IsE XP w (scE * γ ^ (D.w0 + rd o 3 + 1)))
    (hb : IsE XP big (scE * γ ^ 972)) (hγ : IsE XP gam γ) (he : e < 2 ^ 30) :
    j_col.Does O [e] [o, w, big, gam, q] fun _ out => IsCol (out 0) (D.col e) ∧ IsE XP (out 1) (scE * D.wt γ e) := by
  have sw := (isE_iff.1 hw).1; have sb := (isE_iff.1 hb).1; have sγ := (isE_iff.1 hγ).1
  have sq := h.seg.1.size; have p8 := h.par.2.1; have w0 := h.sizes.2.2.2.2
  obtain ⟨so, bo⟩ := ho
  generalize hi0 : rd o 3 = i0 at hw bo
  vc_start
  vc_step 1
  vc_call cfind_spec O h so he
  have C := h_j_cfind
  obtain ⟨c0, -, -, -, c3, -, -, -, c4⟩ := h_j_cfind
  vc_split
  · vc_call eby_spec O Md.P extOk_P hw hb
    vc
    refine ⟨C, h_j_eby.cast ?_⟩
    rw [RowD.wt, show D.w0 + (D.col e).2.2.2 + 1 = D.w0 + i0 + 1 + 972 by omega, Semiring.pow_add γ (D.w0 + i0 + 1) 972, Semiring.mul_assoc]
  · vc_split
    · vc_call epow_spec O Md.P extOk_P (e := rd q 8 + rd o 3 + 1) hw.1 hγ (by omega)
      vc
      exact ⟨C, h_j_epow.cast (by rw [RowD.wt, ← c3, ← p8]; rfl)⟩
    · vc
      exact ⟨C, hw.cast (by rw [RowD.wt, show (D.col e).2.2.2 = i0 by omega])⟩
theorem lane_spec {x y o : Vec} {e c : Nat} (hx : x.size = 7776) (hy : y.size = 7776) (ho : IsCol o (D.col e)) (hc : c < 8) :
    j_lane.Does O [c] [x, y, sx, q, o] fun _ out => (out 0).size = 7776 ∧ (out 1).size = 7776 ∧ ∀ j k, j < 972 → k < 8 →
      rd (out 0) (8 * j + k) = (if k = c then (D.get D.u e j).val else rd x (8 * j + k)) ∧
      rd (out 1) (8 * j + k) = if k = c then (D.get D.v e j).val else rd y (8 * j + k) := by
  obtain ⟨so, o0, o1, o2, -, b0, b1, b2, -⟩ := ho
  have sq := h.seg.1.size; have p7 := h.par.1; have nb := h.sizes.2.2.1
  vc_start
  vc_for ∀ i k, i < 972 → k < 8 → rd x (8 * i + k) = (if k = c ∧ i < j then (D.get D.u e i).val else rd x₀ (8 * i + k)) ∧
    rd y (8 * i + k) = if k = c ∧ i < j then (D.get D.v e i).val else rd y₀ (8 * i + k)
  · intro i k _ _; rw [if_neg (by omega), if_neg (by omega)]; exact ⟨rfl, rfl⟩
  · have m : rd o 1 * j ≤ 128 * 972 := Nat.mul_le_mul (by omega) (by omega)
    have g : ∀ f : Nat → FP, (if (if j < rd o 2 then rd o 0 + rd o 1 * j else rd q 7) < D.n then f (if j < rd o 2 then rd o 0 + rd o 1 * j else rd q 7) else 0) =
        D.get f e j := fun f => by
      rw [RowD.get, ← o0, ← o1, ← o2]
      by_cases a : j < rd o 2
      · simp only [a, if_true, true_and]
      · rw [if_neg a, if_neg (by omega), if_neg (by omega)]
    vc_call pair_spec O h (if j < rd o 2 then rd o 0 + rd o 1 * j else rd q 7) sz_v (by split <;> omega)
    obtain ⟨k1, k2, k3⟩ := h_j_pair
    rw [g] at k2 k3
    vc
    intro i k hi hk
    by_cases z : i = j ∧ k = c
    · obtain ⟨rfl, rfl⟩ := z
      rw [rd_wr_same (by omega), rd_wr_same (by omega), if_pos (by omega), if_pos (by omega)]; exact ⟨k2, k3⟩
    · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), (inv i k hi hk).1, (inv i k hi hk).2]
      by_cases a : k = c ∧ i < j
      · rw [if_pos a, if_pos a, if_pos (by omega), if_pos (by omega)]; exact ⟨rfl, rfl⟩
      · rw [if_neg a, if_neg a, if_neg (by omega), if_neg (by omega)]; exact ⟨rfl, rfl⟩
  · vc
    refine ⟨by omega, by omega, fun j k hj hk => ?_⟩
    simpa only [hj, and_true] using inv j k hj hk
end
end Threshold.JPf
