import MoulinProg.CMul
/-! Weights and factors of a row. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
open Lean.Grind Threshold.Num
variable (O : Oracle)
theorem getD_append_left' {l l' : List Nat} {t : Nat} (h : t < l.length) : (l ++ l').getD t 0 = l.getD t 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]
theorem getD_append_right' {l l' : List Nat} {t : Nat} (h : l.length ≤ t) : (l ++ l').getD t 0 = l'.getD (t - l.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD]
theorem segRows_snoc (l : List (Nat × Nat)) (n k : Nat) : segRows (l ++ [(n, k)]) 0 =
    segRows l 0 ++ (List.range n).flatMap fun r => List.replicate k ((l.map (·.1)).sum + r + 1) := by
  rw [segRows_append, segRows, segRows, List.append_nil, Nat.zero_add]
theorem SegOk.skip {q q' : Vec} {l} {n k : Nat} (h : SegOk q l) (e : n * k = 0) (hs : q'.size = 128) (h14 : rd q' 14 = rd q 14 + n)
    (o : ∀ z, z ≠ 14 → rd q' z = rd q z) : SegOk q' (l ++ [(n, k)]) := by
  have r : segRows (l ++ [(n, k)]) 0 = segRows l 0 := by
    rw [segRows_snoc, List.eq_nil_of_length_eq_zero ((block_length n k _).trans e), List.append_nil]
  have e12 := o 12 (by omega); have e13 := o 13 (by omega)
  refine ⟨hs, by rw [e12, List.length_append]; have := h.cnt; omega, by rw [e13, r]; exact h.prods, by rw [h14, h.rels]; simp, ?_, ?_, fun s c => ?_⟩
  · rw [e12, o 16 (by omega)]; exact h.first
  · rw [e12, e13]; exact h.none
  · rw [e12] at c
    rw [e12, e13, h14, r, o (80 + s) (by omega), o (16 + s) (by omega), o (48 + s) (by omega), o (16 + (s + 1)) (by omega)]
    obtain ⟨a1, a2, a3, a4⟩ := h.step s c
    exact ⟨a1, a2, by omega, a4⟩
theorem SegOk.push {q q' : Vec} {l} {n k : Nat} (h : SegOk q l) (hl : l.length < 32) (hn : n ≠ 0) (hk : k ≠ 0) (hs : q'.size = 128)
    (h12 : rd q' 12 = rd q 12 + 1) (h13 : rd q' 13 = rd q 13 + n * k) (h14 : rd q' 14 = rd q 14 + n) (a : rd q' (16 + rd q 12) = rd q 13)
    (b : rd q' (48 + rd q 12) = rd q 14) (c : rd q' (80 + rd q 12) = k)
    (o : ∀ z, 16 ≤ z → z ≠ 16 + rd q 12 → z ≠ 48 + rd q 12 → z ≠ 80 + rd q 12 → rd q' z = rd q z) : SegOk q' (l ++ [(n, k)]) := by
  have nk : 0 < n * k := Nat.mul_pos (by omega) (by omega)
  have cnt := h.cnt; have pr := h.prods
  refine ⟨hs, by rw [h12, List.length_append]; simp; omega, by rw [h13, segRows_snoc, List.length_append, block_length, pr],
    by rw [h14, h.rels]; simp, fun _ => ?_, fun x => by omega, fun s x => ?_⟩
  · by_cases z : rd q 12 = 0
    · rw [z] at a; rw [a]; exact h.none z
    · rw [o 16 (by omega) (by omega) (by omega) (by omega)]; exact h.first (by omega)
  · rw [h12, h13, h14, segRows_snoc]
    by_cases z : s = rd q 12
    · subst z
      rw [a, b, c, if_neg (by omega)]
      refine ⟨by omega, by omega, by omega, fun y => by omega, fun t t1 t2 => ?_⟩
      rw [getD_append_right' (by omega), block_getD _ _ _ _ (by omega), ← pr, h.rels]
    · obtain ⟨a1, a2, a3, a4, a5⟩ := h.step s (by omega)
      rw [o (80 + s) (by omega) (by omega) (by omega) (by omega), o (16 + s) (by omega) (by omega) (by omega) (by omega),
        o (48 + s) (by omega) (by omega) (by omega) (by omega), if_pos (by omega)]
      by_cases y : s + 1 = rd q 12
      · rw [y, a]
        rw [if_neg (by omega)] at a5
        exact ⟨a1, by omega, by omega, fun _ => a2, fun t t1 t2 => by rw [getD_append_left' (by omega)]; exact a5 t t1 t2⟩
      · have a6 := (h.step (s + 1) (by omega)).2.1
        rw [o (16 + (s + 1)) (by omega) (by omega) (by omega) (by omega)]
        rw [if_pos (by omega)] at a5
        exact ⟨a1, by omega, by omega, fun _ => a4 (by omega), fun t t1 t2 => by rw [getD_append_left' (by omega)]; exact a5 t t1 t2⟩
theorem W8.word {a : Vec} {o n k : Nat} {f : Nat → FP} (h : W8 a o n f) (hk : k < n) :
    o + 8 * k + 8 ≤ a.size ∧ Num.le (slice a (o + 8 * k) 8).toList 0 8 = (f k).val :=
  ⟨by have := h.1; omega, by rw [le_slice_zero (Nat.le_refl _)]; exact h.2 k hk⟩
theorem eq_valP {r : Nat} {v : FP} (h : r < 16291530649) (e : (nat r : FP) = v) : r = v.val := by rw [← e, val_nat h]
theorem rd_six {q : Vec} (sq : q.size = 128) {s : Nat} (hs : s < 32) (a b k e c d z : Nat) :
    rd (wr (wr (wr (wr (wr (wr q (16 + s) a) (48 + s) b) (80 + s) k) 12 e) 13 c) 14 d) z = if z = 14 then d else if z = 13 then c else
      if z = 12 then e else if z = 80 + s then k else if z = 48 + s then b else if z = 16 + s then a else rd q z := by
  simp only [rd_wr, size_wr, sq, Nat.reduceLT, and_true, show 16 + s < 128 by omega, show 48 + s < 128 by omega, show 80 + s < 128 by omega]
theorem seg_spec {q : Vec} {l} (n k : Nat) (h : SegOk q l) (hl : l.length < 32) (hb : rd q 13 + n * k < 2 ^ 40 ∧ rd q 14 + n < 2 ^ 40 ∧ k < 2 ^ 20) :
    j_cseg.Does O [n, k] [q] fun _ out => SegOk (out 0) (l ++ [(n, k)]) ∧ (∀ z, z < 12 → rd (out 0) z = rd q z) ∧
      rd (out 0) 13 = rd q 13 + n * k ∧ rd (out 0) 14 = rd q 14 + n := by
  have sq := h.size; have cnt := h.cnt
  obtain ⟨b1, b2, b3⟩ := hb
  vc_start
  vc_split
  · have c : k ≠ 0 ∧ n ≠ 0 := by
      constructor <;> intro z <;> simp [z, bit] at hc
    vc!
    · refine ⟨h.push hl c.2 c.1 (by simp [sq]) ?_ ?_ ?_ ?_ ?_ ?_ fun z z1 z2 z3 z4 => ?_, fun z hz => ?_, ?_, ?_⟩
      all_goals
        rw [rd_six sq (by omega)]
        repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])
    all_goals omega
  · have c : n * k = 0 := by
      by_cases z : k = 0
      · rw [z]; rfl
      · by_cases y : n = 0
        · rw [y, Nat.zero_mul]
        · simp [z, y, bit] at hc
    vc!
    · refine ⟨h.skip c (by simp [sq]) (rd_wr_same (by omega)) fun z hz => rd_wr_ne hz, fun z hz => rd_wr_ne (by omega), ?_, rd_wr_same (by omega)⟩
      rw [rd_wr_ne (by omega), c]; rfl
    all_goals omega
section
variable {D : RowD} {sx tl q : Vec} (h : RowOk D sx tl q)
include h
theorem RowOk.mono {s t : Nat} (hs : s ≤ t) (ht : t < D.n) : D.ι s ≤ D.ι t ∧ D.ι t < 2 ^ 30 := by
  obtain ⟨l, -, -, b, e, k⟩ := h.seg
  have := segRows_mono l hs (e ▸ ht)
  rw [k s (by omega), k t ht]; omega
theorem iota_spec {t : Nat} (ht : t < D.n) : j_iota.Does O [t] [q] fun r _ => r = D.ι t := by
  obtain ⟨l, g, ln, b, e, k⟩ := h.seg
  have sq := g.size; have cnt := g.cnt; have pr := g.prods; have rl := g.rels
  have nb : D.n < 2 ^ 30 := by
    obtain ⟨-, c, d, -⟩ := h.sizes
    omega
  have z : 0 < rd q 12 := Nat.pos_of_ne_zero fun c => by have := g.none c; omega
  have f := g.first z
  have up : ∀ a b, a < b → b < rd q 12 → rd q (16 + a) < rd q (16 + b) := fun a b ab => by
    induction b with
    | zero => omega
    | succ b ih =>
      intro c
      have := (g.step b (by omega)).2.2.2.1 c
      by_cases y : a = b
      · subst y; exact this
      · have := ih (by omega) (by omega); omega
  vc_start
  vc_step 1
  vc_for s < u ∧ rd q (16 + s) ≤ t ∧ ∀ w, s < w → w < u → t < rd q (16 + w)
  · exact ⟨by omega, Nat.le_trans (Nat.le_of_eq f) (Nat.zero_le _), fun w a b => by omega⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    vc_split
    · vc!
      exact ⟨by omega, by simpa using hc, fun w a b => by omega⟩
    · vc!
      refine ⟨by omega, i2, fun w a b => ?_⟩
      by_cases y : w = u
      · subst y; simpa using hc
      · exact i3 w a (by omega)
  · obtain ⟨i1, i2, i3⟩ := inv
    have s1 : s < rd q 12 := by omega
    obtain ⟨a1, a2, a3, -, a5⟩ := g.step s s1
    have a6 := a5 t i2 (by split; exact i3 _ (by omega) (by omega); omega)
    have dv : (t - rd q (16 + s)) / rd q (80 + s) ≤ t := Nat.le_trans (Nat.div_le_self _ _) (by omega)
    vc_step 1
    vc_split
    · vc!
      · rw [k t ht, a6, hr]
      all_goals omega
    · have y : rd q (80 + s) = 1 := by simpa using hc
      vc!
      · rw [k t ht, a6, y, Nat.div_one]; omega
      all_goals omega
theorem pair_spec {v : Vec} (t : Nat) (hv : v.size = 2) (ht : t < 2 ^ 40) : j_pair.Does O [t] [v, sx, q] fun _ out => (out 0).size = 2 ∧
    rd (out 0) 0 = (if t < D.n then D.u t else 0).val ∧ rd (out 0) 1 = (if t < D.n then D.v t else 0).val := by
  have bs := h.bnd; have sm := h.small; have sq : q.size = 128 := by obtain ⟨l, g, -⟩ := h.seg; exact g.size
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
theorem wnext_spec {w g gam : Vec} {γ a : EP} {t i : Nat} (hw : IsE XP w a) (hg : IsW g (scE * γ)) (hγ : IsE XP gam γ) (ht : t < D.n) (hi : i ≤ D.ι t) :
    j_wnext.Does O [t, i] [w, g, gam, q] fun r out => r = D.ι t ∧ IsE XP (out 0) (a * γ ^ (D.ι t - i)) := by
  have m := (h.mono (Nat.le_refl t) ht).2
  have sw := (isE_iff.1 hw).1; have sg := hg.1; have sγ := (isE_iff.1 hγ).1
  have sq : q.size = 128 := by obtain ⟨l, g, -⟩ := h.seg; exact g.size
  vc_start
  vc_call iota_spec O h ht
  vc_split
  · have c : D.ι t = i + 1 := by rw [← h_j_iota]; simpa using hc
    vc_call wmul_spec O hw hg
    vc
    refine ⟨h_j_iota, ?_⟩
    rw [c, Nat.add_sub_cancel_left, Semiring.pow_one]; exact h_j_wmul
  · vc_split
    · vc_call epow_spec O Md.P extOk_P (e := n - i) (size_zeros.trans dimP.symm) hγ (by omega)
      vc_call eby_spec O Md.P extOk_P hw h_j_epow
      vc
      exact ⟨h_j_iota, h_j_iota ▸ h_j_eby⟩
    · have c : n = i := by simpa using hc
      vc
      refine ⟨h_j_iota, ?_⟩
      rw [show a * γ ^ (D.ι t - i) = a by rw [← h_j_iota, c, Nat.sub_self, Semiring.pow_zero]; grind]; exact hw
theorem starts_spec {w ix gam : Vec} {γ : EP} (hw : w.size = 7776) (hx : ix.size = 972) (hγ : IsE XP gam γ) :
    j_starts.Does O [] [w, ix, gam, q] fun _ out => (out 0).size = 7776 ∧ (out 1).size = 972 ∧ ∀ j, j < 972 →
      IsE XP (slice (out 0) (8 * j) 8) (scE * γ ^ (D.w0 + rd (out 1) j)) ∧ (D.m * j < D.n → rd (out 1) j = D.ι (D.m * j)) := by
  obtain ⟨p7, p8, -, p11⟩ := h.par
  obtain ⟨-, s2, -, -, s3⟩ := h.sizes
  have sγ := (isE_iff.1 hγ).1
  have sq : q.size = 128 := by obtain ⟨l, g, -⟩ := h.seg; exact g.size
  vc_start
  vc_step 2
  vc_call epow_spec O Md.P extOk_P (e := rd q 8) (size_zeros.trans dimP.symm) hγ (by omega)
  vc_call epow_spec O Md.P extOk_P (e := 0) (size_zeros.trans dimP.symm) hγ (by omega)
  vc_for IsE XP u (scE * γ ^ (D.w0 + i)) ∧ IsE XP e (scE * γ ^ d) ∧ (∀ t, D.m * j ≤ t → t < D.n → i ≤ D.ι t) ∧ ∀ k, k < j →
    IsE XP (slice w (8 * k) 8) (scE * γ ^ (D.w0 + rd ix k)) ∧ (D.m * k < D.n → rd ix k = D.ι (D.m * k))
  · exact ⟨by rw [← p8]; exact h_j_epow_0, h_j_epow, fun _ _ _ => Nat.zero_le _, fun k c => by omega⟩
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    have j1 : j < 972 := by omega
    have j2 : D.m * j ≤ 2559 * 972 := Nat.mul_le_mul s2 (by omega)
    have j3 : rd q 11 * j = D.m * j := by rw [p11]
    have j4 : D.m * j ≤ D.m * (j + 1) := Nat.mul_le_mul_left _ (by omega)
    vc_cut IsE XP u (scE * γ ^ (D.w0 + i)) ∧ IsE XP e (scE * γ ^ d) ∧ (∀ t, D.m * j ≤ t → t < D.n → i ≤ D.ι t) ∧ (D.m * j < D.n → i = D.ι (D.m * j))
    · vc_split
      · have c : D.m * j < D.n := by rw [← j3, ← p7]; simpa using hc
        have m := (h.mono (Nat.le_refl _) c).2
        have le := i3 _ (Nat.le_refl _) c
        vc_call iota_spec O h (t := rd q 11 * j) (j3 ▸ c)
        rw [j3] at h_j_iota
        vc_cut d = n - i ∧ IsE XP e (scE * γ ^ d)
        · vc_split
          · vc_step 1
            vc_call epow_spec O Md.P extOk_P (e := d) i2.1 hγ (by omega)
            vc
            exact ⟨hd, h_j_epow⟩
          · vc
            exact ⟨by omega, i2⟩
        · vc_call eby_spec O Md.P extOk_P i1 hcut.2
          vc
          refine ⟨?_, hcut.2, fun t t1 t2 => ?_, fun _ => by omega⟩
          · rw [show scE * γ ^ (D.w0 + n) = scE * γ ^ (D.w0 + i) * γ ^ d by
              rw [show D.w0 + n = D.w0 + i + d by omega, Semiring.pow_add γ (D.w0 + i) d]; grind]
            exact h_j_eby
          · have := (h.mono t1 t2).1; omega
      · have c : ¬ D.m * j < D.n := by rw [← j3, ← p7]; simpa using hc
        vc
        exact ⟨i1, i2, i3, fun x => absurd x c⟩
    · obtain ⟨c1, c2, c3, c4⟩ := hcut
      have su := (isE_iff.1 c1).1
      vc
      refine ⟨c1, c2, fun t t1 t2 => c3 t (by omega) t2, fun k hk => ?_⟩
      by_cases y : k = j
      · subst y; rw [rd_wr_same (by omega), slice_splice_same su (by omega)]; exact ⟨c1, c4⟩
      · rw [rd_wr_ne y, slice_splice_out (by omega)]; exact i4 k (by omega)
  · vc
    exact ⟨by omega, by omega, fun k hk => inv.2.2.2 k (by omega)⟩
theorem gather_spec {x y : Vec} {p : Nat} (hx : x.size = 7776) (hy : y.size = 7776) (bx : Bnd x Fields.P) (bY : Bnd y Fields.P) (hp : p < 4096) :
    j_gather.Does O [p] [x, y, sx, q] fun _ out => (out 0).size = 7776 ∧ (out 1).size = 7776 ∧ Bnd (out 0) Fields.P ∧ Bnd (out 1) Fields.P ∧
      ∀ j c, j < 972 → c < 8 → let t := D.m * j + p + c
        rd (out 0) (8 * j + c) = (if t < D.n then D.u t else 0).val ∧ rd (out 1) (8 * j + c) = (if t < D.n then D.v t else 0).val := by
  obtain ⟨-, -, -, p11⟩ := h.par
  obtain ⟨-, s2, -⟩ := h.sizes
  have sq : q.size = 128 := by obtain ⟨l, g, -⟩ := h.seg; exact g.size
  vc_start
  vc_for Bnd x Fields.P ∧ Bnd y Fields.P ∧ ∀ a b, a < j → b < 8 →
    rd x (8 * a + b) = (if D.m * a + p + b < D.n then D.u (D.m * a + p + b) else 0).val ∧
    rd y (8 * a + b) = (if D.m * a + p + b < D.n then D.v (D.m * a + p + b) else 0).val
  · exact ⟨bx, bY, fun a b c => by omega⟩
  · have j1 : j < 972 := by omega
    have j2 : D.m * j ≤ 2559 * 972 := Nat.mul_le_mul s2 (by omega)
    have j3 : rd q 11 * j = D.m * j := by rw [p11]
    vc_for Bnd x Fields.P ∧ Bnd y Fields.P ∧ ∀ a b, a < j ∨ a = j ∧ b < c → b < 8 →
      rd x (8 * a + b) = (if D.m * a + p + b < D.n then D.u (D.m * a + p + b) else 0).val ∧
      rd y (8 * a + b) = (if D.m * a + p + b < D.n then D.v (D.m * a + p + b) else 0).val
    · exact ⟨inv.1, inv.2.1, fun a b c d => inv.2.2 a b (by omega) d⟩
    · vc_call pair_spec O h (rd q 11 * j + p + c) sz_v (by omega)
      obtain ⟨k1, k2, k3⟩ := h_j_pair
      rw [j3] at k2 k3
      vc
      refine ⟨inv.1.wr (k2 ▸ val_lt _), inv.2.1.wr (k3 ▸ val_lt _), fun a b d e => ?_⟩
      by_cases z : a = j ∧ b = c
      · obtain ⟨rfl, rfl⟩ := z
        rw [rd_wr_same (by omega), rd_wr_same (by omega)]; exact ⟨k2, k3⟩
      · rw [rd_wr_ne (by omega), rd_wr_ne (by omega)]; exact inv.2.2 a b (by omega) e
    · vc
      exact ⟨inv.1, inv.2.1, fun a b c d => inv.2.2 a b (by omega) d⟩
  · vc
    exact ⟨by omega, by omega, inv.1, inv.2.1, fun a b c d => inv.2.2 a b (by omega) d⟩
end
end Threshold.JPf
