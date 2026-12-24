import MoulinProg.CRow
/-! Sums of products that are reduced late, and values at the odd points. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)

theorem coord_lsum (l : List Nat) (f : Nat → EP) {k : Nat} (hk : k < 12) : XP.coord (lsum l f) k = lsum l fun j => XP.coord (f j) k := by
  induction l with
  | nil => exact XP.coord_zero k (by rw [dimP]; exact hk)
  | cons a l ih => rw [lsum_cons, lsum_cons, XP.coord_add _ _ _ (by rw [dimP]; exact hk), ih]
/-- The n rows of a hold f, in words of at most B. -/
def AccE (a : Vec) (n B : Nat) (f : Nat → EP) : Prop := a.size = 12 * n ∧ ∀ z, z < 12 * n → rd a z ≤ B ∧ (nat (rd a z) : FP) = XP.coord (f (z / 12)) (z % 12)
theorem AccE.congr {a n B B' f g} (h : AccE a n B f) (hb : B ≤ B') (e : ∀ j, j < n → f j = g j) : AccE a n B' g := ⟨h.1, fun z hz => by
  rw [← e _ (by omega)]; exact ⟨Nat.le_trans (h.2 z hz).1 hb, (h.2 z hz).2⟩⟩
theorem AccE.part {a n B f} (h : AccE a n B f) (k m : Nat) (hk : k + m ≤ n) : AccE (slice a (12 * k) (12 * m)) m B fun j => f (k + j) :=
  ⟨size_slice (by have := h.1; omega), fun z hz => by
    have := h.2 (12 * k + z) (by omega)
    rwa [show (12 * k + z) / 12 = k + z / 12 by omega, show (12 * k + z) % 12 = z % 12 by omega, ← rd_slice_lt hz] at this⟩
theorem AccE.join {h a b B f} (sh : h.size = 23328) (ha : AccE a 972 B f) (hb : AccE b 972 B fun j => f (972 + j)) :
    AccE (splice (splice h 0 a) 11664 b) 1944 B f := ⟨by simp [sh], fun z hz => by
  have := ha.1; have := hb.1
  by_cases c : z < 11664
  · rw [rd_splice_out (by omega), rd_splice_in (by omega) (by omega) (by omega)]; exact ha.2 z c
  · have := hb.2 (z - 11664) (by omega)
    dsimp only at this
    rwa [rd_splice_in (by omega) (by omega) (by rw [size_splice]; omega), show z / 12 = 972 + (z - 11664) / 12 by omega, show z % 12 = (z - 11664) % 12 by omega]⟩
theorem IsEs.acc {a n f} (h : IsEs a n f) : AccE a n 16291530649 f := ⟨h.1, fun z hz => by rw [h.2 z hz, nat_val]; exact ⟨Nat.le_of_lt (c_val_lt _), rfl⟩⟩

/-- The value at ε of the polynomial with the values X at the even points. -/
noncomputable def itp (X : Nat → EP) (ε : FP) : EP :=
  lsum (List.range 972) fun j => XP.emb (lag (fun j => zetaL ^ (2 * j)) (List.range 972) j ε) * X j
theorem coord_itp (X : Nat → EP) (ε : FP) {k : Nat} (hk : k < 12) :
    XP.coord (itp X ε) k = interp (fun j => zetaL ^ (2 * j)) (List.range 972) (fun j => XP.coord (X j) k) ε := by
  rw [itp, coord_lsum _ _ hk, interp]
  exact lsum_congr fun j _ => XP.coord_smul _ _ _ (by rw [dimP]; exact hk)
theorem itp_split (w : EP) (b : Nat → FP) (Y Z : Nat → EP) (ε : FP) (e : ∀ j, Z j = w * XP.emb (b j) + Y j) :
    itp Z ε = w * XP.emb (interp (fun j => zetaL ^ (2 * j)) (List.range 972) b ε) + itp Y ε := by
  rw [interp, XP.hom.lsum, itp, itp, ← lsum_mul_left, ← lsum_add]
  refine lsum_congr fun j _ => ?_
  rw [e j, XP.hom.mul]; grind
theorem lag_pts {F : Type} [Lean.Grind.Field F] {pt pt' : Nat → F} {n j : Nat} (e : ∀ k, k < n → pt k = pt' k) (hj : j < n) (x : F) :
    lag pt (List.range n) j x = lag pt' (List.range n) j x :=
  lprod_congr fun k hk => by rw [e k (List.mem_range.1 (List.mem_filter.1 hk).1), e j hj]
theorem f1_itp (m : Nat) (a : Nat → EP) (ε : FP) (e : Nat) : (trueFold m).f1 a (XP.emb ε) e = itp (fun j => a (m * j + e)) ε := by
  refine lsum_congr fun j hj => ?_
  have hj' : j < 972 := List.mem_range.1 hj
  show lag _ (List.range 972) j _ * _ = _
  rw [XP.hom.lag, lag_pts (pt' := fun k => XP.emb (zetaL ^ (2 * k))) (fun k hk => by simp only [trueFold, if_pos hk]) hj']
  rfl
theorem even_distinct : Distinct (fun j => zetaL ^ (2 * j)) (List.range 972) := Distinct.of_inj List.nodup_range fun a ha b hb e => by
  have := zetaL_pow_inj _ _ (by have := List.mem_range.1 ha; omega) (by have := List.mem_range.1 hb; omega) e
  omega
theorem itp_node (X : Nat → EP) {j : Nat} (hj : j < 972) : itp X (zetaL ^ (2 * j)) = X j := by
  rw [itp, lsum_single List.nodup_range (List.mem_range.2 hj) fun k hk hne => by
    rw [show lag _ _ k (zetaL ^ (2 * j)) = 0 from lag_other (pt := fun j => zetaL ^ (2 * j)) (List.mem_range.2 hj) (Ne.symm hne), XP.hom.zero]; grind]
  rw [show lag _ _ j (zetaL ^ (2 * j)) = 1 from lag_self even_distinct (List.mem_range.2 hj), XP.hom.one]; grind
theorem ptF_lo {j : Nat} (h : j < 972) : ptF j = zetaL ^ (2 * j) := by rw [ptF, if_pos h]
theorem ptF_hi (j : Nat) : ptF (972 + j) = zetaL ^ (2 * j + 1) := by rw [ptF, if_neg (by omega), Nat.add_sub_cancel_left]
theorem RowsE.whole {a n f} (h : RowsE a n f) (hs : a.size = 12 * n) : IsEs a n f := ⟨hs, h.2⟩
/-- Rows after j_odd. -/
theorem odd_rows {s : Vec} {X : Nat → EP} (h : IsV s (12 * 972) fun z => interp (fun j => zetaL ^ (2 * j)) (List.range 972)
      (fun j => XP.coord (X ((12 * j + z % 12) / 12)) ((12 * j + z % 12) % 12)) (zetaL ^ (2 * (z / 12) + 1))) :
    RowsE s 972 fun j => itp X (zetaL ^ (2 * j + 1)) := by
  refine ⟨Nat.le_of_eq h.1.symm, fun z hz => ?_⟩
  rw [h.2 z hz, coord_itp _ _ (Nat.mod_lt _ (by decide))]
  refine congrArg _ (interp_congr (fun j _ => ?_) _)
  rw [show (12 * j + z % 12) / 12 = j by omega, show (12 * j + z % 12) % 12 = z % 12 by omega]

theorem c_zeros : IsE XP (zeros 12) 0 := ⟨by rw [size_zeros, dimP], fun k hk => by show _ = (XP.coord 0 k).val; rw [rd_zeros, XP.coord_zero k hk]; rfl⟩
variable (O : Oracle)
theorem normw_spec {a : Vec} {n B : Nat} {f : Nat → EP} (h : AccE a n B f) (hB : B < 2 ^ 64) : j_norm.Does O [] [a] fun _ out => IsEs (out 0) n f := by
  obtain ⟨h1, h2⟩ := h
  vc_start
  vc_for Fill a a₀ (fun z => (XP.coord (f (z / 12)) (z % 12)).val) i
  · exact Fill.start
  · have e := inv.here
    have b := h2 i (by omega)
    vc_call j_redp.spec O (rd a i) (by omega)
    vc
    exact inv.wr (by omega) (by rw [h_j_redp.1, e, ← b.2]; rfl)
  · vc
    exact ⟨by omega, fun z hz => inv.on (by omega)⟩
theorem crows_spec {h x y g : Vec} {B : Nat} {F W : Nat → EP} {X Y : Nat → Nat → FP} (hh : AccE h 972 B F) (hB : B ≤ 2 ^ 63 + 2 ^ 61) (sx : x.size = 7776)
    (sy : y.size = 7776) (sg : g.size = 192)
    (hx : ∀ j c, j < 972 → c < 8 → rd x (8 * j + c) < 2 ^ 42 ∧ (nat (rd x (8 * j + c)) : FP) = X j c ∧ rd y (8 * j + c) = (Y j c).val)
    (hg : ∀ c, c < 8 → IsTwo (slice g (24 * c) 24) (scE * W c)) : j_crows.Does O [] [h, x, y, g] fun _ out =>
      AccE (out 0) 972 (B + 2 ^ 55) fun j => F j + lsum (List.range 8) fun c => W c * XP.emb (X j c * Y j c) := by
  generalize hG : (fun j => F j + lsum (List.range 8) fun c => W c * XP.emb (X j c * Y j c)) = G
  have eG : ∀ j, G j = F j + lsum (List.range 8) fun c => W c * XP.emb (X j c * Y j c) := fun j => by rw [← hG]
  clear hG
  obtain ⟨sh, hh⟩ := hh
  vc_start
  vc_for ∀ z, (z < 12 * j → rd h z ≤ B + 2 ^ 55 ∧ (nat (rd h z) : FP) = XP.coord (G (z / 12)) (z % 12)) ∧ (12 * j ≤ z → rd h z = rd h₀ z)
  · exact fun z => ⟨fun _ => by omega, fun _ => rfl⟩
  · have L : Lazy (slice h (12 * j) 12) B (F j) := ⟨size_slice (by omega), fun k hk => by
      have := hh (12 * j + k) (by omega)
      rwa [show (12 * j + k) / 12 = j by omega, show (12 * j + k) % 12 = k by omega, ← (inv _).2 (by omega), ← rd_slice_lt hk] at this⟩
    vc_call row8_spec O (x := slice x (8 * j) 8) (y := slice y (8 * j) 8) (X := X j) (Y := Y j) L hB (size_slice (by omega)) (size_slice (by omega)) sg
      (fun c hc => by rw [rd_slice_lt hc, rd_slice_lt hc]; exact hx j c hi_j hc) hg
    obtain ⟨r1, r2⟩ := h_j_row8
    vc
    intro z
    by_cases c : 12 * j ≤ z ∧ z < 12 * j + 12
    · refine ⟨fun _ => ?_, fun _ => by omega⟩
      rw [rd_splice_in (by omega) (by omega) (by omega), show z / 12 = j by omega, show z % 12 = z - 12 * j by omega, eG]
      exact r2 _ (by omega)
    · rw [rd_splice_out (by omega)]
      exact ⟨fun _ => (inv z).1 (by omega), fun _ => (inv z).2 (by omega)⟩
  · vc
    exact ⟨by omega, fun z hz => (inv z).1 hz⟩
/-- Row j of x is put, and the other rows stay. -/
theorem rows_put {x s : Vec} {j n : Nat} {F G : Nat → EP} (sx : 12 * j + 12 ≤ x.size) (h : ∀ i, i < n → IsE XP (slice x (12 * i) 12) (if i < j then F i else G i))
    (hs : IsE XP s (F j)) : ∀ i, i < n → IsE XP (slice (splice x (12 * j) s) (12 * i) 12) (if i < j + 1 then F i else G i) := fun i hi => by
  have s8 : s.size = 12 := hs.1.trans dimP
  by_cases e : i = j
  · subst e; rw [slice_splice_same s8 sx, if_pos (by omega)]; exact hs
  · rw [slice_splice_out (by omega)]
    refine (h i hi).cast ?_
    by_cases c : i < j
    · rw [if_pos c, if_pos (by omega)]
    · rw [if_neg c, if_neg (by omega)]
theorem rows_next {x s : Vec} {j : Nat} {F : Nat → EP} (sx : 12 * j + 12 ≤ x.size) (h : ∀ i, i < j → IsE XP (slice x (12 * i) 12) (F i))
    (hs : IsE XP s (F j)) : ∀ i, i < j + 1 → IsE XP (slice (splice x (12 * j) s) (12 * i) 12) (F i) := fun i hi => by
  have s8 : s.size = 12 := hs.1.trans dimP
  by_cases e : i = j
  · subst e; rw [slice_splice_same s8 sx]; exact hs
  · rw [slice_splice_out (by omega)]; exact h i (by omega)
theorem erows_spec {h x y : Vec} {X Y : Nat → EP} (sh : h.size = 11664) (sx : x.size = 11664) (sy : y.size = 11664) (hx : RowsE x 972 X) (hy : RowsE y 972 Y) :
    j_erows.Does O [] [h, x, y] fun _ out => AccE (out 0) 972 16291530649 fun j => X j * Y j := by
  vc_start
  vc_for ∀ i, i < j → IsE XP (slice h (12 * i) 12) (X i * Y i)
  · intro i hi; omega
  · vc_call emul_spec O Md.P extOk_P ((size_slice (by omega)).trans dimP.symm) (hx.row hi_j) (hy.row hi_j)
    vc
    exact rows_next (F := fun j => X j * Y j) (by omega) inv h_j_emul
  · vc
    exact ((RowsE.of_rows (f := fun j => X j * Y j) (by omega) inv).whole (by omega)).acc
theorem ctail_spec {h tl rt tw : Vec} {n : Nat} {X Y : Nat → EP} (sh : h.size = 23328) (T : IsOdd rt tw) (hn : n ≤ 260) (st : tl.size = 6240)
    (ht : ∀ r, r < n → IsE XP (slice tl (24 * r) 12) (X r) ∧ IsE XP (slice tl (24 * r + 12) 12) (Y r)) :
    j_ctail.Does O [n] [h, tl, rt, tw] fun _ out => AccE (out 0) 1944 16291530649 fun j =>
      itp (fun r => if r < n then X r else 0) (ptF j) * itp (fun r => if r < n then Y r else 0) (ptF j) := by
  have t1 : rt.size = 1944 := T.1.1
  have t2 : tw.size = 972 := T.2.1
  have c20 : 12 < 2 ^ 20 := by decide
  vc_start
  vc_for (∀ i, i < 972 → IsE XP (slice x (12 * i) 12) (if i < r then X i else 0)) ∧ ∀ i, i < 972 → IsE XP (slice y (12 * i) 12) (if i < r then Y i else 0)
  · constructor <;> intro i hi <;> rw [slice_zeros (by omega), if_neg (by omega)] <;> exact c_zeros
  · vc
    exact ⟨rows_put (G := fun _ => 0) (by omega) inv.1 (ht r hi_r).1, rows_put (G := fun _ => 0) (by omega) inv.2 (ht r hi_r).2⟩
  · have x1 := RowsE.of_rows (f := fun r => if r < n then X r else 0) (by omega) inv.1
    have y1 := RowsE.of_rows (f := fun r => if r < n then Y r else 0) (by omega) inv.2
    clear inv
    generalize (fun r => if r < n then X r else 0) = X' at *
    generalize (fun r => if r < n then Y r else 0) = Y' at *
    vc_call erows_spec O (size_slice (by omega)) sz_x sz_y x1 y1
    have a := h_j_erows
    have sa := a.1
    vc_call odd_spec O (c := 12) (x1.whole sz_x) size_zeros T c20
    have u1 := h_j_odd.1
    vc_call odd_spec O (c := 12) (y1.whole sz_y) size_zeros T c20
    have v1 := h_j_odd.1
    vc_call erows_spec O (size_slice (by first | omega | (rw [size_splice]; omega))) u1.1 v1.1 (odd_rows (X := X') u1) (odd_rows (X := Y') v1)
    vc
    exact AccE.join sh (a.congr (Nat.le_refl _) fun j hj => by rw [ptF_lo hj, itp_node _ hj, itp_node _ hj]) (h_j_erows.congr (Nat.le_refl _) fun j _ => by rw [ptF_hi])
end Threshold.JPf
