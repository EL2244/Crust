import MoulinProg.CRow
/-! Sums of products that are reduced late, and values at the odd points. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)

theorem coord_lsum (l : List Nat) (f : Nat → EP) {k : Nat} (hk : k < 8) : XP.coord (lsum l f) k = lsum l fun j => XP.coord (f j) k := by
  induction l with
  | nil => exact XP.coord_zero k (by rw [dimP]; exact hk)
  | cons a l ih => rw [lsum_cons, lsum_cons, XP.coord_add _ _ _ (by rw [dimP]; exact hk), ih]
theorem scE_ne : scE ≠ 0 := fun h => sc_ne Md.P (XP.hom.inj (h.trans XP.hom.zero.symm))
/-- The n rows from lo on hold f divided by the scale, in words of at most B. -/
def AccAt (a : Vec) (lo n B : Nat) (f : Nat → EP) : Prop :=
  ∀ z, z < 8 * n → rd a (lo + z) ≤ B ∧ (nat (rd a (lo + z)) : FP) * sc Fields.P = XP.coord (f (z / 8)) (z % 8)
theorem AccAt.congr {a lo n B B' f g} (h : AccAt a lo n B f) (hb : B ≤ B') (e : ∀ j, j < n → f j = g j) : AccAt a lo n B' g := fun z hz => by
  rw [← e _ (by omega)]; exact ⟨Nat.le_trans (h z hz).1 hb, (h z hz).2⟩
theorem AccAt.slice {a lo n B f} (h : AccAt a lo n B f) : AccAt (slice a lo (8 * n)) 0 n B f := fun z hz => by
  rw [Nat.zero_add, rd_slice_lt hz]; exact h z hz
theorem AccAt.put {a s lo n B f} (h : AccAt s 0 n B f) (hs : s.size = 8 * n) (ha : lo + 8 * n ≤ a.size) : AccAt (splice a lo s) lo n B f := fun z hz => by
  have := h z hz
  rw [Nat.zero_add] at this
  rw [rd_splice_add (by omega) (by omega)]; exact this
theorem AccAt.out {a s o lo n B f} (h : AccAt a lo n B f) (ho : o + s.size ≤ lo ∨ lo + 8 * n ≤ o) : AccAt (splice a o s) lo n B f := fun z hz => by
  rw [rd_splice_out (by omega)]; exact h z hz
theorem rowsE_lt {a n f} (h : RowsE a n f) {z} (hz : z < 8 * n) : rd a z < 16291530649 := by rw [h.2 z hz]; exact val_lt _

/-- The value at ε of the polynomial with the values X at the even points. -/
noncomputable def itp (X : Nat → EP) (ε : FP) : EP :=
  lsum (List.range 972) fun j => XP.emb (lag (fun j => zetaL ^ (2 * j)) (List.range 972) j ε) * X j
theorem coord_itp (X : Nat → EP) (ε : FP) {k : Nat} (hk : k < 8) :
    XP.coord (itp X ε) k = interp (fun j => zetaL ^ (2 * j)) (List.range 972) (fun j => XP.coord (X j) k) ε := by
  rw [itp, coord_lsum _ _ hk, interp]
  exact lsum_congr fun j _ => XP.coord_smul _ _ _ (by rw [dimP]; exact hk)
theorem itp_split (b : Nat → FP) (Y Z : Nat → EP) (ε : FP) (e : ∀ j, j < 972 → Z j = XP.emb (b j) + Y j) :
    itp Z ε = XP.emb (interp (fun j => zetaL ^ (2 * j)) (List.range 972) b ε) + itp Y ε := by
  rw [interp, XP.hom.lsum, itp, itp, ← lsum_add]
  refine lsum_congr fun j hj => ?_
  rw [e j (List.mem_range.1 hj), XP.hom.mul]; grind
theorem lag_pts {F : Type} [Lean.Grind.Field F] {pt pt' : Nat → F} {n j : Nat} (e : ∀ k, k < n → pt k = pt' k) (hj : j < n) (x : F) :
    lag pt (List.range n) j x = lag pt' (List.range n) j x :=
  lprod_congr fun k hk => by rw [e k (List.mem_range.1 (List.mem_filter.1 hk).1), e j hj]
theorem f1_itp (m : Nat) (a : Nat → EP) (ε : FP) (e : Nat) : (trueFold m).f1 a (XP.emb ε) e = itp (fun j => a (m * j + e)) ε := by
  refine lsum_congr fun j hj => ?_
  have hj' : j < 972 := List.mem_range.1 hj
  show lag _ (List.range 972) j _ * _ = _
  rw [XP.hom.lag, lag_pts (pt' := fun k => XP.emb (zetaL ^ (2 * k))) (fun k hk => by simp only [trueFold, if_pos hk]) hj']
  rfl
theorem itp_node (X : Nat → EP) {j : Nat} (hj : j < 972) : itp X (zetaL ^ (2 * j)) = X j := by
  have D : Distinct (fun j => zetaL ^ (2 * j)) (List.range 972) := Distinct.of_inj List.nodup_range fun a ha b hb e => by
    have := zetaL_pow_inj _ _ (by have := List.mem_range.1 ha; omega) (by have := List.mem_range.1 hb; omega) e
    omega
  rw [itp, lsum_single List.nodup_range (List.mem_range.2 hj) fun k hk hne => by
    rw [show lag _ _ k (zetaL ^ (2 * j)) = 0 from lag_other (pt := fun j => zetaL ^ (2 * j)) (List.mem_range.2 hj) (Ne.symm hne), XP.hom.zero]; grind]
  rw [show lag _ _ j (zetaL ^ (2 * j)) = 1 from lag_self D (List.mem_range.2 hj), XP.hom.one]; grind
theorem RowsE.whole {a n f} (h : RowsE a n f) (hs : a.size = 8 * n) : IsEs a n f := ⟨hs, h.2⟩
/-- Rows after j_odd. -/
theorem odd_rows {s : Vec} {X : Nat → EP} (h : IsV s (8 * 972) fun z => interp (fun j => zetaL ^ (2 * j)) (List.range 972)
      (fun j => XP.coord (X ((8 * j + z % 8) / 8)) ((8 * j + z % 8) % 8)) (zetaL ^ (2 * (z / 8) + 1))) :
    RowsE s 972 fun j => itp X (zetaL ^ (2 * j + 1)) := by
  refine ⟨Nat.le_of_eq h.1.symm, fun z hz => ?_⟩
  rw [h.2 z hz, coord_itp _ _ (Nat.mod_lt _ (by decide))]
  refine congrArg _ (interp_congr (fun j _ => ?_) _)
  rw [show (8 * j + z % 8) / 8 = j by omega, show (8 * j + z % 8) % 8 = z % 8 by omega]

/-- Rows in words below 2^42 that are not reduced. -/
def RowsL (a : Vec) (n : Nat) (f : Nat → EP) : Prop := ∀ z, z < 8 * n → rd a z < 2 ^ 42 ∧ (nat (rd a z) : FP) = XP.coord (f (z / 8)) (z % 8)
theorem RowsE.lazy {a n f} (h : RowsE a n f) : RowsL a n f := fun z hz => ⟨Nat.lt_trans (rowsE_lt h hz) (by decide), by rw [h.2 z hz, nat_val]⟩
theorem odd_lazy {s : Vec} {X : Nat → EP} (h : IsL s (8 * 972) fun z => interp (fun j => zetaL ^ (2 * j)) (List.range 972)
      (fun j => XP.coord (X ((8 * j + z % 8) / 8)) ((8 * j + z % 8) % 8)) (zetaL ^ (2 * (z / 8) + 1))) :
    RowsL s 972 fun j => itp X (zetaL ^ (2 * j + 1)) := fun z hz => by
  rw [h.2.2 z hz, coord_itp _ _ (Nat.mod_lt _ (by decide))]
  refine ⟨h.2.1 z, interp_congr (fun j _ => ?_) _⟩
  rw [show (8 * j + z % 8) / 8 = j by omega, show (8 * j + z % 8) % 8 = z % 8 by omega]
variable (O : Oracle)
theorem acc_spec {h x y : Vec} {n c B : Nat} {f X : Nat → EP} {Y : Nat → FP} (hs : h.size = 8 * n) (hn : n ≤ 972) (hh : AccAt h 0 n B f)
    (sx : x.size = 7776) (sy : y.size = 7776) (hx : RowsL x n X) (hy : ∀ j, j < n → rd y (8 * j + c) = (Y j).val) (hc : c < 8) (hB : B < 2 ^ 60) :
    j_acc.Does O [c] [h, x, y] fun _ out => (out 0).size = 8 * n ∧ AccAt (out 0) 0 n (B + 16291530649) fun j => f j + X j * XP.emb (Y j) := by
  have key : ∀ z r, z < 8 * n → r < 16291530649 → (nat r : FP) * sc Fields.P = nat (rd x z) * nat (Y (z / 8)).val →
      rd h z + r ≤ B + 16291530649 ∧ (nat (rd h z + r) : FP) * sc Fields.P = XP.coord (f (z / 8) + X (z / 8) * XP.emb (Y (z / 8))) (z % 8) := by
    intro z r hz h1 h2
    have a := hh z hz
    rw [Nat.zero_add] at a
    have d : z % 8 < XP.dim := by rw [dimP]; omega
    refine ⟨by omega, ?_⟩
    rw [(hx z hz).2, nat_val] at h2
    rw [XP.coord_add _ _ _ d, show X (z / 8) * XP.emb (Y (z / 8)) = XP.emb (Y (z / 8)) * X (z / 8) by grind, XP.coord_smul _ _ _ d, nat_add, ← a.2]
    grind
  have bh : ∀ z, z < 8 * n → rd h z ≤ B := fun z hz => by have := (hh z hz).1; rwa [Nat.zero_add] at this
  generalize hF : (fun j => f j + X j * XP.emb (Y j)) = F
  have key' : ∀ z r, z < 8 * n → r < 16291530649 → (nat r : FP) * sc Fields.P = nat (rd x z) * nat (Y (z / 8)).val →
      rd h z + r ≤ B + 16291530649 ∧ (nat (rd h z + r) : FP) * sc Fields.P = XP.coord (F (z / 8)) (z % 8) := by subst hF; exact key
  clear key hF
  clear hh
  generalize h = h0 at bh key' hs
  vc_start
  vc_for ∀ z, (z < 8 * j → rd h z ≤ B + 16291530649 ∧ (nat (rd h z) : FP) * sc Fields.P = XP.coord (F (z / 8)) (z % 8)) ∧ (8 * j ≤ z → rd h z = rd h0 z)
  · exact fun z => ⟨fun _ => by omega, fun _ => rfl⟩
  · have jn : j < n := by omega
    have hb := hy j jn
    have hb' : rd y (8 * j + c) < 16291530649 := by rw [hb]; exact val_lt _
    vc_step 1
    vc_for ∀ z, (z < k → rd h z ≤ B + 16291530649 ∧ (nat (rd h z) : FP) * sc Fields.P = XP.coord (F (z / 8)) (z % 8)) ∧ (k ≤ z → rd h z = rd h0 z)
    · exact inv
    · have e1 := (inv k).2 (Nat.le_refl _)
      have b1 := bh k (by omega)
      have b2 := (hx k (by omega)).1
      have dj : k / 8 = j := by omega
      vc
      intro z
      rw [rd_wr]; split
      · next e =>
        obtain ⟨e, -⟩ := e
        subst e
        refine ⟨fun _ => ?_, fun _ => by omega⟩
        rw [e1]
        refine key' _ _ (by omega) h_j_montp.1 ?_
        rw [h_j_montp.2, dj, hb, hb_0]
      · exact ⟨fun _ => (inv z).1 (by omega), fun _ => (inv z).2 (by omega)⟩
    · vc
      intro z; exact ⟨fun _ => (inv z).1 (by omega), fun _ => (inv z).2 (by omega)⟩
  · vc
    refine ⟨by omega, fun z hz => ?_⟩
    rw [Nat.zero_add]; exact (inv z).1 (by omega)

theorem acce_spec {h x y : Vec} {n B : Nat} {f X Y : Nat → EP} (hs : h.size = 8 * n) (hn : n ≤ 972) (hh : AccAt h 0 n B f)
    (sx : x.size = 7776) (sy : y.size = 7776) (hx : RowsE x n X) (hy : RowsE y n Y) (hB : B < 2 ^ 60) :
    j_acce.Does O [] [h, x, y] fun _ out => (out 0).size = 8 * n ∧ AccAt (out 0) 0 n (B + 16291530649) fun j => f j + X j * Y j := by
  generalize hF : (fun j => f j + X j * Y j) = F
  have key : ∀ j k (e : Vec), j < n → k < 8 → IsE XP e (X j * (scE⁻¹ * Y j)) → rd e k < 16291530649 ∧
      rd h (8 * j + k) + rd e k ≤ B + 16291530649 ∧
      (nat (rd h (8 * j + k) + rd e k) : FP) * sc Fields.P = XP.coord (F ((8 * j + k) / 8)) ((8 * j + k) % 8) := by
    intro j k e hj hk he
    have a := hh (8 * j + k) (by omega)
    have d : k < XP.dim := by rw [dimP]; omega
    have r := he.2 k d
    have r' : rd e k < 16291530649 := by rw [r]; exact val_lt _
    rw [Nat.zero_add, show (8 * j + k) / 8 = j by omega, show (8 * j + k) % 8 = k by omega] at a
    refine ⟨r', by omega, ?_⟩
    subst hF
    rw [show (8 * j + k) / 8 = j by omega, show (8 * j + k) % 8 = k by omega, nat_add, r, nat_val]
    show _ = XP.coord (f j + X j * Y j) k
    have n0 := scE_ne
    rw [XP.coord_add _ _ _ d, ← a.2, show X j * Y j = scE * (X j * (scE⁻¹ * Y j)) by grind, scE, XP.coord_smul _ _ _ d]
    grind
  have bh : ∀ z, z < 8 * n → rd h z ≤ B := fun z hz => by have := (hh z hz).1; rwa [Nat.zero_add] at this
  clear hF
  clear hh
  generalize h = h0 at bh key hs
  vc_start
  vc_for ∀ z, (z < 8 * j → rd h z ≤ B + 16291530649 ∧ (nat (rd h z) : FP) * sc Fields.P = XP.coord (F (z / 8)) (z % 8)) ∧ (8 * j ≤ z → rd h z = rd h0 z)
  · exact fun z => ⟨fun _ => by omega, fun _ => rfl⟩
  · have jn : j < n := by omega
    have n0 := scE_ne
    have y1 : IsE XP (slice y (8 * j) 8) (scE * (scE⁻¹ * Y j)) := by rw [show scE * (scE⁻¹ * Y j) = Y j by grind]; exact hy.row jn
    have x1 := hx.row jn
    vc_call gmat_spec O (by assumption) y1
    vc_step 1
    vc_call gmul_spec O x1 h_j_gmat
    have ee := h_j_gmul
    vc_for ∀ z, (z < 8 * j + k → rd h z ≤ B + 16291530649 ∧ (nat (rd h z) : FP) * sc Fields.P = XP.coord (F (z / 8)) (z % 8)) ∧ (8 * j + k ≤ z → rd h z = rd h0 z)
    · exact inv
    · have e1 := (inv (8 * j + k)).2 (Nat.le_refl _)
      have b1 := bh (8 * j + k) (by omega)
      have k1 := key j k _ jn (by omega) ee
      have k2 := k1.1
      vc
      intro z
      rw [rd_wr]; split
      · next e =>
        obtain ⟨e, -⟩ := e
        subst e
        refine ⟨fun _ => ?_, fun _ => by omega⟩
        rw [e1]; exact k1.2
      · exact ⟨fun _ => (inv z).1 (by omega), fun _ => (inv z).2 (by omega)⟩
    · vc
      intro z; exact ⟨fun _ => (inv z).1 (by omega), fun _ => (inv z).2 (by omega)⟩
  · vc
    refine ⟨by omega, fun z hz => ?_⟩
    rw [Nat.zero_add]; exact (inv z).1 (by omega)
end Threshold.JPf
