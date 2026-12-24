import MoulinProg.CRow
/-! Points and weights at a coin; sums that are reduced late. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
theorem dim8 : XP.dim = 8 := rfl
theorem IsE.get8 {a : Vec} {e : EP} (h : IsE XP a e) {k : Nat} (hk : k < 8) : rd a k = (XP.coord e k).val := h.2 k hk
theorem IsE.size8 {a : Vec} {e : EP} (h : IsE XP a e) : a.size = 8 := h.1
theorem emont8 {r a b : Vec} {x y : EP} (hr : r.size = 8) (ha : IsE XP a x) (hb : IsE XP b (scE * y)) :
    j_emont.Does O [Fields.P] [r, a, b] fun _ out => IsE XP (out 0) (x * y) := emont_spec O Md.P extOk_P hr ha hb
theorem ring1 {E : Type} [Lean.Grind.CommRing E] (s g l : E) {w i n : Nat} (h : i ≤ n) : s * (g ^ (w + n) * l) = s * g ^ (w + i) * l * g ^ (n - i) := by
  rw [show w + n = w + i + (n - i) by omega, Lean.Grind.Semiring.pow_add]; grind
theorem ring2 {E : Type} [Lean.Grind.CommRing E] (a l x : E) : a * l * x = l * (a * x) := by grind
theorem eqv {r : Nat} {v : FP} (h : r < 16291530649) (e : (nat r : FP) = v) : r = v.val := by rw [← e]; exact (val_nat (p := Fields.P) h).symm
theorem unsc {r x : FP} (h : r * sc Fields.P = sc Fields.P * x) : r = x := by have := sc_ne Md.P; grind
theorem zeroE : IsE XP (zeros 8) 0 := IsV.zeros.congr fun k hk => (XP.coord_zero k hk).symm
theorem pts_spec {x : Vec} (hx : x.size = 5120) : j_pts.Does O [] [x] fun _ out =>
    (out 0).size = 5120 ∧ ∀ j, j < 1944 → rd (out 0) j = (ptF j).val := by
  have e1 : (nat 6212270541 : FP) = sc Fields.P * zetaL := by rw [sc_P]; decide +kernel
  have e2 : (nat 12876713396 : FP) = sc Fields.P * (zetaL * zetaL) := by rw [sc_P]; decide +kernel
  have pa : ∀ j, j < 972 → ptF j = zetaL ^ (2 * j) := fun j h => by rw [ptF, if_pos h]
  have pb : ∀ j, ptF (972 + j) = zetaL ^ (2 * j) * zetaL := fun j => by
    rw [ptF, if_neg (by omega), Nat.add_sub_cancel_left, Lean.Grind.Semiring.pow_succ]
  generalize zetaL = ζ at *
  vc_start
  vc_step 1
  vc_for r = (ζ ^ (2 * j)).val ∧ ∀ k, k < j → rd x k = (ptF k).val ∧ rd x (972 + k) = (ptF (972 + k)).val
  · exact ⟨by rw [Nat.mul_zero, Lean.Grind.Semiring.pow_zero, Zp.val_one], fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  · have br : r < 16291530649 := by rw [inv.1]; exact val_lt _
    have er : (nat r : FP) = ζ ^ (2 * j) := by rw [inv.1, nat_val]
    vc_step 1
    vc_call j_montp.spec O r 6212270541 (by omega) (by decide)
    have m1 := h_j_montp
    vc_step 1
    vc_call j_montp.spec O r 12876713396 (by omega) (by decide)
    have m2 := h_j_montp
    vc
    refine ⟨eqv m2.1 (unsc (m2.2.trans ?_)), fun k hk => ?_⟩
    · rw [er, e2, show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ]; grind
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega)]; exact inv.2 k h
      · rw [rd_wr_ne (by omega), rd_wr_same (by omega), rd_wr_same (by rw [size_wr]; omega)]
        refine ⟨by rw [pa _ hi_j]; exact inv.1, eqv m1.1 (unsc (m1.2.trans ?_))⟩
        rw [er, e1, pb]; grind
  · vc
    refine ⟨sz_x, fun j hj => ?_⟩
    by_cases h : j < 972
    · exact (inv.2 j h).1
    · have := (inv.2 (j - 972) (by omega)).2
      rwa [show 972 + (j - 972) = j by omega] at this
theorem edot_spec {r sx l : Vec} {n o : Nat} {ℓ f : Nat → EP} (hr : r.size = 8) (hl : IsEs l n fun j => scE * ℓ j) (hf : WE sx o n f)
    (bs : Bnd sx 256) (hs : sx.size < 2 ^ 40) :
    j_edot.Does O [o] [r, sx, l] fun _ out => IsE XP (out 0) (lsum (List.range n) fun j => ℓ j * f j) := by
  have sl : l.size = 8 * n := hl.1
  have so : o + 8 * (8 * n) ≤ sx.size := hf.1
  vc_start
  vc
  vc_for e.size = 8 ∧ IsE XP r (lsum (List.range j) fun j => ℓ j * f j)
  · exact ⟨size_zeros, by rw [hr]; exact zeroE⟩
  · vc_call ld_spec O Md.P (n := 8) (f := XP.coord (f j)) inv.1 (hf.row (by omega)) bs.slice (by decide)
    vc_call eby_spec O Md.P extOk_P (x := f j) (y := ℓ j) h_j_ld (hl.row (by omega))
    vc_call vadd_spec O Md.P inv.2 h_j_eby
    vc
    refine ⟨sz_e, ?_⟩
    rw [lsum_range_succ, Lean.Grind.CommSemiring.mul_comm (ℓ j)]
    exact IsE.add Md.P extOk_P h_j_vadd
  · vc
    have := inv.2
    rwa [show 8 * n / 2 ^ 3 = n by omega] at this

/-- The words of a below place c have taken the terms G; F is the sum before, and B its bound. -/
def AccC (a : Vec) (B : Nat) (F G : Nat → EP) (m c : Nat) : Prop := a.size = 20480 ∧ ∀ z, rd a z ≤ (if z < c then B + 32583061298 else B) ∧
  (z < 8 * m → (nat (rd a z) : FP) = XP.coord (if z < c then F (z / 8) + G (z / 8) else F (z / 8)) (z % 8))
theorem AccC.le {a B F G m c} (h : AccC a B F G m c) : rd a c ≤ B := by have := (h.2 c).1; rwa [if_neg (Nat.lt_irrefl _)] at this
theorem AccC.step {a B F G m p k v} (h : AccC a B F G m (8 * p + k)) (hp : p < m) (hm : m ≤ 2560) (hk : k < 8) (hv : v ≤ 32583061298)
    (e : (nat v : FP) = XP.coord (G p) k) : AccC (wr a (8 * p + k) (rd a (8 * p + k) + v)) B F G m (8 * p + (k + 1)) := by
  have sa := h.1
  refine ⟨by rw [size_wr]; exact sa, fun z => ?_⟩
  have := h.2 z
  by_cases c : z = 8 * p + k
  · subst c
    rw [if_neg (Nat.lt_irrefl _), if_neg (Nat.lt_irrefl _)] at this
    rw [rd_wr_same (by omega), if_pos (by omega), if_pos (by omega)]
    refine ⟨by omega, fun hz => ?_⟩
    rw [nat_add, this.2 hz, e, show (8 * p + k) / 8 = p by omega, show (8 * p + k) % 8 = k by omega, XP.coord_add _ _ _ hk]
  · rw [rd_wr_ne c]
    by_cases d : z < 8 * p + k
    · rw [if_pos d, if_pos d] at this; rw [if_pos (by omega), if_pos (by omega)]; exact this
    · rw [if_neg d, if_neg d] at this; rw [if_neg (by omega), if_neg (by omega)]; exact this
theorem AccC.skip {a B F G m p} (h : AccC a B F G m (8 * p)) (e : G p = 0) : AccC a B F G m (8 * (p + 1)) := by
  refine ⟨h.1, fun z => ?_⟩
  have := h.2 z
  by_cases d : z < 8 * p
  · rw [if_pos d, if_pos d] at this; rw [if_pos (by omega), if_pos (by omega)]; exact this
  · rw [if_neg d, if_neg d] at this
    by_cases c : z < 8 * (p + 1)
    · rw [if_pos c, if_pos c, show z / 8 = p by omega, e, Lean.Grind.Semiring.add_zero]
      rw [show z / 8 = p by omega] at this
      exact ⟨by omega, this.2⟩
    · rw [if_neg c, if_neg c]; exact this
theorem AccC.next {a B F G m} (h : AccC a B F G m (8 * m)) (G' : Nat → EP) : AccC a (B + 32583061298) (fun p => F p + G p) G' m 0 := by
  refine ⟨h.1, fun z => ?_⟩
  have := h.2 z
  rw [if_neg (Nat.not_lt_zero _), if_neg (Nat.not_lt_zero _)]
  refine ⟨by split at this <;> omega, fun hz => ?_⟩
  rw [this.2 hz, if_pos hz]
theorem AccC.row {a s B F G m p} (h : AccC a B F G m (8 * p)) (hp : p < m) (hm : m ≤ 2560) (hs : s.size = 8)
    (e : ∀ k, k < 8 → rd s k ≤ rd (slice a (8 * p) 8) k + 32583061298 ∧ (nat (rd s k) : FP) = nat (rd (slice a (8 * p) 8) k) + XP.coord (G p) k) :
    AccC (splice a (8 * p) s) B F G m (8 * (p + 1)) := by
  have sa := h.1
  refine ⟨by rw [size_splice]; exact sa, fun z => ?_⟩
  have := h.2 z
  by_cases c : 8 * p ≤ z ∧ z < 8 * p + 8
  · obtain ⟨k, rfl⟩ : ∃ k, z = 8 * p + k := ⟨z - 8 * p, by omega⟩
    have a1 := e k (by omega)
    rw [rd_slice_lt (by omega)] at a1
    rw [if_neg (by omega), if_neg (by omega)] at this
    rw [rd_splice_add (by omega) (by omega), if_pos (by omega), if_pos (by omega)]
    refine ⟨by omega, fun hz => ?_⟩
    rw [a1.2, this.2 hz, show (8 * p + k) / 8 = p by omega, show (8 * p + k) % 8 = k by omega, XP.coord_add _ _ _ (show k < 8 by omega)]
  · rw [rd_splice_out (by omega)]
    by_cases d : z < 8 * p
    · rw [if_pos d, if_pos d] at this; rw [if_pos (by omega), if_pos (by omega)]; exact this
    · rw [if_neg d, if_neg d] at this; rw [if_neg (by omega), if_neg (by omega)]; exact this
theorem AccC.idle {a B F G m} (h : AccC a B F G m 0) (G' : Nat → EP) : AccC a (B + 32583061298) F G' m 0 := ⟨h.1, fun z => by
  have := h.2 z
  rw [if_neg (Nat.not_lt_zero _), if_neg (Nat.not_lt_zero _)] at *
  exact ⟨by omega, this.2⟩⟩
/-- g holds the words for the product with b. -/
def Is3 (g : Vec) (b : EP) : Prop := g.size = 16 ∧ Bnd g 16291530649 ∧ ∀ k i, k < 8 → i < 2 →
  (nat (rd g (2 * k + i)) : FP) = XP.coord b k * nat (2 ^ 22) * nat (2 ^ (17 * i))
theorem tab3_spec {g b : Vec} {y : EP} (hg : g.size = 16) (hb : IsE XP b (scE * y)) : j_tab3.Does O [] [g, b] fun _ out => Is3 (out 0) y := by
  have sb := hb.size8
  have bb := hb.bnd
  have key : ∀ k r c i, k < 8 → (nat r : FP) * sc Fields.P = nat (rd b k) * nat c → (nat c : FP) = nat (2 ^ 22) * nat (2 ^ (17 * i)) →
      (nat r : FP) = XP.coord y k * nat (2 ^ 22) * nat (2 ^ (17 * i)) := fun k r c i hk e ec => by
    rw [hb.get8 hk, nat_val, scE, XP.coord_smul _ _ _ hk, ec] at e
    exact unsc (e.trans (by grind))
  have n1 : (nat 4194304 : FP) = nat (2 ^ 22) * nat (2 ^ (17 * 0)) := by rw [← nat_mul]
  have n2 : (nat 12135302471 : FP) = nat (2 ^ 22) * nat (2 ^ (17 * 1)) := by rw [← nat_mul]; exact nat_mod (by decide +kernel)
  vc_start
  vc_for ∀ u i, u < k → i < 2 → rd g (2 * u + i) < 16291530649 ∧ (nat (rd g (2 * u + i)) : FP) = XP.coord y u * nat (2 ^ 22) * nat (2 ^ (17 * i))
  · intro u i h; omega
  · have b1 : rd b k < 2 ^ 42 := Nat.lt_trans (bb k) (by decide)
    vc_call j_montp.spec O _ 4194304 b1 (by decide)
    have m1 := h_j_montp
    vc_step 1
    vc_call j_montp.spec O _ 12135302471 b1 (by decide)
    have m2 := h_j_montp
    vc
    intro u i hu hi
    by_cases e : u = k
    · subst e
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · rw [rd_wr_ne (by omega), Nat.add_zero, rd_wr_same (by omega)]; exact ⟨m1.1, key _ _ _ 0 hi_k m1.2 n1⟩
      · rw [rd_wr_same (by rw [size_wr]; omega)]; exact ⟨m2.1, key _ _ _ 1 hi_k m2.2 n2⟩
    · rw [rd_wr_ne (by omega), rd_wr_ne (by omega)]
      exact inv u i (by omega) hi
  · vc
    refine ⟨by omega, Bnd.of_lt (by decide) fun z hz => ?_, fun u i hu hi => (inv u i hu hi).2⟩
    rw [show z = 2 * (z / 2) + z % 2 by omega]; exact (inv _ _ (by omega) (by omega)).1
theorem add3_one {g : Vec} {y : EP} {v k r m : Nat} (hg : Is3 g y) (hk : k < 8)
    (e : r * 2 ^ 22 = v % 2 ^ 17 * rd g (2 * k) + v / 2 ^ 17 * rd g (2 * k + 1) + m * 16291530649) :
    (nat r : FP) = XP.coord (y * XP.emb (nat v)) k := by
  have g0 := hg.2.2 k 0 hk (by decide)
  have g1 := hg.2.2 k 1 hk (by decide)
  have s : (nat v : FP) = nat (v % 2 ^ 17) + nat (v / 2 ^ 17) * nat (2 ^ (17 * 1)) := by
    rw [← nat_mul, ← nat_add]; congr 1; omega
  have n : (nat (2 ^ 22) : FP) ≠ 0 := nat_ne_zero (by decide) (by decide)
  have z : (nat 16291530649 : FP) = 0 := nat_self
  have e' := congrArg (nat : Nat → FP) e
  rw [Nat.add_zero, show (nat (2 ^ (17 * 0)) : FP) = 1 from nat_one] at g0
  simp only [nat_add, nat_mul, z, g0, g1] at e'
  rw [Lean.Grind.CommSemiring.mul_comm y, XP.coord_smul _ _ _ hk, s]
  generalize (nat (2 ^ 22) : FP) = T at *
  generalize (nat (2 ^ (17 * 1)) : FP) = A at *
  grind
theorem add3_spec {x g : Vec} {y : EP} {v : Nat} (sx : x.size = 8) (bx : Bnd x (2 ^ 61)) (hv : v < 16291530649) (hg : Is3 g y) :
    j_add3.Does O [v] [x, g] fun _ out => (out 0).size = 8 ∧ ∀ k, k < 8 → rd (out 0) k ≤ rd x k + 32583061298 ∧
      (nat (rd (out 0) k) : FP) = nat (rd x k) + XP.coord (y * XP.emb (nat v)) k := by
  have sg := hg.1
  have bg := hg.2.1
  have p : ∀ a k, a < 131072 → a * rd g k ≤ 131072 * 16291530649 := fun a k h => Nat.mul_le_mul (Nat.le_of_lt h) (Nat.le_of_lt (bg k))
  generalize x = x0 at *
  vc_start
  vc_step 2
  have p0 := fun k => p v0 k (by omega)
  have p1 := fun k => p v1 k (by omega)
  have a0 := p0 0; have b0 := p1 1; have d0 := bx 0
  vc_call j_step.spec O _ (by omega)
  obtain ⟨u0, m0, w0⟩ := h_j_step
  rw [hv0, hv1] at w0
  have e0 := add3_one (k := 0) hg (by decide) w0
  vc_step 1
  have a1 := p0 2; have b1 := p1 3; have d1 := bx 1
  vc_call j_step.spec O _ (by omega)
  obtain ⟨u1, m1, w1⟩ := h_j_step
  rw [hv0, hv1] at w1
  have e1 := add3_one (k := 1) hg (by decide) w1
  vc_step 1
  have a2 := p0 4; have b2 := p1 5; have d2 := bx 2
  vc_call j_step.spec O _ (by omega)
  obtain ⟨u2, m2, w2⟩ := h_j_step
  rw [hv0, hv1] at w2
  have e2 := add3_one (k := 2) hg (by decide) w2
  vc_step 1
  have a3 := p0 6; have b3 := p1 7; have d3 := bx 3
  vc_call j_step.spec O _ (by omega)
  obtain ⟨u3, m3, w3⟩ := h_j_step
  rw [hv0, hv1] at w3
  have e3 := add3_one (k := 3) hg (by decide) w3
  vc_step 1
  have a4 := p0 8; have b4 := p1 9; have d4 := bx 4
  vc_call j_step.spec O _ (by omega)
  obtain ⟨u4, m4, w4⟩ := h_j_step
  rw [hv0, hv1] at w4
  have e4 := add3_one (k := 4) hg (by decide) w4
  vc_step 1
  have a5 := p0 10; have b5 := p1 11; have d5 := bx 5
  vc_call j_step.spec O _ (by omega)
  obtain ⟨u5, m5, w5⟩ := h_j_step
  rw [hv0, hv1] at w5
  have e5 := add3_one (k := 5) hg (by decide) w5
  vc_step 1
  have a6 := p0 12; have b6 := p1 13; have d6 := bx 6
  vc_call j_step.spec O _ (by omega)
  obtain ⟨u6, m6, w6⟩ := h_j_step
  rw [hv0, hv1] at w6
  have e6 := add3_one (k := 6) hg (by decide) w6
  vc_step 1
  have a7 := p0 14; have b7 := p1 15; have d7 := bx 7
  vc_call j_step.spec O _ (by omega)
  obtain ⟨u7, m7, w7⟩ := h_j_step
  rw [hv0, hv1] at w7
  have e7 := add3_one (k := 7) hg (by decide) w7
  vc_step 1
  vc
  refine ⟨by simp only [size_wr]; exact sx, fun k hk => ?_⟩
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [rd_wr, size_wr, sx, Nat.reduceEqDiff, Nat.reduceLT, true_and, false_and, and_self, if_true, if_false, nat_add, e0, e1, e2, e3, e4, e5, e6, e7] <;>
    exact ⟨by omega, trivial⟩
theorem mont_coord {r a b k : Nat} {x : FP} {W : EP} (h : (nat r : FP) * sc Fields.P = nat a * nat b) (ha : a = x.val)
    (hb : b = (XP.coord (scE * W) k).val) (hk : k < 8) : (nat r : FP) = XP.coord (W * XP.emb x) k := by
  rw [ha, hb, nat_val, nat_val, scE, XP.coord_smul _ _ _ hk] at h
  rw [Lean.Grind.CommSemiring.mul_comm W, XP.coord_smul _ _ _ hk]
  exact unsc (h.trans (by grind))
end Threshold.JPf
