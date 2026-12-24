import MoulinProg.CFacts
/-! Sums of multiples of public elements that are reduced late. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
open Lean.Grind Threshold.Num
attribute [local instance] Semiring.natCast
variable (O : Oracle)
theorem c_val_lt (v : FP) : v.val < 16291530649 := val_lt v
theorem limbs17 (x : Nat) : (nat x : FP) = nat (x % 2 ^ 17) + nat (x / 2 ^ 17) * nat (2 ^ 17) := by
  rw [← nat_mul, ← nat_add]; congr 1; omega
theorem up17 {r a : Nat} (h : (nat r : FP) * sc Fields.P = nat a * nat 7234573954) : (nat r : FP) = nat a * nat (2 ^ 17) := by
  have e : (nat 7234573954 : FP) = nat (2 ^ 17) * sc Fields.P := by rw [sc_P]; decide +kernel
  have n := sc_ne Md.P
  rw [e] at h; grind
/-- g holds b and 2^17 b; a holds e in words of at most B. -/
def IsTwo (g : Vec) (b : EP) : Prop := g.size = 24 ∧ Bnd g 16291530649 ∧ ∀ k, k < 12 →
  (nat (rd g (2 * k)) : FP) = XP.coord b k ∧ (nat (rd g (2 * k + 1)) : FP) = XP.coord b k * nat (2 ^ 17)
def Lazy (a : Vec) (B : Nat) (e : EP) : Prop := a.size = 12 ∧ ∀ k, k < 12 → rd a k ≤ B ∧ (nat (rd a k) : FP) = XP.coord e k
theorem Lazy.congr {a B B' e e'} (h : Lazy a B e) (hb : B ≤ B') (he : e = e') : Lazy a B' e' :=
  ⟨h.1, fun k hk => ⟨Nat.le_trans (h.2 k hk).1 hb, he ▸ (h.2 k hk).2⟩⟩
theorem Lazy.zero : Lazy (zeros 12) 0 0 := ⟨size_zeros, fun k hk => by rw [rd_zeros, XP.coord_zero k (by rw [dimP]; exact hk)]; exact ⟨Nat.le_refl _, rfl⟩⟩
theorem two_spec {g w : Vec} {y : EP} (hg : g.size = 24) (hw : IsE XP w y) : j_two.Does O [] [g, w] fun _ out => IsTwo (out 0) y := by
  obtain ⟨sw, hv⟩ := isE_iff.1 hw
  have bw : Bnd w 16291530649 := IsV.bnd hw
  vc_start
  vc_for ∀ u, u < k → rd g (2 * u) < 16291530649 ∧ rd g (2 * u + 1) < 16291530649 ∧
    (nat (rd g (2 * u)) : FP) = XP.coord y u ∧ (nat (rd g (2 * u + 1)) : FP) = XP.coord y u * nat (2 ^ 17)
  · intro u h; omega
  · have b0 := bw k
    vc_step 1
    vc_call j_montp.spec O (rd w k) 7234573954 (by omega) (by decide)
    have m := h_j_montp
    vc
    intro u hu
    by_cases e : u = k
    · subst e
      rw [rd_wr_ne (by omega), rd_wr_same (by omega), rd_wr_same (by rw [size_wr]; omega), up17 m.2, hv u hi_k, nat_val]
      exact ⟨c_val_lt _, m.1, rfl, rfl⟩
    · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega)]
      exact inv u (by omega)
  · vc
    refine ⟨by omega, Bnd.of_lt (by decide) fun z hz => ?_, fun u hu => (inv u hu).2.2⟩
    have := inv (z / 2) (by omega)
    by_cases c : z % 2 = 0
    · rw [show z = 2 * (z / 2) by omega]; exact this.1
    · rw [show z = 2 * (z / 2) + 1 by omega]; exact this.2.1
theorem grow_run (r g : Vec) (v : Nat) (sr : r.size = 12) (sg : g.size = 24) (br : ∀ k, k < 12 → rd r k ≤ 2 ^ 63 + 2 ^ 62) (bg : Bnd g 16291530649)
    (hv : v < 16291530649) : j_grow.Does O [v] [r, g] fun _ out => (out 0).size = 12 ∧
      ∀ k, k < 12 → rd (out 0) k = rd r k + v % 2 ^ 17 * rd g (2 * k) + v / 2 ^ 17 * rd g (2 * k + 1) := by
  have p : ∀ a k, a < 131072 → a * rd g k ≤ 131072 * 16291530649 := fun a k h => Nat.mul_le_mul (Nat.le_of_lt h) (Nat.le_of_lt (bg k))
  vc_start
  vc_step 2
  have a0 := p v0 0 (by omega); have b0 := p v1 1 (by omega); have d0 := br 0 (by decide)
  vc_step 1
  have a1 := p v0 2 (by omega); have b1 := p v1 3 (by omega); have d1 := br 1 (by decide)
  vc_step 1
  have a2 := p v0 4 (by omega); have b2 := p v1 5 (by omega); have d2 := br 2 (by decide)
  vc_step 1
  have a3 := p v0 6 (by omega); have b3 := p v1 7 (by omega); have d3 := br 3 (by decide)
  vc_step 1
  have a4 := p v0 8 (by omega); have b4 := p v1 9 (by omega); have d4 := br 4 (by decide)
  vc_step 1
  have a5 := p v0 10 (by omega); have b5 := p v1 11 (by omega); have d5 := br 5 (by decide)
  vc_step 1
  have a6 := p v0 12 (by omega); have b6 := p v1 13 (by omega); have d6 := br 6 (by decide)
  vc_step 1
  have a7 := p v0 14 (by omega); have b7 := p v1 15 (by omega); have d7 := br 7 (by decide)
  vc_step 1
  have a8 := p v0 16 (by omega); have b8 := p v1 17 (by omega); have d8 := br 8 (by decide)
  vc_step 1
  have a9 := p v0 18 (by omega); have b9 := p v1 19 (by omega); have d9 := br 9 (by decide)
  vc_step 1
  have a10 := p v0 20 (by omega); have b10 := p v1 21 (by omega); have d10 := br 10 (by decide)
  vc_step 1
  have a11 := p v0 22 (by omega); have b11 := p v1 23 (by omega); have d11 := br 11 (by decide)
  vc_step 1
  vc
  refine ⟨by simp only [size_wr]; exact sr, fun k hk => ?_⟩
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
  rw [← hv0, ← hv1]
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [rd_wr, size_wr, sr, Nat.reduceEqDiff, Nat.reduceLT, true_and, false_and, and_self, if_true, if_false, Nat.reduceMul, Nat.reduceAdd]
theorem grow_spec {r g : Vec} {e y : EP} {v B : Nat} (hr : Lazy r B e) (hB : B ≤ 2 ^ 63 + 2 ^ 62) (hv : v < 16291530649) (hg : IsTwo g y) :
    j_grow.Does O [v] [r, g] fun _ out => Lazy (out 0) (B + 2 ^ 52) (e + XP.emb (nat v) * y) :=
  (grow_run O r g v hr.1 hg.1 (fun k hk => Nat.le_trans (hr.2 k hk).1 hB) hg.2.1 hv).mono fun _ out h => ⟨h.1, fun k hk => by
    have p : ∀ a k, a < 131072 → a * rd g k ≤ 131072 * 16291530649 := fun a k h => Nat.mul_le_mul (Nat.le_of_lt h) (Nat.le_of_lt (hg.2.1 k))
    have a := p (v % 2 ^ 17) (2 * k) (by omega)
    have b := p (v / 2 ^ 17) (2 * k + 1) (by omega)
    have c := hr.2 k hk
    have d : k < XP.dim := by rw [dimP]; exact hk
    rw [h.2 k hk]
    refine ⟨by omega, ?_⟩
    rw [nat_add, nat_add, nat_mul, nat_mul, c.2, (hg.2.2 k hk).1, (hg.2.2 k hk).2, XP.coord_add _ _ _ d, XP.coord_smul _ _ _ d, limbs17 v]
    grind⟩
theorem _root_.Threshold.JCode.j_down.spec (t : Nat) (h : t < 2 ^ 64) :
    j_down.Does O [t] [] fun r _ => r < 16291530649 ∧ (nat r : FP) * sc Fields.P = nat t := by
  vc_start
  vc_call j_redc.spec O (t % 2 ^ 22) (t / 2 ^ 22) 0 (by omega) (by omega) (by decide)
  vc
  exact ⟨h_j_redc.1, h_j_redc.2.trans (congrArg _ (by omega))⟩
theorem row8_spec {r x y g : Vec} {e : EP} {B : Nat} {X Y : Nat → FP} {W : Nat → EP} (hr : Lazy r B e) (hB : B ≤ 2 ^ 63 + 2 ^ 61) (sx : x.size = 8)
    (sy : y.size = 8) (sg : g.size = 192) (h : ∀ c, c < 8 → rd x c < 2 ^ 42 ∧ (nat (rd x c) : FP) = X c ∧ rd y c = (Y c).val)
    (hg : ∀ c, c < 8 → IsTwo (slice g (24 * c) 24) (scE * W c)) :
    j_row8.Does O [] [r, x, y, g] fun _ out => Lazy (out 0) (B + 2 ^ 55) (e + lsum (List.range 8) fun c => W c * XP.emb (X c * Y c)) := by
  have sr := hr.1
  vc_start
  vc_for Lazy r (B + c * 2 ^ 52) (e + lsum (List.range c) fun c => W c * XP.emb (X c * Y c))
  · exact hr.congr (by omega) (by rw [List.range_zero, lsum_nil]; grind)
  · obtain ⟨h1, h2, h3⟩ := h c hi_c
    vc_call j_montp.spec O _ _ h1 (by rw [h3]; exact c_val_lt _)
    have m := congrArg XP.emb h_j_montp.2
    rw [h2, h3, nat_val, XP.hom.mul] at m
    vc_call grow_spec O inv (by omega) h_j_montp.1 (hg c hi_c)
    vc
    exact h_j_grow.congr (by omega) (by rw [lsum_range_succ, ← m, scE]; grind)
  · vc
    exact inv.congr (by omega) rfl
end Threshold.JPf
