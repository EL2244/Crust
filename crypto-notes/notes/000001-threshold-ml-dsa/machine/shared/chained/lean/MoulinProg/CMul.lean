import MoulinProg.CFacts
/-! The product with a fixed element by its matrix. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
open Lean.Grind Threshold.Num
attribute [local instance] Semiring.natCast
variable (O : Oracle)
theorem ring8 {E : Type} [Lean.Grind.CommRing E] (x y : Nat → E) (z : E) :
    lsum (List.range 8) (fun k => x k * z ^ k) * lsum (List.range 8) (fun k => y k * z ^ k) =
      lsum (List.range 8) fun c => lsum (List.range 8) (fun a => x a * (y ((8 + c - a) % 8) * if c < a then z ^ 8 else 1)) * z ^ c := by
  simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, lsum_cons, lsum_nil, Nat.reduceLT, Nat.lt_irrefl, ↓reduceIte, Nat.reduceAdd,
    Nat.reduceSub, Nat.reduceMod]
  grind
theorem coord_mul8 (e f : EP) {c : Nat} (hc : c < 8) : XP.coord (e * f) c =
    lsum (List.range 8) fun a => XP.coord e a * (XP.coord f ((8 + c - a) % 8) * nat (if c < a then 17 else 1)) := by
  have hz : XP.Z ^ 8 = XP.emb (nat 17) := spec_fields.1.2.1.trans (congrArg XP.emb (val_inj (by decide +kernel)))
  have h1 : XP.emb (nat 1) = 1 := by rw [nat_cast, Semiring.natCast_one, XP.hom.one]
  have k := ring8 (fun a => XP.emb (XP.coord e a)) (fun a => XP.emb (XP.coord f a)) XP.Z
  have s1 := XP.span e; have s2 := XP.span f
  rw [dimP] at s1 s2
  rw [s1, s2] at k
  have g : e * f = XP.ofCoords fun c => lsum (List.range 8) fun a => XP.coord e a * (XP.coord f ((8 + c - a) % 8) * nat (if c < a then 17 else 1)) := by
    rw [k, Ext.ofCoords, dimP]
    refine lsum_congr fun c _ => ?_
    rw [XP.hom.lsum]
    refine congrArg (fun z => z * XP.Z ^ c) (lsum_congr fun a _ => ?_)
    rw [XP.hom.mul, XP.hom.mul]
    by_cases d : c < a
    · rw [if_pos d, if_pos d, hz]
    · rw [if_neg d, if_neg d, h1]
  rw [g, XP.coord_ofCoords _ c (by rw [dimP]; exact hc)]
theorem c_nat_sumN (n : Nat) (f : Nat → Nat) : (nat (sumN n f) : FP) = lsum (List.range n) fun i => nat (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN_succ, nat_add, ih, lsum_range_succ]
theorem c_val_lt (v : FP) : v.val < 16291530649 := val_lt v

theorem gmat_spec {g b : Vec} {y : EP} (hg : g.size = 128) (hb : IsE XP b y) : j_gmat.Does O [] [g, b] fun _ out => IsG (out 0) y := by
  obtain ⟨sb, hv⟩ := isE_iff.1 hb
  have bb : Bnd b 16291530649 := Bnd.of_lt (by decide) fun k hk => by rw [hv k (by omega)]; exact c_val_lt _
  vc_start
  vc_for ∀ u w, u < a → w < 8 → rd g (8 * u + w) = rd b ((8 + w - u) % 8) % 2 ^ 22 * (if w < u then 17 else 1) ∧
    rd g (64 + 8 * u + w) = rd b ((8 + w - u) % 8) / 2 ^ 22 * (if w < u then 17 else 1)
  · intro u w h; omega
  · vc_for ∀ u w, u < a ∨ u = a ∧ w < c → w < 8 → rd g (8 * u + w) = rd b ((8 + w - u) % 8) % 2 ^ 22 * (if w < u then 17 else 1) ∧
      rd g (64 + 8 * u + w) = rd b ((8 + w - u) % 8) / 2 ^ 22 * (if w < u then 17 else 1)
    · intro u w h hw; exact inv u w (by omega) hw
    · have b1 := bb ((8 + c - a) % 8)
      vc!
      · intro u w h hw
        by_cases e : u = a ∧ w = c
        · obtain ⟨rfl, rfl⟩ := e
          rw [rd_wr_ne (by omega), rd_wr_same (by omega), rd_wr_same (by rw [size_wr]; omega)]
          exact ⟨rfl, rfl⟩
        · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega)]
          exact inv u w (by omega) hw
      all_goals (split <;> omega)
    · vc
      intro u w h hw; exact inv u w (by omega) hw
  · vc
    refine ⟨by omega, fun u w hu hw => ?_⟩
    rw [← hv _ (Nat.mod_lt _ (by omega))]; exact inv u w hu hw

/-- Column c of the three sums after k rows. -/
def Acc (t0 t1 t2 : Vec) (f : Nat → Nat → Nat) (k c : Nat) : Prop := rd t0 c ≤ k * 2 ^ 49 ∧ rd t1 c ≤ k * 2 ^ 40 ∧ rd t2 c ≤ k * (3 * 10 ^ 8) ∧
  rd t0 c + rd t1 c * 2 ^ 22 + rd t2 c * 2 ^ 44 = sumN k fun a => f a c
theorem limbs7 (x w z : Nat) : x % 2 ^ 22 * (w % 2 ^ 22 * z) + (x % 2 ^ 22 * (w / 2 ^ 22 * z) + x / 2 ^ 22 * (w % 2 ^ 22 * z)) * 2 ^ 22 +
    x / 2 ^ 22 * (w / 2 ^ 22 * z) * 2 ^ 44 = x * (w * z) := by
  have a := Nat.div_add_mod x (2 ^ 22); have b := Nat.div_add_mod w (2 ^ 22)
  generalize x % 2 ^ 22 = x0 at *; generalize x / 2 ^ 22 = x1 at *; generalize w % 2 ^ 22 = w0 at *; generalize w / 2 ^ 22 = w1 at *
  subst a b; grind
theorem gmul_run (x g : Vec) (V Z : Nat → Nat → Nat) (sx : x.size = 8) (bx : Bnd x 16291530649) (sg : g.size = 128)
    (hV : ∀ a c, V a c < 16291530649) (hZ : ∀ a c, Z a c ≤ 17)
    (hg : ∀ a c, a < 8 → c < 8 → rd g (8 * a + c) = V a c % 2 ^ 22 * Z a c ∧ rd g (64 + 8 * a + c) = V a c / 2 ^ 22 * Z a c) :
    j_gmul.Does O [] [x, g] fun _ out => (out 0).size = 8 ∧ ∀ c, c < 8 → rd (out 0) c < 16291530649 ∧
      (nat (rd (out 0) c) : FP) * sc Fields.P = nat (sumN 8 fun a => rd x a * (V a c * Z a c)) := by
  vc_start
  vc_for ∀ w, w < 8 → Acc t0 t1 t2 (fun a c => rd x a * (V a c * Z a c)) a w
  · intro w _; simp [Acc, sumN]
  · have b1 := bx a
    vc_step 2
    vc_for ∀ w, w < 8 → Acc t0 t1 t2 (fun a c => rd x a * (V a c * Z a c)) (if w < c then a + 1 else a) w
    · intro w hw; rw [if_neg (by omega)]; exact inv w hw
    · have i := inv c hi_c
      rw [if_neg (by omega)] at i
      obtain ⟨i0, i1, i2, i3⟩ := i
      obtain ⟨g0, g1⟩ := hg a c hi_a hi_c
      have v := hV a c; have z := hZ a c
      have l := limbs7 (rd x a) (V a c) (Z a c)
      have u0 : rd g (8 * a + c) ≤ 2 ^ 22 * 17 := by rw [g0]; exact Nat.mul_le_mul (by omega) z
      have u1 : rd g (64 + 8 * a + c) ≤ 3884 * 17 := by rw [g1]; exact Nat.mul_le_mul (by omega) z
      have p0 : x0 * rd g (8 * a + c) ≤ 2 ^ 22 * (2 ^ 22 * 17) := Nat.mul_le_mul (by omega) u0
      have p1 : x0 * rd g (64 + 8 * a + c) ≤ 2 ^ 22 * (3884 * 17) := Nat.mul_le_mul (by omega) u1
      have p2 : x1 * rd g (8 * a + c) ≤ 3884 * (2 ^ 22 * 17) := Nat.mul_le_mul (by omega) u0
      have p3 : x1 * rd g (64 + 8 * a + c) ≤ 3884 * (3884 * 17) := Nat.mul_le_mul (by omega) u1
      rw [← g0, ← g1, ← hx0, ← hx1] at l
      vc
      · intro w hw
        by_cases e : w = c
        · subst e
          rw [if_pos (by omega), Acc, rd_wr_same (by omega), rd_wr_same (by omega), rd_wr_same (by omega), sumN_succ, ← i3, ← l]
          exact ⟨by omega, by omega, by omega, by omega⟩
        · have k := inv w hw
          rw [Acc, rd_wr_ne e, rd_wr_ne e, rd_wr_ne e]
          by_cases d : w < c
          · rw [if_pos d] at k; rw [if_pos (by omega)]; exact k
          · rw [if_neg d] at k; rw [if_neg (by omega)]; exact k
      all_goals omega
    · vc
      intro w hw; have k := inv w hw; rwa [if_pos hw] at k
  · vc_for ∀ w, w < c → rd x w < 16291530649 ∧ (nat (rd x w) : FP) * sc Fields.P = nat (sumN 8 fun a => rd x₀ a * (V a w * Z a w))
    · intro w h; omega
    · obtain ⟨i0, i1, i2, i3⟩ := inv_0 c hi_c
      vc
      · intro w hw
        by_cases e : w = c
        · subst e; rw [rd_wr_same (by omega), ← i3]; exact h_j_redc
        · rw [rd_wr_ne e]; exact inv w (by omega)
      all_goals omega
    · vc
      exact ⟨by omega, inv⟩
theorem gmul_spec {x g : Vec} {a y : EP} (hx : IsE XP x a) (hg : IsG g (scE * y)) : j_gmul.Does O [] [x, g] fun _ out => IsE XP (out 0) (a * y) := by
  obtain ⟨sx, hv⟩ := isE_iff.1 hx
  refine (gmul_run O x g (fun u c => (XP.coord (scE * y) ((8 + c - u) % 8)).val) (fun u c => if c < u then 17 else 1) sx
    (Bnd.of_lt (by decide) fun k hk => by rw [hv k (by omega)]; exact c_val_lt _) hg.1 (fun _ _ => c_val_lt _)
    (fun u c => by split <;> omega) hg.2).mono fun _ out h => isE_iff.2 ⟨h.1, fun c hc => ?_⟩
  obtain ⟨b, e⟩ := h.2 c hc
  rw [c_nat_sumN, lsum_congr (g := fun u => XP.coord a u * (XP.coord (scE * y) ((8 + c - u) % 8) * nat (if c < u then 17 else 1))) fun u hu => by
    rw [nat_mul, nat_mul, hv u (List.mem_range.1 hu), nat_val, nat_val], ← coord_mul8 _ _ hc,
    show a * (scE * y) = XP.emb (sc Fields.P) * (a * y) by unfold scE; grind, XP.coord_smul _ _ _ (by rw [dimP]; exact hc)] at e
  have n := sc_ne Md.P
  rw [← val_nat (p := Fields.P) b, show (nat (rd (out 0) c) : FP) = XP.coord (a * y) c by grind]
theorem wmat_spec {g b : Vec} {y : EP} (hg : g.size = 128) (hb : IsE XP b y) : j_wmat.Does O [] [g, b] fun _ out => IsW (out 0) y := by
  obtain ⟨sb, hv⟩ := isE_iff.1 hb
  have bb : Bnd b 16291530649 := Bnd.of_lt (by decide) fun k hk => by rw [hv k (by omega)]; exact c_val_lt _
  have n1 : (nat 4194304 : FP) = nat (2 ^ (22 + 17 * 0)) := rfl
  have n2 : (nat 12135302471 : FP) = nat (2 ^ (22 + 17 * 1)) := nat_mod (by decide +kernel)
  generalize hF : (fun a c i => XP.coord y ((8 + c - a) % 8) * nat (if c < a then 17 else 1) * (nat (2 ^ (22 + 17 * i)) : FP)) = F
  have key : ∀ a c i, (nat (rd b ((8 + c - a) % 8) * if c < a then 17 else 1) : FP) * nat (2 ^ (22 + 17 * i)) = F a c i := fun a c i => by
    subst hF; rw [nat_mul, hv _ (Nat.mod_lt _ (by omega)), nat_val]
  suffices j_wmat.Does O [] [g, b] fun _ out => (out 0).size = 128 ∧ ∀ a c i, a < 8 → c < 8 → i < 2 → rd (out 0) (16 * c + 2 * a + i) < 16291530649 ∧
      (nat (rd (out 0) (16 * c + 2 * a + i)) : FP) * sc Fields.P = F a c i from by subst hF; exact this
  clear hF hv hb
  vc_start
  vc_for ∀ u w i, u < 8 → w < c → i < 2 → rd g (16 * w + 2 * u + i) < 16291530649 ∧ (nat (rd g (16 * w + 2 * u + i)) : FP) * sc Fields.P = F u w i
  · intro u w i _ h; omega
  · vc_for ∀ u w i, u < 8 → w < c ∨ w = c ∧ u < a → i < 2 → rd g (16 * w + 2 * u + i) < 16291530649 ∧
      (nat (rd g (16 * w + 2 * u + i)) : FP) * sc Fields.P = F u w i
    · intro u w i hu h hi; exact inv u w i hu (by omega) hi
    · have b1 := bb ((8 + c - a) % 8)
      have b2 : (rd b ((8 + c - a) % 8) * if c < a then 17 else 1) < 2 ^ 42 := by split <;> omega
      vc_step 1
      have ev : v = rd b ((8 + c - a) % 8) * if c < a then 17 else 1 := by rw [hv]
      have bv : v < 2 ^ 42 := by rw [ev]; exact b2
      vc_call j_montp.spec O v 4194304 bv (by decide)
      have m1 := h_j_montp
      vc_step 1
      vc_call j_montp.spec O v 12135302471 bv (by decide)
      have m2 := h_j_montp
      vc
      intro u w i hu h hi
      by_cases e : u = a ∧ w = c
      · obtain ⟨rfl, rfl⟩ := e
        rw [n1, ev, key] at m1; rw [n2, ev, key] at m2
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · rw [rd_wr_ne (by omega), Nat.add_zero, rd_wr_same (by omega)]; exact m1
        · rw [rd_wr_same (by rw [size_wr]; omega)]; exact m2
      · rw [rd_wr_ne (by omega), rd_wr_ne (by omega)]
        exact inv u w i hu (by omega) hi
    · vc
      intro u w i hu h hi; exact inv u w i hu (by omega) hi
  · vc
    exact ⟨by omega, fun u w i hu hw hi => inv u w i hu hw hi⟩
theorem wdot_spec (l g : Vec) (sl : l.size = 16) (sg : g.size = 16) (bl : Bnd l 131072) (bg : Bnd g 16291530649) :
    j_wdot.Does O [] [l, g] fun r _ => r < 16291530649 ∧ (nat r : FP) * nat (2 ^ 22) = nat (sumN 16 fun k => rd l k * rd g k) := by
  have p : ∀ k, rd l k * rd g k ≤ 131072 * 16291530649 := fun k => Nat.mul_le_mul (Nat.le_of_lt (bl k)) (Nat.le_of_lt (bg k))
  have p0 := p 0
  have p1 := p 1
  have p2 := p 2
  have p3 := p 3
  have p4 := p 4
  have p5 := p 5
  have p6 := p 6
  have p7 := p 7
  have p8 := p 8
  have p9 := p 9
  have p10 := p 10
  have p11 := p 11
  have p12 := p 12
  have p13 := p 13
  have p14 := p 14
  have p15 := p 15
  have es : (sumN 16 fun k => rd l k * rd g k) = rd l 0 * rd g 0 + rd l 1 * rd g 1 + rd l 2 * rd g 2 + rd l 3 * rd g 3 + rd l 4 * rd g 4 + rd l 5 * rd g 5 + rd l 6 * rd g 6 + rd l 7 * rd g 7 + rd l 8 * rd g 8 + rd l 9 * rd g 9 + rd l 10 * rd g 10 + rd l 11 * rd g 11 + rd l 12 * rd g 12 + rd l 13 * rd g 13 + rd l 14 * rd g 14 + rd l 15 * rd g 15 := by
    simp only [sumN_succ, show ∀ f, sumN 0 f = 0 from fun _ => rfl, Nat.zero_add]
  rw [es]
  vc_start
  vc_step 2
  have bt : t ≤ 16 * (131072 * 16291530649) := by omega
  vc_call j_step.spec O t (by omega)
  obtain ⟨a1, m1, a2⟩ := h_j_step
  vc_call j_csub.spec O _ 16291530649 (by decide) (by omega)
  vc
  refine ⟨h_j_csub.2, ?_⟩
  rw [h_j_csub.1, nat_of_mod (p := Fields.P), ← nat_mul]
  refine nat_mod ?_
  rw [show rd l 0 * rd g 0 + rd l 1 * rd g 1 + rd l 2 * rd g 2 + rd l 3 * rd g 3 + rd l 4 * rd g 4 + rd l 5 * rd g 5 + rd l 6 * rd g 6 + rd l 7 * rd g 7 + rd l 8 * rd g 8 + rd l 9 * rd g 9 + rd l 10 * rd g 10 + rd l 11 * rd g 11 + rd l 12 * rd g 12 + rd l 13 * rd g 13 + rd l 14 * rd g 14 + rd l 15 * rd g 15 = t by omega]
  show _ % 16291530649 = _ % 16291530649
  rw [a2, Nat.add_mul_mod_self_right]
theorem sum16 (f : Nat → Nat) : sumN 16 f = sumN 8 fun a => f (2 * a) + f (2 * a + 1) := by
  simp only [sumN_succ, show ∀ f, sumN 0 f = 0 from fun _ => rfl, Nat.reduceMul, Nat.reduceAdd]; omega
theorem limbs17 (x : Nat) : (nat x : FP) = nat (x % 2 ^ 17) + nat (x / 2 ^ 17) * nat (2 ^ 17) := by
  rw [← nat_mul, ← nat_add]; congr 1; omega
theorem pow22 (i : Nat) : (nat (2 ^ (22 + 17 * i)) : FP) = nat (2 ^ 22) * nat (2 ^ (17 * i)) := by rw [Nat.pow_add, nat_mul]
theorem c_two_ne (k : Nat) : (nat (2 ^ k) : FP) ≠ 0 := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have a : (nat 2 : FP) ≠ 0 := by decide +kernel
    rw [Nat.pow_succ, nat_mul]; grind
theorem wmul_spec {x g : Vec} {a y : EP} (hx : IsE XP x a) (hg : IsW g (scE * y)) : j_wmul.Does O [] [x, g] fun _ out => IsE XP (out 0) (a * y) := by
  obtain ⟨sx, hv⟩ := isE_iff.1 hx
  have bx : Bnd x 16291530649 := Bnd.of_lt (by decide) fun k hk => by rw [hv k (by omega)]; exact c_val_lt _
  have sg := hg.1
  have key : ∀ (l : Vec) c r, c < 8 → (∀ u, u < 8 → rd l (2 * u) = rd x u % 2 ^ 17 ∧ rd l (2 * u + 1) = rd x u / 2 ^ 17) →
      r < 16291530649 → (nat r : FP) * nat (2 ^ 22) = nat (sumN 16 fun k => rd l k * rd (slice g (16 * c) 16) k) → r = (XP.coord (a * y) c).val := by
    intro l c r hc hl hr e
    have n := sc_ne Md.P
    have n2 := c_two_ne 22
    rw [sum16, c_nat_sumN, lsum_congr (g := fun u => nat (2 ^ 22) * (sc Fields.P)⁻¹ * (XP.coord a u * (XP.coord (scE * y) ((8 + c - u) % 8) * nat (if c < u then 17 else 1))))
      fun u hu => ?_, lsum_mul_left, ← coord_mul8 _ _ hc, show a * (scE * y) = XP.emb (sc Fields.P) * (a * y) by unfold scE; grind,
      XP.coord_smul _ _ _ (by rw [dimP]; exact hc)] at e
    · rw [← val_nat (p := Fields.P) hr, show (nat r : FP) = XP.coord (a * y) c by grind]
    · have hu := List.mem_range.1 hu
      obtain ⟨l0, l1⟩ := hl u hu
      have g0 := (hg.2 u c 0 hu hc (by decide)).2
      have g1 := (hg.2 u c 1 hu hc (by decide)).2
      have s := limbs17 (rd x u)
      rw [hv u hu, nat_val, ← hv u hu] at s
      rw [pow22] at g0 g1
      rw [Nat.add_zero, show (nat (2 ^ (17 * 0)) : FP) = 1 from nat_one] at g0
      rw [rd_slice_lt (by omega), rd_slice_lt (by omega), l0, l1, nat_add, nat_mul, nat_mul, s, ← Nat.add_assoc]
      generalize (nat (rd g (16 * c + 2 * u)) : FP) = G0 at *
      generalize (nat (rd g (16 * c + 2 * u + 1)) : FP) = G1 at *
      generalize XP.coord (scE * y) ((8 + c - u) % 8) * (nat (if c < u then 17 else 1) : FP) = V at *
      generalize (nat (2 ^ 22) : FP) = T at *
      generalize (nat (2 ^ (17 * 1)) : FP) = A at *
      generalize sc Fields.P = S at *
      grind
  have bg : ∀ c, c < 8 → Bnd (slice g (16 * c) 16) 16291530649 := fun c hc => Bnd.of_lt (by decide) fun k hk => by
    have hk' : k < 16 := by rwa [size_slice (by omega)] at hk
    rw [rd_slice_lt hk', show 16 * c + k = 16 * c + 2 * (k / 2) + k % 2 by omega]; exact (hg.2 _ c _ (by omega) hc (by omega)).1
  generalize hF : (fun c => (XP.coord (a * y) c).val) = F
  have key' : ∀ (l : Vec) c r, c < 8 → (∀ u, u < 8 → rd l (2 * u) = rd x u % 2 ^ 17 ∧ rd l (2 * u + 1) = rd x u / 2 ^ 17) →
      r < 16291530649 → (nat r : FP) * nat (2 ^ 22) = nat (sumN 16 fun k => rd l k * rd (slice g (16 * c) 16) k) → r = F c := by subst hF; exact key
  suffices j_wmul.Does O [] [x, g] fun _ out => (out 0).size = 8 ∧ ∀ c, c < 8 → rd (out 0) c = F c from
    this.mono fun _ out h => isE_iff.2 ⟨h.1, fun k hk => by rw [h.2 k hk, ← hF]⟩
  clear key hF hv hx hg
  generalize x = x0 at *
  vc_start
  vc_for Bnd l 131072 ∧ ∀ u, u < a → rd l (2 * u) = rd x0 u % 2 ^ 17 ∧ rd l (2 * u + 1) = rd x0 u / 2 ^ 17
  · exact ⟨Bnd.zeros (by decide), fun u h => by omega⟩
  · have b1 := bx a
    vc
    refine ⟨(inv.1.wr (by omega)).wr (by omega), fun u hu => ?_⟩
    by_cases e : u = a
    · subst e
      rw [rd_wr_ne (by omega), rd_wr_same (by omega), rd_wr_same (by rw [size_wr]; omega)]
      exact ⟨rfl, rfl⟩
    · simp only [rd_wr_ne (show 2 * u ≠ 2 * a + 1 by omega), rd_wr_ne (show 2 * u ≠ 2 * a by omega),
        rd_wr_ne (show 2 * u + 1 ≠ 2 * a + 1 by omega), rd_wr_ne (show 2 * u + 1 ≠ 2 * a by omega)]
      exact inv.2 u (by omega)
  · have L := inv
    vc_for ∀ w, w < c → rd x w = F w
    · intro w h; omega
    · vc_call wdot_spec O l (slice g (16 * c) 16) sz_l (size_slice (by omega)) L.1 (bg c hi_c)
      vc
      intro w hw
      by_cases e : w = c
      · subst e; rw [rd_wr_same (by omega)]; exact key' l w _ hi_c L.2 h_j_wdot.1 h_j_wdot.2
      · rw [rd_wr_ne e]; exact inv w (by omega)
    · vc
      exact ⟨by omega, inv⟩
end Threshold.JPf
