import Aggregate.Circuit.Statement.Fidelity.LimbsField
import Aggregate.Kernel.Proof.Carryless

set_option Elab.async false

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fields
open Aggregate.Circuit (xK fKn ev ev_xK ev_xor ev_shiftLeft)

theorem lit_eq {α : Type} (n : ℕ) (k : ℕ → α) : lit n k = k n := rfl

theorem nv_eq (x : UInt64) : nv x = x.toNat := rfl

theorem w64_eq (n : ℕ) : w64 n = n.toUInt64 := UInt64.toNat_inj.1 (by
  show n % 2 ^ 64 = _
  simp)

theorem w64_nat (n : ℕ) : (w64 n).toNat = n % 2 ^ 64 := rfl

def four (a b c d : ℕ) : ℕ := (a ||| b <<< 64) ||| (c <<< 128 ||| d <<< 192)

theorem four_eq {a b c : ℕ} (d : ℕ) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) :
    four a b c d = a + 2 ^ 64 * b + 2 ^ 128 * c + 2 ^ 192 * d := by
  have e1 : a ||| b <<< 64 = b <<< 64 + a := by rw [Nat.or_comm, Nat.shiftLeft_add_eq_or_of_lt ha]
  have e2 : c <<< 128 ||| d <<< 192 = (d <<< 64 + c) <<< 128 := by
    rw [Nat.shiftLeft_add_eq_or_of_lt hc, Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add, Nat.or_comm]
  have l : b <<< 64 + a < 2 ^ 128 := by rw [Nat.shiftLeft_eq]; omega
  rw [four, e1, e2, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt l]
  simp only [Nat.shiftLeft_eq]
  ring

theorem pack_eq (p : Q) :
    pack p = p.a.toNat + 2 ^ 64 * p.b.toNat + 2 ^ 128 * p.c.toNat + 2 ^ 192 * p.d.toNat :=
  four_eq _ p.a.toNat_lt p.b.toNat_lt p.c.toNat_lt

theorem pack_lt (p : Q) : pack p < 2 ^ 256 := by
  have := p.a.toNat_lt; have := p.b.toNat_lt; have := p.c.toNat_lt; have := p.d.toNat_lt
  rw [pack_eq]; omega

theorem Q_ext {p q : Q} (a : p.a.toNat = q.a.toNat) (b : p.b.toNat = q.b.toNat)
    (c : p.c.toNat = q.c.toNat) (d : p.d.toNat = q.d.toNat) : p = q := by
  cases p; cases q
  simp only [Q.mk.injEq]
  exact ⟨UInt64.toNat_inj.1 a, UInt64.toNat_inj.1 b, UInt64.toNat_inj.1 c, UInt64.toNat_inj.1 d⟩

theorem ofN_pack (p : Q) : ofN (pack p) = p := by
  have := p.a.toNat_lt; have := p.b.toNat_lt; have := p.c.toNat_lt; have := p.d.toNat_lt
  refine Q_ext ?_ ?_ ?_ ?_ <;>
    simp only [ofN, w64_nat, Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow, pack_eq] <;> omega

theorem pack_inj {p q : Q} (h : pack p = pack q) : p = q := by rw [← ofN_pack p, h, ofN_pack]

theorem ofC_eq (n : ℕ) : ofC n = ofN n := by
  unfold ofC
  simp only [Bool.cond_eq_ite, Nat.beq_eq]
  split_ifs with a b c d e
  all_goals first | rfl | (subst_vars; decide +kernel)

theorem ofC_pack (p : Q) : ofC (pack p) = p := by rw [ofC_eq, ofN_pack]

theorem limbAt_eq (n s : ℕ) : limbAt n s = n / 2 ^ s % 2 ^ 64 := by
  rw [← Nat.and_two_pow_sub_one_eq_mod, ← Nat.shiftRight_eq_div_pow]; rfl

theorem laneAt_eq (n s : ℕ) : laneAt n s = n / 2 ^ s % 2 ^ 128 := by
  rw [← Nat.and_two_pow_sub_one_eq_mod, ← Nat.shiftRight_eq_div_pow]; rfl

theorem wide_pack (p : Q) : wide (pack p) =
    (p.a.toNat ^^^ p.b.toNat <<< 128) ^^^ (p.c.toNat <<< 256 ^^^ p.d.toNat <<< 384) := by
  have := p.a.toNat_lt; have := p.b.toNat_lt; have := p.c.toNat_lt; have := p.d.toNat_lt
  have a : limbAt (pack p) 0 = p.a.toNat := by rw [limbAt_eq, pack_eq]; omega
  have b : limbAt (pack p) 64 = p.b.toNat := by rw [limbAt_eq, pack_eq]; omega
  have c : limbAt (pack p) 128 = p.c.toNat := by rw [limbAt_eq, pack_eq]; omega
  have d : limbAt (pack p) 192 = p.d.toNat := by rw [limbAt_eq, pack_eq]; omega
  rw [wide, a, b, c, d]; rfl

theorem pack_xor (p q : Q) : pack p ^^^ pack q = pack (p + q) := by
  show four p.a.toNat p.b.toNat p.c.toNat p.d.toNat ^^^ four q.a.toNat q.b.toNat q.c.toNat q.d.toNat =
    four (p.a ^^^ q.a).toNat (p.b ^^^ q.b).toNat (p.c ^^^ q.c).toNat
    (p.d ^^^ q.d).toNat
  have x : ∀ {a b c d : ℕ}, a < 2 ^ 64 → b < 2 ^ 64 → c < 2 ^ 64 → ∀ i, (four a b c d).testBit i =
      if i < 64 then a.testBit i else if i < 128 then b.testBit (i - 64) else
        if i < 192 then c.testBit (i - 128) else d.testBit (i - 192) := by
    intro a b c d ha hb hc i
    have z : ∀ {n j : ℕ}, n < 2 ^ 64 → 64 ≤ j → n.testBit j = false := fun h hj =>
      Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) hj))
    simp only [four, Nat.testBit_or, Nat.testBit_shiftLeft]
    split_ifs with h1 h2 h3
    · simp [show ¬ 64 ≤ i by omega, show ¬ 128 ≤ i by omega, show ¬ 192 ≤ i by omega]
    · simp [z ha (by omega : 64 ≤ i), show 64 ≤ i by omega, show ¬ 128 ≤ i by omega, show ¬ 192 ≤ i by omega]
    · simp [z ha (by omega : 64 ≤ i), z hb (by omega : 64 ≤ i - 64), show 128 ≤ i by omega,
        show ¬ 192 ≤ i by omega]
    · simp [z ha (by omega : 64 ≤ i), z hb (by omega : 64 ≤ i - 64), z hc (by omega : 64 ≤ i - 128),
        show 192 ≤ i by omega]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, x p.a.toNat_lt p.b.toNat_lt p.c.toNat_lt, x q.a.toNat_lt q.b.toNat_lt q.c.toNat_lt,
    x (UInt64.toNat_lt _) (UInt64.toNat_lt _) (UInt64.toNat_lt _)]
  split_ifs <;> simp [UInt64.toNat_xor]

theorem red0_eq (n : ℕ) : red0 n = (n % 2 ^ 64 ^^^ (n / 2 ^ 64 ^^^ (n / 2 ^ 64) <<< 1)) ^^^
    ((n / 2 ^ 64) <<< 3 ^^^ (n / 2 ^ 64) <<< 4) := by
  rw [← Nat.and_two_pow_sub_one_eq_mod, ← Nat.shiftRight_eq_div_pow]; rfl

theorem ev_red0 (n : ℕ) : ev xK (red0 n) = ev xK n := by
  have := words.2.2.1
  have f : fKn = 1 <<< 64 ^^^ (1 ^^^ 1 <<< 1 ^^^ 1 <<< 3 ^^^ 1 <<< 4) := by decide +kernel
  have r := ev_xK
  rw [f] at r
  simp only [ev_xor, ev_shiftLeft, Circuit.ev_one] at r
  have s : n = (n / 2 ^ 64) <<< 64 ^^^ n % 2 ^ 64 := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases h : i < 64
    · simp [h, show ¬ 64 ≤ i by omega]
    · simp [h, show 64 ≤ i by omega]
  rw [red0_eq]
  conv_rhs => rw [s]
  simp only [ev_xor, ev_shiftLeft]
  linear_combination ev xK (n / 2 ^ 64) * r - xK ^ 64 * ev xK (n / 2 ^ 64) * twoK

theorem red0_lt {n t : ℕ} (h : n / 2 ^ 64 * 16 < 2 ^ t) (ht : 64 ≤ t) : red0 n < 2 ^ t := by
  have : n % 2 ^ 64 < 2 ^ t := (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by norm_num) ht)
  rw [red0_eq]
  refine Nat.xor_lt_two_pow (Nat.xor_lt_two_pow this (Nat.xor_lt_two_pow ?_ ?_)) (Nat.xor_lt_two_pow ?_ ?_) <;>
    (try rw [Nat.shiftLeft_eq]) <;> omega

theorem red_lt {n : ℕ} (h : n < 2 ^ 128) : red n < 2 ^ 64 := by
  have : red0 n < 2 ^ 68 := red0_lt (by omega) (by norm_num)
  exact red0_lt (by omega) le_rfl

theorem ev_red (n : ℕ) : ev xK (red n) = ev xK n := by rw [red, ev_red0, ev_red0]

theorem x1_lt {h : ℕ} (l : h < 2 ^ 127) : x1 h < 2 ^ 128 :=
  Nat.xor_lt_two_pow (by omega) (by show h <<< 1 < _; rw [Nat.shiftLeft_eq]; omega)

theorem ev_x1 (h : ℕ) : ev xK (x1 h) = (xK + 1) * ev xK h := by
  have := words.2.2.1
  show ev xK (h ^^^ h <<< 1) = _
  rw [ev_xor, ev_shiftLeft]; ring

theorem laneAt_xor (a b s : ℕ) : laneAt (a ^^^ b) s = laneAt a s ^^^ laneAt b s := by
  show (a ^^^ b) >>> s &&& _ = (a >>> s &&& _) ^^^ (b >>> s &&& _)
  rw [Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right]

theorem laneAt_shift {h : ℕ} (l : h < 2 ^ 127) (j k : ℕ) :
    laneAt (h <<< (128 * j)) (128 * k) = if j = k then h else 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  have z : ∀ x, 127 ≤ x → h.testBit x = false := fun x hx =>
    Nat.testBit_lt_two_pow (l.trans_le (Nat.pow_le_pow_right (by norm_num) hx))
  rw [laneAt_eq, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_shiftLeft]
  split_ifs with e
  · subst e
    by_cases q : i < 128
    · simp [q]
    · simp [q, z i (by omega)]
  · by_cases q : i < 128
    · by_cases r : j < k
      · simp [z (i + 128 * k - 128 * j) (by omega)]
      · simp [show ¬ 128 * j ≤ i + 128 * k by omega]
    · simp [q]

theorem wd_w64 {n : ℕ} (h : n < 2 ^ 64) : wd (w64 n) = ev xK n := by
  rw [wd_ev, w64_nat, Nat.mod_eq_of_lt h]

theorem full_word {n : ℕ} (h : n < 2 ^ 64) (k : ℕ) (hk : k < 4) (p : ℕ)
    (hp : (n <<< (128 * k)).testBit p = true) : full.testBit p = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hp
  have : p - 128 * k < 64 := by
    by_contra t
    rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hp
    exact absurd hp.2 (by simp)
  have f : ∀ k < 4, ∀ i < 64, full.testBit (128 * k + i) = true := by decide +kernel
  rw [show p = 128 * k + (p - 128 * k) by omega]
  exact f k hk _ this

theorem words_mul (x y : UInt64) : red (cl x.toNat y.toNat) = (kmul x y).toNat := by
  have := words.2.2.1
  rw [cl_eq (x.toNat_lt.trans (Nat.pow_lt_pow_right (a := 2) (m := 64) (by norm_num) (by norm_num)))
    (b := y.toNat) (full_word y.toNat_lt 0 (by norm_num))]
  have l : cm x.toNat y.toNat < 2 ^ (63 + 64) := cm_lt x.toNat_lt 64 _ y.toNat_lt
  have r := red_lt (l.trans (by norm_num))
  have e : w64 (red (cm x.toNat y.toNat)) = kmul x y :=
    wd_injective (by rw [wd_w64 r, ev_red, ev_cm, wd_kmul, wd_ev, wd_ev])
  rw [← e, w64_nat, Nat.mod_eq_of_lt r]

theorem wide_mul (p q : Q) : low7 (cl (wide (pack p)) (wide (pack q))) = pack (p * q) := by
  have := words.2.2.1
  have two : (2 : E4) = 0 := CharTwo.two_eq_zero
  have sub : ∀ r : Q, ∀ i, (wide (pack r)).testBit i = true → full.testBit i = true := fun r i h => by
    rw [wide_pack, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor] at h
    by_contra t
    have a := fun e => t (full_word r.a.toNat_lt 0 (by norm_num) i e)
    have b := fun e => t (full_word r.b.toNat_lt 1 (by norm_num) i e)
    have c := fun e => t (full_word r.c.toNat_lt 2 (by norm_num) i e)
    have d := fun e => t (full_word r.d.toNat_lt 3 (by norm_num) i e)
    simp only [mul_zero, Nat.shiftLeft_zero, mul_one, Nat.reduceMul, imp_false, Bool.not_eq_true] at a b c d
    simp [a, b, c, d] at h
  have la : wide (pack p) < 2 ^ 448 := Nat.lt_pow_two_of_testBit _ fun i hi => by
    by_contra t
    have := sub p i (by simpa using t)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide +kernel : full < 2 ^ 448)
      (Nat.pow_le_pow_right (by norm_num) hi))] at this
    exact absurd this (by simp)
  rw [cl_eq la (sub q), wide_pack, wide_pack]
  have l : ∀ x y : UInt64, cm x.toNat y.toNat < 2 ^ 127 := fun x y => cm_lt (s := 63) x.toNat_lt 64 _ y.toNat_lt
  set c0 := cm p.a.toNat q.a.toNat with h0
  set c1 := cm p.a.toNat q.b.toNat ^^^ cm p.b.toNat q.a.toNat with h1
  set c2 := cm p.a.toNat q.c.toNat ^^^ cm p.b.toNat q.b.toNat ^^^ cm p.c.toNat q.a.toNat with h2
  set c3 := cm p.a.toNat q.d.toNat ^^^ cm p.b.toNat q.c.toNat ^^^ cm p.c.toNat q.b.toNat ^^^
    cm p.d.toNat q.a.toNat with h3
  set c4 := cm p.b.toNat q.d.toNat ^^^ cm p.c.toNat q.c.toNat ^^^ cm p.d.toNat q.b.toNat with h4
  set c5 := cm p.c.toNat q.d.toNat ^^^ cm p.d.toNat q.c.toNat with h5
  set c6 := cm p.d.toNat q.d.toNat with h6
  have x := @Nat.xor_lt_two_pow
  have l0 : c0 < 2 ^ 127 := l _ _
  have l1 : c1 < 2 ^ 127 := x (l _ _) (l _ _)
  have l2 : c2 < 2 ^ 127 := x (x (l _ _) (l _ _)) (l _ _)
  have l3 : c3 < 2 ^ 127 := x (x (x (l _ _) (l _ _)) (l _ _)) (l _ _)
  have l4 : c4 < 2 ^ 127 := x (x (l _ _) (l _ _)) (l _ _)
  have l5 : c5 < 2 ^ 127 := x (l _ _) (l _ _)
  have l6 : c6 < 2 ^ 127 := l _ _
  generalize hz : cm _ _ = z
  have ez : z = c0 <<< (128 * 0) ^^^ c1 <<< (128 * 1) ^^^ c2 <<< (128 * 2) ^^^ c3 <<< (128 * 3) ^^^
      c4 <<< (128 * 4) ^^^ c5 <<< (128 * 5) ^^^ c6 <<< (128 * 6) := by
    rw [← hz, h0, h1, h2, h3, h4, h5, h6]
    refine ev_inj ?_
    simp only [ev_cm, ev_xor, ev_shiftLeft]
    ring
  have g : ∀ k, laneAt z (128 * k) = (if 0 = k then c0 else 0) ^^^ (if 1 = k then c1 else 0) ^^^
      (if 2 = k then c2 else 0) ^^^ (if 3 = k then c3 else 0) ^^^ (if 4 = k then c4 else 0) ^^^
      (if 5 = k then c5 else 0) ^^^ (if 6 = k then c6 else 0) := fun k => by
    rw [ez]
    simp only [laneAt_xor, laneAt_shift l0, laneAt_shift l1, laneAt_shift l2, laneAt_shift l3,
      laneAt_shift l4, laneAt_shift l5, laneAt_shift l6]
  have g0 : laneAt z 0 = c0 := by simpa using g 0
  have g1 : laneAt z 128 = c1 := by simpa using g 1
  have g2 : laneAt z 256 = c2 := by simpa using g 2
  have g3 : laneAt z 384 = c3 := by simpa using g 3
  have g4 : laneAt z 512 = c4 := by simpa using g 4
  have g5 : laneAt z 640 = c5 := by simpa using g 5
  have g6 : laneAt z 768 = c6 := by simpa using g 6
  have up : ∀ {n : ℕ}, n < 2 ^ 127 → n < 2 ^ 128 := fun h => by omega
  have k5 := x l5 l6
  have k4 := x l4 k5
  have r0 := red_lt (up (x l0 k4))
  have r1 := red_lt (x (up (x l1 k5)) (x1_lt k4))
  have r2 := red_lt (x (up (x l2 l6)) (x1_lt k5))
  have r3 := red_lt (x (up (x l3 k4)) (x1_lt l6))
  have e : (⟨w64 (red (c0 ^^^ (c4 ^^^ (c5 ^^^ c6)))),
      w64 (red (c1 ^^^ (c5 ^^^ c6) ^^^ x1 (c4 ^^^ (c5 ^^^ c6)))),
      w64 (red (c2 ^^^ c6 ^^^ x1 (c5 ^^^ c6))), w64 (red (c3 ^^^ (c4 ^^^ (c5 ^^^ c6)) ^^^ x1 c6))⟩ : Q) =
      p * q := by
    refine emb_injective ?_
    rw [emb_mul, emb_eq, emb_eq p, emb_eq q, wd_w64 r0, wd_w64 r1, wd_w64 r2, wd_w64 r3]
    simp only [ev_red, ev_xor, ev_x1, h0, h1, h2, h3, h4, h5, h6, ev_cm, ← wd_ev, map_add, map_mul, map_one]
    have hY : Y ^ 4 = Y ^ 3 + (algebraMap K E4 xK + 1) * Y + 1 := by
      have := emb_y qy3
      have a : wd u0 = 0 := wd_zero
      have b : wd u1 = 1 := wd_one
      simp only [emb_eq, Q.y, qy3, wd_xor, wd_kmul, wd_three, a, b, map_add, map_mul, map_one, map_zero] at this
      linear_combination -this
    generalize algebraMap K E4 xK = t at hY ⊢
    generalize algebraMap K E4 (wd p.a) = a0
    generalize algebraMap K E4 (wd p.b) = a1
    generalize algebraMap K E4 (wd p.c) = a2
    generalize algebraMap K E4 (wd p.d) = a3
    generalize algebraMap K E4 (wd q.a) = b0
    generalize algebraMap K E4 (wd q.b) = b1
    generalize algebraMap K E4 (wd q.c) = b2
    generalize algebraMap K E4 (wd q.d) = b3
    linear_combination (-((a1 * b3 + a2 * b2 + a3 * b1 + (a2 * b3 + a3 * b2 + a3 * b3)) +
      (a2 * b3 + a3 * b2 + a3 * b3) * Y + a3 * b3 * Y ^ 2)) * hY
  rw [← e, low7, low6, low5, low4, g0, g1, g2, g3, g4, g5, g6]
  simp only [pack, nv_eq, w64_nat, Nat.mod_eq_of_lt r0, Nat.mod_eq_of_lt r1, Nat.mod_eq_of_lt r2,
    Nat.mod_eq_of_lt r3, Nat.xor_eq]

theorem nmulG_pack (p q : Q) : nmulG (pack p) (pack q) = pack (p * q) := by
  unfold nmulG
  simp only [Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs with h
  · have hp : pack p < 2 ^ 64 := lt_of_le_of_lt Nat.left_le_or h
    have hq : pack q < 2 ^ 64 := lt_of_le_of_lt Nat.right_le_or h
    have z : ∀ r : Q, pack r < 2 ^ 64 → r = ⟨r.a, 0, 0, 0⟩ := fun r hr => by
      rw [pack_eq] at hr
      refine Q_ext rfl ?_ ?_ ?_ <;> simp only [UInt64.toNat_zero] <;> omega
    have m : p * q = ⟨kmul p.a q.a, 0, 0, 0⟩ := emb_injective (by
      rw [emb_mul, z p hp, z q hq]; simp [emb_eq, wd_kmul])
    rw [m, z p hp, z q hq]
    simpa [pack_eq] using words_mul p.a q.a
  · exact wide_mul p q

theorem nmul_pack (p q : Q) : nmul (pack p) (pack q) = pack (p * q) := by
  have o : pack 1 = 1 := by decide +kernel
  unfold nmul
  simp only [Bool.cond_eq_ite, Nat.beq_eq]
  split_ifs with a b
  · rw [pack_inj (a.trans o.symm), one_mul]
  · rw [pack_inj (b.trans o.symm), mul_one]
  · exact nmulG_pack p q

theorem gMul_eq (p q : Q) : gMul p q = p * q := by rw [gMul, lit_eq, nmulG_pack, ofC_pack]

theorem nat_zero (x : UInt64) : x.toNat = 0 ↔ x = 0 := by rw [← UInt64.toNat_inj]; rfl

theorem nat_one (x : UInt64) : x.toNat ^^^ 1 = 0 ↔ x = 1 := by
  rw [Nat.xor_eq_zero_iff, ← UInt64.toNat_inj]; rfl

theorem fZero_iff (p : Q) : fZero p = true ↔ p = 0 := by
  cases p
  show _ ↔ _ = Q.mk 0 0 0 0
  simp [fZero, hiN, nat_zero, and_assoc]

theorem fOne_iff (p : Q) : fOne p = true ↔ p = 1 := by
  cases p
  show _ ↔ _ = Q.mk 1 0 0 0
  simp only [fOne, hiN, nv_eq, Nat.beq_eq, Nat.lor_eq, Nat.xor_eq, Nat.or_eq_zero_iff, nat_zero, nat_one,
    Q.mk.injEq, and_assoc]

theorem fZero_eq (p : Q) : fZero p = ops.isZero p := by
  rw [Bool.eq_iff_iff, fZero_iff]; simp [ops]

theorem fLow_eq (p : Q) : fLow p = p.low := by
  rw [Bool.eq_iff_iff, low_iff']
  simp [fLow, hiN, nat_zero, and_assoc]

theorem fAdd_eq (p q : Q) : fAdd p q = p + q := by
  unfold fAdd
  simp only [Bool.cond_eq_ite, fZero_iff]
  split_ifs with a b
  · rw [a, zero_add]
  · rw [b, add_zero]
  · rw [lit_eq, Nat.xor_eq, pack_xor, ofC_pack]

theorem atY_eq (p q : Q) (l : fLow q = true) (h : yIdx p ≠ 0) : atY (yIdx p) q.a = p * q := by
  have a : wd u0 = 0 := wd_zero
  obtain ⟨b, c, d⟩ := (low_iff' q).1 (fLow_eq q ▸ l)
  refine emb_injective ?_
  rw [emb_mul, emb_eq p, emb_eq q, b, c, d]
  unfold yIdx at h ⊢
  simp only [Bool.cond_eq_ite, nv_eq, Nat.beq_eq, Nat.lor_eq, Nat.xor_eq, Nat.or_eq_zero_iff, nat_zero,
    nat_one] at h ⊢
  split_ifs at h ⊢ with h1 h2 h3
  · rw [show atY 1 q.a = ⟨u0, q.a, u0, u0⟩ from rfl]; simp [emb_eq, a, h1, mul_comm]
  · rw [show atY 2 q.a = ⟨u0, u0, q.a, u0⟩ from rfl]; simp [emb_eq, a, h2, mul_comm]
  · rw [show atY 3 q.a = ⟨u0, u0, u0, q.a⟩ from rfl]; simp [emb_eq, a, h3, mul_comm]
  · exact absurd rfl h

theorem fMul_eq (p q : Q) : fMul p q = p * q := by
  unfold fMul
  simp only [lit_eq, Bool.cond_eq_ite, fOne_iff, Nat.beq_eq, gMul_eq]
  split_ifs with a b c d e f
  · rw [a, one_mul]
  · rw [b, mul_one]
  · rfl
  · exact atY_eq p q c d
  · rfl
  · rw [mul_comm]; exact atY_eq q p e f
  · rfl

theorem fy_eq (i : ℕ) : fy i = ops.y i := by
  unfold fy
  simp only [Bool.cond_eq_ite, Nat.beq_eq]
  split_ifs
  all_goals first | (subst_vars; decide +kernel) | rfl

theorem fck_eq (n : ℕ) : fck n = ops.ck n := by
  unfold fck
  simp only [Bool.cond_eq_ite, Nat.beq_eq]
  split_ifs
  · subst_vars; decide +kernel
  · subst_vars; decide +kernel
  · rw [w64_eq]; rfl

theorem ofW_eq (w : UInt64) : ofW w = ⟨w, 0, 0, 0⟩ := by
  unfold ofW
  simp only [Bool.cond_eq_ite, Nat.beq_eq, nv_eq]
  split_ifs with a b
  · rw [(nat_zero w).1 a]; rfl
  · rw [show w = 1 from UInt64.toNat_inj.1 b]; rfl
  · rfl

theorem flimb_eq (p : Q) (l : ℕ) : flimb p l = p.limb l := by
  unfold flimb Q.limb
  simp only [Bool.cond_eq_ite, Nat.beq_eq, ofW_eq]
  split_ifs <;> rfl

theorem fops_eq : fops = ops := by
  rw [fops, funext fZero_eq, funext fLow_eq, funext fck_eq, funext fy_eq]; rfl

theorem fAdd_fun : fAdd = Q.add := funext₂ fAdd_eq
theorem fMul_fun : fMul = Q.mul := funext₂ fMul_eq
theorem flimb_fun : flimb = Q.limb := funext₂ flimb_eq

end Aggregate.Iop.Fidelity.Kernel
