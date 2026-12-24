import NistP.Cert.Inv.NeonGroup
import NistP.Inversion.Inverse
/-! # Between the groups of steps of the inversion in NEON lanes -/
namespace NistP.Cert.Inv.Neon
open Isa NistP.Inversion

/-- The word is the integer modulo `2 ^ k`. -/
def Md (k : Nat) (a : W) (x : Int) : Prop := (2 : Int) ^ k ∣ (a.toNat : Int) - x

theorem Md.word {k : Nat} (h : k ≤ 64) (x : Int) : Md k (word x) x := by
  unfold Md; rw [word_toNat]
  exact (pow_dvd_pow 2 h).trans (by rw [← neg_sub]; exact Int.dvd_self_sub_emod.neg_right)

theorem Md.congr {k a x y} (h : Md k a x) (e : (2 : Int) ^ k ∣ x - y) : Md k a y := by
  have := Dvd.dvd.add h e; unfold Md; convert this using 1; ring

theorem Md.mono {k j a x} (h : Md k a x) (hj : j ≤ k) : Md j a x := (pow_dvd_pow 2 hj).trans h

theorem Md.add {k a b x y} (hk : k ≤ 64) (h : Md k a x) (g : Md k b y) : Md k (a + b) (x + y) := by
  rw [← word_of_toNat a, ← word_of_toNat b, word_add]
  exact (Md.word hk _).congr (by have := Dvd.dvd.add h g; convert this using 1; ring)

theorem Md.sub {k a b x y} (hk : k ≤ 64) (h : Md k a x) (g : Md k b y) : Md k (a - b) (x - y) := by
  rw [← word_of_toNat a, ← word_of_toNat b, word_sub]
  exact (Md.word hk _).congr (by have := Dvd.dvd.sub h g; convert this using 1; ring)

theorem Md.mul {k a b x y} (hk : k ≤ 64) (h : Md k a x) (g : Md k b y) : Md k (a * b) (x * y) := by
  rw [← word_of_toNat a, ← word_of_toNat b, word_mul]
  exact (Md.word hk _).congr (by have := (Dvd.dvd.mul_right h b.toNat).add (g.mul_left x); convert this using 1; ring)

theorem Md.low {k len a x} (h : Md k a x) (h1 : k ≤ len) (h2 : len ≤ 64) : Md k (c1 a 0 len) x := by
  refine Md.congr (x := a.toNat) ?_ h
  unfold Md; rw [c1_toNat _ _ h2]; push_cast
  rw [Int.ediv_one, ← neg_sub]
  exact (pow_dvd_pow 2 h1).trans Int.dvd_self_sub_emod.neg_right

theorem Md.cut {a x} (h : Md 30 a x) : c1 a 0 30 = Inversion.word (x % 2 ^ 30) := by
  have := word_toNat (x % 2 ^ 30)
  apply BitVec.eq_of_toNat_eq
  rw [c1_toNat _ _ (by omega)]; unfold Md at h; omega

theorem Md.signed {a x} (h : Md 32 a x) (hx : |x| ≤ 2 ^ 30) : sx 32 a = Inversion.word x := by
  rw [abs_le] at hx
  simp only [sx, Op.eval, W.sval]
  change Inversion.word _ = _
  congr 1; unfold Md at h; split <;> omega

theorem Md.up {k len a x} (h : Md len a x) (hk : k + len ≤ 64) : Md (k + len) (upW a k len) (2 ^ k * x) := by
  have := h.low le_rfl (show len ≤ 64 by omega)
  unfold Md at *
  rw [c1_toNat _ _ (by omega)] at this
  rw [upW, c2_toNat _ _ _ _ hk, pow_add]
  have := mul_dvd_mul_left ((2 : Int) ^ k) this
  convert this using 1; simp; ring

theorem md_high {z : Int} (h : |z| < 2 ^ 63) : Md 32 (c1 (word z) 30 32) (z / 2 ^ 30) := by
  have := word_toNat z
  rw [abs_lt] at h
  unfold Md; rw [c1_toNat _ _ (by omega)]; omega

def t32W (a : W) : W := c1 a 0 32
def m32 (a b : W) : W := t32W a * t32W b

theorem Md.t32 {k a x} (h : Md k a x) (hk : k ≤ 32 := by omega) : Md k (t32W a) x := h.low hk (by omega)
theorem Md.m32 {k a b x y} (h : Md k a x) (g : Md k b y) (hk : k ≤ 32 := by omega) : Md k (m32 a b) (x * y) :=
  (h.t32 hk).mul (by omega) (g.t32 hk)

/-! ## The ratio of the low words -/

def newton (t : W × W) : W × W := (m32 t.1 (2 - t32W t.1), m32 t.2 (2 - t32W t.1))

theorem newton_spec {t : W × W} {f g j : Int} {e : Nat} (h : Md 32 t.1 (f * j) ∧ Md 32 t.2 (g * j) ∧ (2 : Int) ^ e ∣ f * j - 1) :
    ∃ j, Md 32 (newton t).1 (f * j) ∧ Md 32 (newton t).2 (g * j) ∧ (2 : Int) ^ (e + e) ∣ f * j - 1 := by
  have a : Md 32 (2 - t32W t.1) (2 - f * j) := (Md.word (by omega) 2).sub (by omega) h.1.t32
  refine ⟨j * (2 - f * j), by rw [← mul_assoc]; exact h.1.m32 a, by rw [← mul_assoc]; exact h.2.1.m32 a, ?_⟩
  rw [pow_add, show f * (j * (2 - f * j)) - 1 = -((f * j - 1) * (f * j - 1)) by ring]
  exact (mul_dvd_mul h.2.2 h.2.2).neg_right

theorem ratio_spec (C : Calls) {a b : W} {f g : Int} (ha : Md 32 a f) (hb : Md 32 b g) (ho : f % 2 = 1) :
    (2 : Int) ^ 32 ∣ ((ratio.eval C [a, b]).getD 0 0).toNat * f - g := by
  have e : ratio.eval C [a, b] = let j := c2 (m32 a 3) 0 32 (m32 b 3) 0 32 ^^^ 0x200000002
      [t32W (newton (newton (newton (m32 a j, m32 b j)))).2] := by kernel_rfl
  rw [e]
  have h3 : Md 32 (m32 a 3) (f * 3) := ha.m32 (Md.word (by omega) 3)
  generalize m32 a 3 = i at h3
  generalize hj : c2 i 0 32 (m32 b 3) 0 32 ^^^ 0x200000002 = j
  have j5 : (2 : Int) ^ 5 ∣ f * j.toNat - 1 := by
    have : j.toNat % 2 ^ 5 = (i.toNat % 32) ^^^ 2 := by
      rw [← hj, BitVec.toNat_xor, Nat.xor_mod_two_pow, c2_toNat _ _ _ _ (by omega)]
      congr 1; omega
    have k : ∀ r < 32, r % 2 = 1 → (11 * r % 32 * (r ^^^ 2)) % 32 = 1 := by decide
    have k := k (i.toNat % 32) (by omega) (by unfold Md at h3; omega)
    rw [← this] at k
    have m : (f : Int) % 32 = (11 * (i.toNat % 32) % 32 : Nat) := by unfold Md at h3; omega
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, Int.mul_emod, show (2 : Int) ^ 5 = 32 from rfl, m]
    have : ((11 * (i.toNat % 32) % 32 : Nat) : Int) * ((j.toNat : Int) % 32) % 32 = 1 := by exact_mod_cast k
    rw [this]; rfl
  have mj : Md 32 j j.toNat := by simp [Md]
  obtain ⟨_, h⟩ := newton_spec (t := (m32 a j, m32 b j)) ⟨ha.m32 mj, hb.m32 mj, j5⟩
  obtain ⟨_, h⟩ := newton_spec h
  obtain ⟨z, -, h1, h2⟩ := newton_spec h
  have := (h1.t32.mul_right f).add (((pow_dvd_pow 2 (by omega : 32 ≤ 5 + 5 + (5 + 5) + (5 + 5 + (5 + 5)))).trans h2).mul_left g)
  simp only [List.getD_cons_zero]
  convert this using 1; ring

theorem correction_spec (C : Calls) {a b r : W} {x y z : Int} (ha : Md 30 a x) (hb : Md 30 b y) (hr : Md 30 r z) :
    Md 30 ((correction.eval C [a, b, r]).getD 0 0) (y - x * z) := by
  have e : correction.eval C [a, b, r] = [t32W b - m32 a r] := by kernel_rfl
  rw [e]; exact hb.t32.sub (by omega) (ha.m32 hr)

/-- Four times the low 30 bits of `g` stand in the low half of the word. -/
def Four (x : W) (g : Int) : Prop := (x.toNat / 4 % 2 ^ 30 : Nat) = g % 2 ^ 30

theorem joint_spec (C : Calls) {c : W} {f g v r z : Int} (hf : |f| < 2 ^ 30) (hg : |g| < 2 ^ 30) (hv : |v| ≤ 2 ^ 30) (hr : |r| < 2 ^ 30)
    (hc : Md 30 c z) :
    let o := joint.eval C [word (f + 2 ^ 31 * v + 2 ^ 30), word (4 * (g + 2 ^ 31 * r)), c]
    o.getD 0 0 = word ((f + v * z) % 2 ^ 30) ∧ Four (o.getD 1 0) (g + r * z) ∧ o.getD 2 0 = word v ∧ o.getD 3 0 = word r := by
  have e : ∀ F G, joint.eval C [F, G, c] = let r := asrW (G + 0x100000000) 33; let v := asrW F 31
      [c1 (m32 v c + t32W F) 0 30, t32W (t32W r * upW c 2 30 + t32W G), v, r] := fun _ _ => by kernel_rfl
  rw [abs_lt] at hf hg hr; rw [abs_le] at hv
  have ev : asrW (word (f + 2 ^ 31 * v + 2 ^ 30)) 31 = word v := by
    rw [asrW_word (by omega) (by omega) (by omega)]; congr 1; omega
  have er : asrW (word (4 * (g + 2 ^ 31 * r)) + 0x100000000) 33 = word r := by
    rw [show (0x100000000 : W) = word (2 ^ 32) from rfl, word_add, asrW_word (by omega) (by omega) (by omega)]; congr 1; omega
  simp only [e, ev, er, List.getD_cons_zero, List.getD_cons_succ, and_true]
  constructor
  · exact (Md.congr (((Md.word (by omega) v).m32 hc).add (by omega) (Md.word (by omega) _).t32) ⟨1 + 2 * v, by ring⟩).cut
  · have := ((((Md.word (by omega) r).t32.mul (by omega) (hc.up (k := 2) (by omega))).add (by omega)
      (Md.word (by omega) (4 * (g + 2 ^ 31 * r))).t32).t32).congr (y := 4 * (g + r * z)) ⟨2 * r, by ring⟩
    unfold Md at this; unfold Four
    generalize g + r * z = q at *
    omega

theorem column_one {A b f0 ρ : W} {k : Nat} {a c f g v u : Int} (hk : k ≤ 30) (hA : Md 32 A a) (hb : Md 32 b v) (hf : Md 30 f0 f) (h2 : 2 ≤ k)
    (ho : f % 2 = 1) (hρ : (2 : Int) ^ 32 ∣ ρ.toNat * f - g) (ha : (2 : Int) ^ 32 ∣ a * 2 ^ k - 2 ^ 30 * c) (h : 2 ^ 30 * c = u * f + v * g) :
    Md 32 (t32W (t32W A * upW f0 k (32 - k)) - m32 b ρ) u := by
  have up := (hf.mono (show 32 - k ≤ 30 by omega)).up (k := k) (by omega)
  rw [show k + (32 - k) = 32 by omega] at up
  refine ((hA.t32.mul (by omega) up).t32.sub (by omega) (hb.m32 (show Md 32 ρ ρ.toNat by simp [Md]))).congr ?_
  have co : IsCoprime ((2 : Int) ^ 32) f := IsCoprime.pow_left ⟨-(f / 2), 1, by omega⟩
  apply co.dvd_of_dvd_mul_right
  obtain ⟨e, he⟩ : (4 : Int) ∣ f * f - 1 := by
    obtain ⟨t, rfl⟩ : ∃ t, f = 2 * t + 1 := ⟨f / 2, by omega⟩
    exact ⟨t * t + t, by ring⟩
  have := ((ha.mul_right (f * f)).sub (hρ.mul_left v)).add (Dvd.intro (c * e) rfl)
  convert this using 1
  linear_combination h + 2 ^ 30 * c * he

theorem column_eval (C : Calls) (F G v r f ρ : W) : column.eval C [F, G, v, r, f, ρ] =
    [t32W (t32W F * upW f 30 (32 - 30)) - m32 v ρ, t32W (t32W G * upW f 28 (32 - 28)) - m32 r ρ] := by kernel_rfl

def middleW (a b f0 g0 f1 g1 f2 g2 : W) : W :=
  m32 b g2 + t32W (m32 a f2 + c1 ((sx 32 a * f1 + sx 32 b * g1) + (sx 32 a * f0 + sx 32 b * g0).sshiftRight 30) 30 32)

theorem middle_eval (C : Calls) (f0 g0 u q v r f1 g1 f2 g2 : W) : middle.eval C [f0, g0, u, q, v, r, f1, g1, f2, g2] =
    [middleW u v f0 g0 f1 g1 f2 g2, middleW q r f0 g0 f1 g1 f2 g2] := by kernel_rfl

theorem row_small {u v a b : Int} (h : |u| + |v| ≤ 2 ^ 30) : |u * (a % 2 ^ 30) + v * (b % 2 ^ 30)| ≤ 2 ^ 60 :=
  (abs_row_le (B := 2 ^ 30) h (by rw [abs_le]; omega) (by rw [abs_le]; omega)).trans (by norm_num)

/-- Bits 30 to 59 of a row of the matrix times the long numbers, over 2^30. -/
theorem middle_one {a b : W} {u v f g f' : Int} (ha : Md 32 a u) (hb : Md 32 b v) (h : |u| + |v| ≤ 2 ^ 30) (e : 2 ^ 30 * f' = u * f + v * g) :
    Md 30 (middleW a b (word (f % 2 ^ 30)) (word (g % 2 ^ 30)) (word (f / 2 ^ 30 % 2 ^ 30)) (word (g / 2 ^ 30 % 2 ^ 30))
      (word (f / 2 ^ 60 % 2 ^ 30)) (word (g / 2 ^ 60 % 2 ^ 30))) (f' / 2 ^ 30) := by
  have := abs_nonneg u; have := abs_nonneg v
  have A := row_small (a := f) (b := g) h
  have B := row_small (a := f / 2 ^ 30) (b := g / 2 ^ 30) h
  have sf : f = f % 2 ^ 30 + 2 ^ 30 * (f / 2 ^ 30 % 2 ^ 30) + 2 ^ 60 * (f / 2 ^ 60 % 2 ^ 30) + 2 ^ 90 * (f / 2 ^ 90) := by omega
  have sg : g = g % 2 ^ 30 + 2 ^ 30 * (g / 2 ^ 30 % 2 ^ 30) + 2 ^ 60 * (g / 2 ^ 60 % 2 ^ 30) + 2 ^ 90 * (g / 2 ^ 90) := by omega
  simp only [middleW, ha.signed (by omega), hb.signed (by omega), word_mul, word_add]
  generalize f % 2 ^ 30 = f0, f / 2 ^ 30 % 2 ^ 30 = f1, f / 2 ^ 60 % 2 ^ 30 = f2, f / 2 ^ 90 = f3, g % 2 ^ 30 = g0, g / 2 ^ 30 % 2 ^ 30 = g1,
    g / 2 ^ 60 % 2 ^ 30 = g2, g / 2 ^ 90 = g3 at *
  have e' : 2 ^ 30 * f' = (u * f0 + v * g0) + 2 ^ 30 * (u * f1 + v * g1) + 2 ^ 60 * (u * f2 + v * g2) + 2 ^ 90 * (u * f3 + v * g3) := by
    rw [e, sf, sg]; ring
  have m2 := ((hb.mono (by omega)).m32 (Md.word (k := 30) (by omega) g2))
  have m1 := ((ha.mono (by omega)).m32 (Md.word (k := 30) (by omega) f2))
  rw [abs_le] at A B
  rw [show (word (u * f0 + v * g0)).sshiftRight 30 = _ from sar_word (by omega) (by omega) 30, word_add]
  refine (m2.add (by omega) (m1.add (by omega) ((md_high (by rw [abs_lt]; omega)).mono (by omega))).t32).congr ?_
  rw [mul_add, mul_add ((2 : Int) ^ 60)] at e'
  generalize u * f0 + v * g0 = x0, u * f3 + v * g3 = x3, u * f1 = x1, v * g1 = y1, u * f2 = x2, v * g2 = y2 at *
  omega

/-- An entry in two words. -/
def Split (lo hi : W) (e : Int) : Prop := lo = word (e % 2 ^ 30) ∧ hi = word (e / 2 ^ 30)

def dotW (a x b y : W) : W := sx 32 a * sx 32 x + sx 32 b * sx 32 y

theorem matrix_eval (C : Calls) (a b c d u q v r : W) : matrix.eval C [a, b, c, d, u, q, v, r] =
    [c1 (dotW u a v b) 0 30, c1 (dotW q a r b) 0 30, sx 32 (c1 (dotW u a v b) 30 32), sx 32 (c1 (dotW q a r b) 30 32),
     c1 (dotW u c v d) 0 30, c1 (dotW q c r d) 0 30, sx 32 (c1 (dotW u c v d) 30 32), sx 32 (c1 (dotW q c r d) 30 32)] := by kernel_rfl

theorem entry_spec {a x b y : W} {u s v t : Int} (ha : Md 32 a u) (hx : Md 32 x s) (hb : Md 32 b v) (hy : Md 32 y t)
    (h : |u| + |v| ≤ 2 ^ 30) (hs : |s| ≤ 2 ^ 30) (ht : |t| ≤ 2 ^ 30) :
    Split (c1 (dotW a x b y) 0 30) (sx 32 (c1 (dotW a x b y) 30 32)) (u * s + v * t) := by
  have := abs_nonneg u; have := abs_nonneg v
  have B := abs_row_le h hs ht
  simp only [dotW, ha.signed (by omega), hb.signed (by omega), hx.signed hs, hy.signed ht, word_mul, word_add]
  exact ⟨(Md.word (by omega) _).cut, (md_high (by omega)).signed (by rw [abs_le] at *; omega)⟩

/-- A group with what belongs to it. -/
theorem half {C : Calls} (I : Fixed C) {s : State} {x hf hg : W} (ho : s.f % 2 = 1) (hy : |s.y| < 2 ^ 40) (hx : Four x s.g)
    (h1 : Md 30 hf (s.f / 2 ^ 30)) (h2 : Md 30 hg (s.g / 2 ^ 30)) :
    ∀ {F ρ G J U}, F = word (s.f % 2 ^ 30) → G = C.fn 8 [F, x, word (-s.y)] → ρ = (C.fn 9 [F, c1 x 2 30]).getD 0 0 →
      J = C.fn 11 [G.getD 0 0, G.getD 1 0, (C.fn 10 [hf, hg, ρ]).getD 0 0] → U = C.fn 12 [G.getD 0 0, G.getD 1 0, J.getD 2 0, J.getD 3 0, F, ρ] →
    let s' := run periodThree s 30
    let T := mat periodThree s 30
    c1 x 2 30 = word (s.g % 2 ^ 30) ∧ J.getD 0 0 = word (s'.f % 2 ^ 30) ∧ Four (J.getD 1 0) s'.g ∧ G.getD 2 0 = word (-s'.y) ∧
      Md 32 (U.getD 0 0) T.u ∧ Md 32 (U.getD 1 0) T.q ∧ Md 32 (J.getD 2 0) T.v ∧ Md 32 (J.getD 3 0) T.r := by
  intro F ρ G J U eF eG eρ eJ eU s' T
  subst eF
  have lo := s.low_odd ho (show 0 < 30 by omega)
  obtain ⟨g0, g1, g2⟩ := group_spec I ho hy hx
  obtain ⟨m1, m2⟩ := mat_low periodThree s ho 30
  obtain ⟨z1, z2⟩ := run_low_abs_lt periodThree s ho (show 0 < 30 by omega) 30
  obtain ⟨r1, r2⟩ := mat_spec periodThree _ lo 30
  rw [m1] at g0 g1 r1 r2; rw [m2] at g2
  rw [← eG] at g0 g1 g2
  have ex : c1 x 2 30 = word (s.g % 2 ^ 30) := by
    have := word_toNat (s.g % 2 ^ 30)
    apply BitVec.eq_of_toNat_eq
    rw [c1_toNat _ _ (by omega)]; unfold Four at hx; omega
  have hρ : (2 : Int) ^ 32 ∣ ρ.toNat * (s.f % 2 ^ 30) - s.g % 2 ^ 30 := by
    rw [eρ, I 9 _ rfl, ex]; exact ratio_spec C (Md.word (by omega) _) (Md.word (by omega) _) lo
  have hc : Md 30 ((C.fn 10 [hf, hg, ρ]).getD 0 0) (s.g / 2 ^ 30 - s.f / 2 ^ 30 * ρ.toNat) := by
    rw [I 10 _ rfl]; exact correction_spec C h1 h2 (by simp [Md])
  have rows := mat_rowsLe periodThree s 30
  have j := joint_spec C (v := (mat periodThree s 30).v) (r := (mat periodThree s 30).r) z1 z2 (by have := rows.1; have := abs_nonneg T.u; simp only [T] at *; omega) (mat_abs_qr_lt periodThree s 29).2 hc
  rw [← g0, ← g1, ← I 11 _ rfl, ← eJ] at j
  obtain ⟨j0, j1, j2, j3⟩ := j
  obtain ⟨w, hw⟩ : ∃ w : Int, (2 : Int) ^ 30 ∣ w * (s.low 30).f + 1 := by
    obtain ⟨a, b, e⟩ : IsCoprime ((2 : Int) ^ 30) (s.low 30).f := IsCoprime.pow_left ⟨-((s.low 30).f / 2), 1, by omega⟩
    exact ⟨-b, a, by linear_combination -e⟩
  have cg := Inversion.joint periodThree (s.low 30) lo le_rfl (s.f / 2 ^ 30) (s.g / 2 ^ 30) (γ := s.g / 2 ^ 30 - s.f / 2 ^ 30 * ρ.toNat) hw (by
    have := ((hw.mul_left ρ.toNat).sub (((pow_dvd_pow 2 (by omega : 30 ≤ 32)).trans hρ).mul_left w)).mul_left (-(s.f / 2 ^ 30))
    convert this using 1; simp only [State.low]; ring)
  rw [show (⟨(s.low 30).y, (s.low 30).f + s.f / 2 ^ 30 * 2 ^ 30, (s.low 30).g + s.g / 2 ^ 30 * 2 ^ 30⟩ : State) = s by
    cases s; simp only [State.low, State.mk.injEq, true_and]; omega, m1] at cg
  obtain ⟨-, c1', c2'⟩ := cg
  refine ⟨ex, j0.trans (congrArg word ?_), ?_, g2, ?_, ?_, j2 ▸ Md.word (by omega) _, j3 ▸ Md.word (by omega) _⟩
  · dsimp only at c1'; simp only [s']; omega
  · unfold Four at *; dsimp only at c2'; simp only [s']; omega
  · rw [eU, I 12 _ rfl, column_eval, j2, g0]
    exact column_one (by omega) (Md.word (by omega) _) (Md.word (by omega) _) (Md.word (by omega) _) (by omega) lo hρ ⟨2 ^ 29 * T.v + 2 ^ 28, by ring⟩ r1
  · rw [eU, I 12 _ rfl, column_eval, j3, g1]
    exact column_one (by omega) (Md.word (by omega) _) (Md.word (by omega) _) (Md.word (by omega) _) (by omega) lo hρ ⟨2 ^ 29 * T.r, by ring⟩ r2

/-- The waiting matrix, from word `i` on. -/
def Rows (v : Nat → W) (i : Nat) (P : Mat) : Prop :=
  Split (v i) (v (i + 2)) P.u ∧ Split (v (i + 1)) (v (i + 3)) P.q ∧ Split (v (i + 4)) (v (i + 6)) P.v ∧ Split (v (i + 5)) (v (i + 7)) P.r

/-- The low words and the counter of a state. -/
def Low (v : Nat → W) (s : State) : Prop := v 0 = word (s.f % 2 ^ 30) ∧ Four (v 1) s.g ∧ v 2 = word (-s.y)

/-- Sixty steps: the low words after them, and their matrix. -/
theorem short_spec {C : Calls} (I : Fixed C) {s : State} {x hf hg : W} (ho : s.f % 2 = 1) (hy : |s.y| < 2 ^ 39) (hx : Four x s.g)
    (h1 : Md 30 hf (s.f / 2 ^ 30)) (h2 : Md 30 hg (s.g / 2 ^ 30)) :
    let o := C.fn 15 [word (s.f % 2 ^ 30), x, word (-s.y), hf, hg, word (s.f / 2 ^ 30 % 2 ^ 30), word (s.g / 2 ^ 30 % 2 ^ 30),
      word (s.f / 2 ^ 60 % 2 ^ 30), word (s.g / 2 ^ 60 % 2 ^ 30)]
    Low (o.getD · 0) (run periodThree s 60) ∧ Rows (o.getD · 0) 3 (mat periodThree s 60) := by
  have e : ∀ F x y hf hg f1 g1 f2 g2, short.eval C [F, x, y, hf, hg, f1, g1, f2, g2] =
      let G := C.fn 8 [F, x, y]
      let ρ := (C.fn 9 [F, c1 x 2 30]).getD 0 0
      let J := C.fn 11 [G.getD 0 0, G.getD 1 0, (C.fn 10 [hf, hg, ρ]).getD 0 0]
      let U := C.fn 12 [G.getD 0 0, G.getD 1 0, J.getD 2 0, J.getD 3 0, F, ρ]
      let M := C.fn 13 [F, c1 x 2 30, U.getD 0 0, U.getD 1 0, J.getD 2 0, J.getD 3 0, f1, g1, f2, g2]
      let G' := C.fn 8 [J.getD 0 0, J.getD 1 0, G.getD 2 0]
      let ρ' := (C.fn 9 [J.getD 0 0, c1 (J.getD 1 0) 2 30]).getD 0 0
      let J' := C.fn 11 [G'.getD 0 0, G'.getD 1 0, (C.fn 10 [M.getD 0 0, M.getD 1 0, ρ']).getD 0 0]
      let U' := C.fn 12 [G'.getD 0 0, G'.getD 1 0, J'.getD 2 0, J'.getD 3 0, J.getD 0 0, ρ']
      J'.getD 0 0 :: J'.getD 1 0 :: G'.getD 2 0 ::
        pad 8 (C.fn 14 [U.getD 0 0, U.getD 1 0, J.getD 2 0, J.getD 3 0, U'.getD 0 0, U'.getD 1 0, J'.getD 2 0, J'.getD 3 0]) :=
    fun _ _ _ _ _ _ _ _ _ => by kernel_rfl
  rw [I 15 _ rfl, e]
  dsimp only
  generalize eG : C.fn 8 [word (s.f % 2 ^ 30), x, word (-s.y)] = G
  generalize eρ : (C.fn 9 [word (s.f % 2 ^ 30), c1 x 2 30]).getD 0 0 = ρ
  generalize eJ : C.fn 11 [G.getD 0 0, G.getD 1 0, (C.fn 10 [hf, hg, ρ]).getD 0 0] = J
  generalize eU : C.fn 12 [G.getD 0 0, G.getD 1 0, J.getD 2 0, J.getD 3 0, word (s.f % 2 ^ 30), ρ] = U
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := half I ho (by omega) hx h1 h2 rfl eG.symm eρ.symm eJ.symm eU.symm
  obtain ⟨r1, r2⟩ := mat_spec periodThree s ho 30
  have rows := mat_rowsLe periodThree s 30
  rw [I 13 _ rfl, middle_eval, a3]
  have m1 := middle_one a4 a6 rows.1 r1
  have m2 := middle_one a5 a7 rows.2 r2
  rw [← a0] at m1 m2
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  generalize middleW (U.getD 0 0) _ _ _ _ _ _ _ = hf' at m1 ⊢
  generalize middleW (U.getD 1 0) _ _ _ _ _ _ _ = hg' at m2 ⊢
  generalize eG' : C.fn 8 [J.getD 0 0, _, _] = G'
  generalize eρ' : (C.fn 9 [J.getD 0 0, _]).getD 0 0 = ρ'
  generalize eJ' : C.fn 11 [G'.getD 0 0, _, _] = J'
  generalize eU' : C.fn 12 [G'.getD 0 0, _, _, _, _, _] = U'
  obtain ⟨-, b1, b2, b3, b4, b5, b6, b7⟩ := half I (run_odd periodThree s ho 30) (by have := run_y_abs_le periodThree s 30; push_cast at this; omega) a2
    m1 m2 a1 eG'.symm eρ'.symm eJ'.symm eU'.symm
  have rows' := mat_rowsLe periodThree (run periodThree s 30) 30
  rw [show 60 = 30 + 30 from rfl, run_add, mat_add, show periodThree.drop 30 = periodThree from periodThree_drop 10, I 14 _ rfl, matrix_eval]
  have n := fun (a b : Int) (h : |a| + |b| ≤ 2 ^ 30) => (⟨by have := abs_nonneg b; omega, by have := abs_nonneg a; omega⟩ : |a| ≤ 2 ^ 30 ∧ |b| ≤ 2 ^ 30)
  exact ⟨⟨b1, b2, b3⟩, entry_spec b4 a4 b6 a5 rows'.1 (n _ _ rows.1).1 (n _ _ rows.2).1, entry_spec b5 a4 b7 a5 rows'.2 (n _ _ rows.1).1 (n _ _ rows.2).1,
    entry_spec b4 a6 b6 a7 rows'.1 (n _ _ rows.1).2 (n _ _ rows.2).2, entry_spec b5 a6 b7 a7 rows'.2 (n _ _ rows.1).2 (n _ _ rows.2).2⟩

end NistP.Cert.Inv.Neon
