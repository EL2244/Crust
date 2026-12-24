import NistP.Vartime.Lattice.Loops
import NistP.Vartime.Lattice.Table
import NistP.Vartime.Recode.Parts
import NistP.Cert.Shell.HalfMath
import NistP.Cert.Shell.Run
import Mathlib.Data.Nat.ModEq
import Isa.LayerSound
import Isa.ReachTactic
/-! # Operations as the word functions write them, and what is shown of each function -/
namespace NistP.Vartime.Lattice
open Isa NistP.Shell

variable (a b c v n : W) (p : Bool)

theorem e_less : Op.sub.eval 0#64 (Op.ltu.eval a b 0#64) 0#64 = mask (a.ult b) := (mask_ltu rfl rfl).trans rfl
theorem e_zero : Op.sub.eval 0#64 (Op.eqz.eval a 0#64 0#64) 0#64 = mask (a == 0) := (mask_eqz rfl rfl).trans rfl
theorem e_choose : (Op.tern 202).eval (mask p) a b = if p then a else b := by
  cases p
  exacts [sel_zero rfl rfl, sel_ones rfl rfl]
theorem e_shl : Op.shl.eval a (Op.and.eval n 63#64 0#64) 0#64 = a <<< (n.toNat % 64) := shl_var rfl rfl
theorem e_shr : Op.shr.eval a (Op.and.eval n 63#64 0#64) 0#64 = a >>> (n.toNat % 64) := shr_var rfl rfl
theorem e_turn : Op.sub.eval (Op.xor.eval v (mask p) 0#64) (mask p) 0#64 = if p then -v else v := turned v p
theorem e_not : Op.xor.eval a 18446744073709551615#64 0#64 = ~~~a := BitVec.xor_allOnes
theorem e_shr1 : Op.shr.eval a 1#64 0#64 = a >>> 1 := rfl
theorem e_shl32 : Op.shl.eval a 32#64 0#64 = a <<< 32 := rfl
theorem e_shl63 : Op.shl.eval a 63#64 0#64 = a <<< 63 := rfl
theorem e_sar32 : Op.sar.eval a 32#64 0#64 = a.sshiftRight 32 := rfl
theorem e_sar63 : Op.sar.eval a 63#64 0#64 = a.sshiftRight 63 := rfl
theorem e_lz : Op.lzcnt.eval a 0#64 0#64 = lz a := rfl
theorem e_add : Isa.Op.add.eval a b c = a + b := rfl
theorem e_sub : Op.sub.eval a b c = a - b := rfl
theorem e_mul : Op.mul.eval a b c = a * b := rfl
theorem e_or : Op.or.eval a b c = a ||| b := rfl
theorem e_xor : Op.xor.eval a b c = a ^^^ b := rfl

theorem neg_diff : -(a - b) = b - a := by rw [BitVec.neg_sub, BitVec.add_comm, BitVec.sub_eq_add_neg]

theorem eval_sub (F : Calls) (f : Fn) (x : List W) {n : ℕ} (h : f.nIn = n := by rfl) : f.eval F x = f.eval F (sub x 0 n) := by
  rw [← eval_range, ← h]
  congr 1
  refine List.ext_getElem (by simp [sub]) fun i h1 h2 => ?_
  have : i < f.nIn := by simpa using h1
  rw [List.getElem_eq_getD 0 (h := h2), sub, seg_getD this]; simp

/-- Evaluates a function without calls on the words of its argument. -/
macro "open_fn " n:num : tactic => `(tactic| (
  rw [eval_sub _ _ _ (n := $n)]
  simp only [sub, seg, Nat.reduceAdd, word]
  simp only [reduceFnEval, List.getD_cons_zero, List.getD_cons_succ, e_less, e_zero, e_choose, e_not, e_shl, e_shr, e_turn, e_shr1, e_shl32, e_shl63,
    e_sar32, e_sar63, e_lz]
  simp only [e_add, e_sub, e_mul, e_or, e_xor, neg_diff]))

def InitSpec (f : List W → List W) : Prop := ∀ x, InitIs (word x 0) (word x 1) (word (f x) 0) (word (f x) 1) (word (f x) 2) (word (f x) 3) (word (f x) 4)
  (word (f x) 5) ∧ True
def CoreSpec (f : List W → List W) : Prop := ∀ x, CoreIs (word x 0) (word x 1) (word x 2) (word x 3) (word x 4) (word x 5) (word (f x) 0) (word (f x) 1)
  (word (f x) 2) (word (f x) 3) (word (f x) 4) (word (f x) 5) ∧ True
def StepSpec (f : List W → List W) : Prop := ∀ a (x y : W) lim j, 1 ≤ lim → lim ≤ 31 → (word a 7).toNat = 2 * lim →
  Going x.toNat y.toNat lim j (word a 0) (word a 1) (word a 2) (word a 3) (word a 4) (word a 5) (word a 6) →
  Going x.toNat y.toNat lim (j + 1) (word (f a) 0) (word (f a) 1) (word (f a) 2) (word (f a) 3) (word (f a) 4) (word (f a) 5) (word (f a) 6)
def StepsSpec (f : List W → List W) : Prop := ∀ x, StepsRel (word x 0) (word x 1) (word x 2) (word (f x) 0) (word (f x) 1) ∧ True

def scaled (c : W) : List W → ℕ
  | [] => 0
  | a :: r => c.toNat * a.toNat + 2 ^ 64 * scaled c r

theorem scaled_eq (c : W) : ∀ l, scaled c l = c.toNat * wv l
  | [] => rfl
  | a :: r => by simp only [scaled, scaled_eq c r, wv, val]; ring

def ScaleSpec (k m : ℕ) (f : List W → List W) : Prop := ∀ x, wv (sub (f x) 0 m) = scaled (word x 0) (sub x 1 k) % 2 ^ (64 * m) ∧ True
def MinusSpec (k : ℕ) (f : List W → List W) : Prop := ∀ x, (wv (sub (f x) 0 k) + wv (sub x k k)) % 2 ^ (64 * k) = wv (sub x 0 k) ∧ True
def NegSpec (k : ℕ) (f : List W → List W) : Prop := ∀ x, ((word x 0).toNat = 0 → wv (sub (f x) 0 k) = wv (sub x 1 k)) ∧
  ((word x 0).toNat = 2 ^ 64 - 1 → (wv (sub (f x) 0 k) + wv (sub x 1 k)) % 2 ^ (64 * k) = 0)
def RowSpec (w h : ℕ) (f : List W → List W) : Prop := ∀ x, RowIs w h (word x 0) (word x 1) (wv (sub x 2 w)) (wv (sub x (2 + w) w)) (wv (sub x (2 + 2 * w) h))
  (wv (sub x (2 + 2 * w + h) h)) (wv (sub (f x) 0 w)) (wv (sub (f x) w h)) ∧ True
def DoneSpec (w l : ℕ) (f : List W → List W) : Prop := ∀ x, (0 < (word (f x) 0).toNat ↔ (wv (sub x 0 w) : ℤ) < 2 ^ l) ∧ True
def TopSpec (w l : ℕ) (f : List W → List W) : Prop := ∀ x, TopIs l (wv (sub x 0 w)) (wv (sub x w w)) (word (f x) 0) (word (f x) 1) (word (f x) 2) (word (f x) 3)
  (word (f x) 4) (word (f x) 5) (word (f x) 6) ∧ True
def WindowsSpec (f : List W → List W) : Prop := ∀ x, WindowsAre (word x 0) (word x 1) (word x 2) (word x 3) (word x 4) (word x 5) (word x 6)
  (word (f x) 0) (word (f x) 1) (word (f x) 2) (word (f x) 3) (word (f x) 4) (word (f x) 5) ∧ True
def WideSpec (f : List W → List W) : Prop := ∀ x, WideIs (word x 0) (word x 1) (word x 2) (word x 3) (word x 4) (word (f x) 0) (word (f x) 1) (word (f x) 2)
  (word (f x) 3) ∧ True
def MidSpec (f : List W → List W) : Prop := ∀ x, MidIs (word x 0) (word x 1) (word x 2) (word x 3) (word x 4) (word x 5) (word (f x) 0) (word (f x) 1)
    (word (f x) 2) (word (f x) 3) (word (f x) 4) (word (f x) 5) (word (f x) 6) ∧
  word (f x) 7 = mask ((word (f x) 4 - 1).ult (word x 6)) ∧ word (f x) 8 = limitOf (word x 6 - word (f x) 4 + 1)
def MatrixSpec (f : List W → List W) : Prop := ∀ x,
  word (f x) 0 = low32 (word x 0) * word x 2 + high32 (word x 0) * word x 4 ∧ word (f x) 1 = low32 (word x 0) * word x 3 + high32 (word x 0) * word x 5 ∧
  word (f x) 2 = low32 (word x 1) * word x 2 + high32 (word x 1) * word x 4 ∧ word (f x) 3 = low32 (word x 1) * word x 3 + high32 (word x 1) * word x 5

/-- The numbers `a, b, s, t`, one after the other. -/
def HoldsL (n e : ℤ) (bits l w h r : ℕ) (v : List W) : Prop :=
  Holds n e bits l h r (wv (sub v 0 w)) (wv (sub v w w)) (wv (sub v (2 * w) h)) (wv (sub v (2 * w + h) h))

def Live (n e : ℤ) (bits l w h r : ℕ) (live : W) (v : List W) : Prop := HoldsL n e bits l w h r v ∧ (live = 0 → (wv (sub v w w) : ℤ) < 2 ^ l)

def RoundSpec (n : ℤ) (bits l w h : ℕ) (f : List W → List W) : Prop := ∀ x, (∀ e r, HoldsL n e bits l w h r (sub x 0 (2 * w + 2 * h)) →
  (2 : ℤ) ^ l ≤ wv (sub x w w) → HoldsL n e bits l w h (r + 1) (sub (f x) 0 (2 * w + 2 * h))) ∧ True
def TurnSpec (n : ℤ) (bits l w h : ℕ) (f : List W → List W) : Prop := ∀ x e r, Live n e bits l w h r (word x 0) (sub x 1 (2 * w + 2 * h)) →
  Live n e bits l w h (r + 1) (word (f x) 0) (sub (f x) 1 (2 * w + 2 * h))

theorem Live.turn {n e : ℤ} {bits l w h r : ℕ} {live done live1 live2 : W} {v new v1 v2 : List W} (k : Live n e bits l w h r live v)
    (d : 0 < done.toNat ↔ (wv (sub v w w) : ℤ) < 2 ^ l) (s1 : Sel (0 < done.toNat) live1 0 live)
    (c : HoldsL n e bits l w h r v → (2 : ℤ) ^ l ≤ wv (sub v w w) → HoldsL n e bits l w h (r + 1) new) (s2 : Sel (0 < live1.toNat) v1 new v)
    (s3 : Sel (0 < live.toNat) live2 live1 live) (s4 : Sel (0 < live.toNat) v2 v1 v) : Live n e bits l w h (r + 1) live2 v2 := by
  by_cases lv : live = 0
  · have : ¬ 0 < live.toNat := by rw [lv]; decide
    rw [s3.2 this, s4.2 this]
    exact ⟨Holds.stay k.1 (k.2 lv), k.2⟩
  have pos : 0 < live.toNat := Nat.pos_of_ne_zero fun k => lv (BitVec.eq_of_toNat_eq k)
  rw [s3.1 pos, s4.1 pos]
  by_cases z : 0 < done.toNat
  · rw [s1.1 z] at s2 ⊢
    rw [s2.2 (by decide)]
    exact ⟨Holds.stay k.1 (d.1 z), fun _ => d.1 z⟩
  · rw [s1.2 z] at s2 ⊢
    rw [s2.1 pos]
    exact ⟨c k.1 (not_lt.1 (mt d.2 z)), fun k => absurd k lv⟩

theorem second_of {c up down x2 y2 limit r0 r1 k0 k1 : W} (e : c = mask ((up - 1).ult down)) (st : StepsRel x2 y2 limit r0 r1)
    (el : limit = limitOf (down - up + 1)) (s : Sel (0 < c.toNat) [k0, k1] [r0, r1] [1#64, 4294967296#64]) :
    ((up - 1).ult down → StepsRel x2 y2 (limitOf (down - up + 1)) k0 k1) ∧ (¬ (up - 1).ult down → k0 = 1 ∧ k1 = 0x100000000) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨rfl, rfl, -⟩ : k0 = r0 ∧ k1 = r1 ∧ True := by simpa using s.1 (by rw [e, h]; decide)
    exact el ▸ st
  · simpa using s.2 (by rw [e, Bool.eq_false_iff.2 h]; decide)

/-- From `(n, 0)` and `(e, 1)` to the shorter vector. -/
def Reduces (n : ℕ) (l w h : ℕ) (x y : List W) : Prop := wv (sub x 0 w) = n → wv (sub x w w) < n → wv (sub x (2 * w) h) = 0 → wv (sub x (2 * w + h) h) = 1 →
  ∃ t : ℤ, (wv (sub y (2 * w + h) h) : ℤ) ≡ t [ZMOD 2 ^ (64 * h)] ∧ Result n (wv (sub x w w)) l (wv (sub y w w)) t

theorem xor_mask {r a s c : W} (e : r = Op.eval .xor a s c) :
    (s.toNat = 0 → r.toNat = a.toNat) ∧ (s.toNat = 2 ^ 64 - 1 → r.toNat + a.toNat = 2 ^ 64 - 1) := by
  subst e
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain rfl : s = 0#64 := BitVec.eq_of_toNat_eq h
    simp [Op.eval]
  · obtain rfl : s = BitVec.allOnes 64 := BitVec.eq_of_toNat_eq h
    have := a.isLt
    simp only [Op.eval, BitVec.xor_allOnes, BitVec.toNat_not]; omega

theorem row_of {M N : ℕ} {p q a b s t lo hi x u y sign : ℕ} (a1 : a < M) (b1 : b < M) (p1 : p < 2 ^ 63) (q1 : q < 2 ^ 63) (l1 : lo < M) (h1 : hi < 2 ^ 64)
    (x1 : x < M) (d : (lo + M * hi + q * b % (M * 2 ^ 64)) % (M * 2 ^ 64) = p * a % (M * 2 ^ 64))
    (s0 : hi < 2 ^ 63 → sign = 0) (s1 : 2 ^ 63 ≤ hi → sign = 2 ^ 64 - 1) (x0 : sign = 0 → x = lo) (xn : sign = 2 ^ 64 - 1 → (x + lo) % M = 0)
    (e : (u + q * t % N) % N = p * s % N) (y0 : sign = 0 → y = u) (yn : sign = 2 ^ 64 - 1 → (y + u) % N = 0)
    (lt : |(p * a - q * b : ℤ)| < M) : (x : ℤ) = |(p * a - q * b : ℤ)| ∧ (y : ℤ) ≡ sg (p * a - q * b) * (p * s - q * t) [ZMOD N] := by
  have pa : p * a < M * 2 ^ 63 := by rw [Nat.mul_comm M]; exact Nat.mul_lt_mul'' p1 a1
  have qb : q * b < M * 2 ^ 63 := by rw [Nat.mul_comm M]; exact Nat.mul_lt_mul'' q1 b1
  have hm : M * (hi + 1) ≤ M * 2 ^ 64 := Nat.mul_le_mul_left _ h1
  have m2 : M * 2 ^ 63 ≤ M * 2 ^ 64 := Nat.mul_le_mul_left _ (by norm_num)
  rw [Nat.mod_eq_of_lt (qb.trans_le m2), Nat.mod_eq_of_lt (pa.trans_le m2)] at d
  rw [Nat.mul_add, Nat.mul_one] at hm
  have eu : (u : ℤ) ≡ p * s - q * t [ZMOD N] := by
    have : u + q * t ≡ p * s [MOD N] := by rw [Nat.ModEq, ← e, Nat.add_mod_mod]
    simpa using (Int.natCast_modEq_iff.2 this).sub_right (q * t)
  obtain ⟨l2, l3⟩ := abs_lt.1 lt
  rw [← Nat.cast_mul, ← Nat.cast_mul] at l2 l3 ⊢
  generalize p * a = A at *
  generalize q * b = B at *
  rcases Nat.lt_or_ge (lo + M * hi + B) (M * 2 ^ 64) with k | k
  · rw [Nat.mod_eq_of_lt k] at d
    obtain rfl : hi = 0 := by
      by_contra c
      have : M * 1 ≤ M * hi := Nat.mul_le_mul_left _ (by omega)
      omega
    have z := s0 (by norm_num)
    rw [x0 z, y0 z, sg, if_neg (by omega), one_mul, abs_of_nonneg (by omega)]
    exact ⟨by omega, eu⟩
  · rw [Nat.mod_eq_sub_mod k, Nat.mod_eq_of_lt (by omega)] at d
    obtain rfl : hi = 2 ^ 64 - 1 := by
      by_contra c
      have : M * (hi + 2) ≤ M * 2 ^ 64 := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add] at this
      omega
    have z := s1 (by norm_num)
    have lo0 : 0 < lo := by omega
    have := xn z
    rw [Nat.mod_eq_sub_mod (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero this)), Nat.mod_eq_of_lt (by omega)] at this
    have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero (xn z))
    rw [sg, if_pos (by omega), abs_of_neg (by omega)]
    refine ⟨by omega, ?_⟩
    have k : ((y + u : ℕ) : ℤ) ≡ (0 : ℕ) [ZMOD N] := Int.natCast_modEq_iff.2 (by rw [Nat.ModEq, yn z, Nat.zero_mod])
    simpa using k.sub eu

theorem sign_nat (a : W) : (a.toNat < 2 ^ 63 → (a.sshiftRight 63).toNat = 0) ∧ (2 ^ 63 ≤ a.toNat → (a.sshiftRight 63).toNat = 2 ^ 64 - 1) := by
  have := n_sar63 (r := a.sshiftRight 63) (a := a) (b := 63#64) (c := 0) rfl (by decide)
  omega

theorem wv_snoc (σ : ℕ → W) : ∀ k o, wv (seg σ o (k + 1)) = wv (seg σ o k) + 2 ^ (64 * k) * (σ (o + k)).toNat
  | 0, o => by simp [seg, wv, val]
  | k + 1, o => by
    have := wv_snoc σ k (o + 1)
    simp only [seg, wv, val] at this ⊢
    rw [this, show o + 1 + k = o + (k + 1) by omega]; ring

theorem wv_seg_lt (σ : ℕ → W) (o k : ℕ) : wv (seg σ o k) < 2 ^ (64 * k) := by simpa only [length_seg] using wv_lt (seg σ o k)

theorem row_is {w h : ℕ} {P Q p q hi sign : W} {a b s t : List W} {pa qb d lo x ps qt u y : ℕ}
    (ep : p = (P ^^^ P.sshiftRight 63) - P.sshiftRight 63) (eq : q = (Q ^^^ Q.sshiftRight 63) - Q.sshiftRight 63)
    (a1 : wv a < 2 ^ (64 * w)) (b1 : wv b < 2 ^ (64 * w)) (l1 : lo < 2 ^ (64 * w)) (x1 : x < 2 ^ (64 * w))
    (c1 : pa = scaled p a % 2 ^ (64 * (w + 1))) (c2 : qb = scaled q b % 2 ^ (64 * (w + 1))) (c3 : (d + qb) % 2 ^ (64 * (w + 1)) = pa)
    (ed : d = lo + 2 ^ (64 * w) * hi.toNat) (es : sign = hi.sshiftRight 63) (x0 : sign.toNat = 0 → x = lo)
    (xn : sign.toNat = 2 ^ 64 - 1 → (x + lo) % 2 ^ (64 * w) = 0) (c5 : ps = scaled p s % 2 ^ (64 * h)) (c6 : qt = scaled q t % 2 ^ (64 * h))
    (c7 : (u + qt) % 2 ^ (64 * h) = ps) (y0 : sign.toNat = 0 → y = u) (yn : sign.toNat = 2 ^ 64 - 1 → (y + u) % 2 ^ (64 * h) = 0) :
    RowIs w h P Q (wv a) (wv b) (wv s) (wv t) x y := by
  rintro P' Q' rfl rfl hP hQ lt
  have p' : (p.toNat : ℤ) = |P'| := ep ▸ size_ofInt hP
  have q' : (q.toNat : ℤ) = |Q'| := eq ▸ size_ofInt hQ
  rw [← p'] at hP
  rw [← q'] at hQ
  rw [← p', ← q'] at lt ⊢
  subst c1 c2 ed c5 c6
  rw [scaled_eq, scaled_eq, Nat.mul_add, pow_add] at c3
  rw [scaled_eq, scaled_eq] at c7
  exact_mod_cast row_of a1 b1 (by exact_mod_cast hP) (by exact_mod_cast hQ) l1 hi.isLt x1 c3 (es ▸ (sign_nat hi).1) (es ▸ (sign_nat hi).2) x0 xn c7 y0 yn
    (by exact_mod_cast lt)

end NistP.Vartime.Lattice
