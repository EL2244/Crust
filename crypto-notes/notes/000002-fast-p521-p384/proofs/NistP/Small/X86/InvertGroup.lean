import NistP.Small.X86.InvertCode
import NistP.Small.Check.X86Inv
import NistP.Small.Early
import NistP.Small.Words.Numbers
import NistP.Inversion.PackedScaled
import NistP.Inversion.InverseAsm
import Mathlib.Data.BitVec
/-! # The steps, the sign, the test and the reduction in machine_x86_64.S -/
namespace NistP.Small.X86.Invert
open Isa NistP.Inversion NistP.Small.Inv
variable {F : Calls}

def cut (x : W) (a n : ℕ) : W := BitVec.ofNat 64 (x.toNat >>> a % 2 ^ n + 2 ^ n * 0)
def up (x : W) (a n k : ℕ) : W := BitVec.ofNat 64 ((0 : W).toNat >>> 0 % 2 ^ k + 2 ^ k * (x.toNat >>> a % 2 ^ n + 2 ^ n * 0))

theorem cat1 (σ : ℕ → W) (i a n : ℕ) : catEval σ [⟨.n i, a, n⟩] = cut (σ i) a n := rfl
theorem cat2 (σ : ℕ → W) (i a n k : ℕ) : catEval σ [⟨.c 0#64, 0, k⟩, ⟨.n i, a, n⟩] = up (σ i) a n k := rfl
theorem cat3 (σ : ℕ → W) (i : ℕ) : catEval σ [⟨.c 0#64, 0, 7⟩, ⟨.n i, 0, 27⟩, ⟨.c 268435456#64, 0, 29⟩] = BitVec.ofNat 64 (2 ^ 7 * ((σ i).toNat % 2 ^ 27 + 2 ^ 55)) := by
  simp [catEval, catNat, Atom.eval]

/-- The value of a function of the table, as a term. -/
macro "spell " f:ident x:term : tactic => `(tactic| (
  obtain ⟨σ, s, e, r⟩ := opened $f $x (by decide) rfl
  rw [r]; clear r
  simp only [$f:ident, Sat, Stmt.Sat, Stmt.width, cat1, cat2, cat3, evC, evN, Nat.reduceAdd, seg, List.range, List.range.loop, List.map, List.cons.injEq, and_true] at s e ⊢
  simp only [s, ← e]))

def newton (f i : W) : W := cut i 0 32 * cut (cut (0#64 - cut (f * cut i 0 32) 0 32) 0 32 + 2#64) 0 32

theorem step_eval (a g c : W) : inv521.step.eval F [a, g, c] = [(tenStep ⟨a, g, c⟩).a, (tenStep ⟨a, g, c⟩).g, (tenStep ⟨a, g, c⟩).c] := by
  have z : Op.and.eval a (Op.sub.eval (Op.shl.eval 1#64 (cut g 0 8) 0#64) 1#64 0#64) 0#64 = bzhi a g := by
    have e : (cut g 0 8).toNat = g.toNat % 256 := by simp [cut]; omega
    simp only [Op.eval, bzhi, e]
    split
    · rename_i h
      generalize g.toNat % 256 = n at h
      congr 1; revert n; decide
    · exact BitVec.and_allOnes
  have m (x y p q : W) : Op.mux.eval (Op.eval (.borrow 64) x y 0#64) p q = cmov (carryCmp x y) p q := by
    simp only [Op.eval, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt, cmov, carryCmp, BitVec.ult, W.ofBool]
    by_cases h : x.toNat < y.toNat <;> simp [h]
  spell inv521.step [a, g, c]
  simp only [z, m, tenStep]
  simp [Op.eval, sar]

/-- The low 32 bits. -/
def lo (x : W) : BitVec 32 := x.setWidth 32
theorem lo_cut (x : W) : lo (cut x 0 32) = lo x := by apply BitVec.eq_of_toNat_eq; simp [lo, cut]
theorem lo_add (x y : W) : lo (x + y) = lo x + lo y := BitVec.setWidth_add _ _ (by decide)
theorem lo_mul (x y : W) : lo (x * y) = lo x * lo y := BitVec.setWidth_mul _ _ (by decide)
theorem lo_sub (x y : W) : lo (x - y) = lo x - lo y := by
  have := lo_add (x - y) y
  rw [BitVec.sub_add_cancel] at this
  rw [this, BitVec.add_sub_cancel]
theorem lo_xor (x y : W) : lo (x ^^^ y) = lo x ^^^ lo y := BitVec.setWidth_xor
theorem lo_word (z : ℤ) : lo (word z) = BitVec.ofInt 32 z := by
  apply BitVec.eq_of_toNat_eq; have := word_toNat z
  rw [lo, BitVec.toNat_setWidth, BitVec.toNat_ofInt]; omega
theorem lo_iff {w : W} {z : ℤ} : lo w = BitVec.ofInt 32 z ↔ (2 : ℤ) ^ 32 ∣ w.toNat - z := by
  rw [BitVec.toNat_eq, lo, BitVec.toNat_setWidth, BitVec.toNat_ofInt]; omega
theorem ofInt_sub (a b : ℤ) : BitVec.ofInt 32 a - BitVec.ofInt 32 b = BitVec.ofInt 32 (a - b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
theorem cut_toNat (x : W) (a n : ℕ) (h : n ≤ 64) : (cut x a n).toNat = x.toNat / 2 ^ a % 2 ^ n := by
  rw [cut, BitVec.toNat_ofNat, mul_zero, add_zero, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt ((Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) h))]
theorem up_toNat (x : W) (a n k : ℕ) : (up x a n k).toNat = 2 ^ k * (x.toNat / 2 ^ a % 2 ^ n) % 2 ^ 64 := by
  rw [up, BitVec.toNat_ofNat, mul_zero, add_zero, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; simp

theorem lo_newton (f : W) {i j : W} (h : lo i = lo j) : lo (newton f i) = lo (j * (2 - f * j)) := by
  simp only [newton, lo_cut, lo_mul, lo_add, lo_sub, h]; rw [show lo 0#64 = 0 from rfl, show lo 2#64 = lo 2 from rfl]; ring

theorem first_eval (f g : W) {a b : ℤ} (ha : (2 : ℤ) ^ 27 ∣ f.toNat - a) (hb : (2 : ℤ) ^ 27 ∣ g.toNat - b) : ∃ i, lo i = lo (inv40 (word (a % 2 ^ 27))) ∧
    inv521.first.eval F [f, g] = [word (64 * (a % 2 ^ 27)), word (128 * (b % 2 ^ 27 + 2 ^ 28 * 2 ^ 27)), word (b % 2 ^ 27), i] := by
  have e : inv521.first.eval F [f, g] = let a := cut f 0 27
    [up f 0 27 6, BitVec.ofNat 64 (2 ^ 7 * (g.toNat % 2 ^ 27 + 2 ^ 55)), cut g 0 27, cut (newton a (newton a (newton a (cut (up f 0 27 1 + a) 0 32 ^^^ 2#64)))) 0 32] := by
    spell inv521.first [f, g]
    simp only [Op.eval, newton, true_and, and_true]
  have low {x : W} {z : ℤ} (h : (2 : ℤ) ^ 27 ∣ x.toNat - z) : cut x 0 27 = word (z % 2 ^ 27) :=
    BitVec.eq_of_toNat_eq (by have := word_toNat (z % 2 ^ 27); rw [cut_toNat _ _ _ (by decide)]; omega)
  refine ⟨_, ?_, e.trans (by
    rw [low hb, show up f 0 27 6 = word (64 * (a % 2 ^ 27)) from BitVec.eq_of_toNat_eq (by have := word_toNat (64 * (a % 2 ^ 27)); rw [up_toNat]; omega),
      show BitVec.ofNat 64 (2 ^ 7 * (g.toNat % 2 ^ 27 + 2 ^ 55)) = word (128 * (b % 2 ^ 27 + 2 ^ 28 * 2 ^ 27)) from
        BitVec.eq_of_toNat_eq (by have := word_toNat (128 * (b % 2 ^ 27 + 2 ^ 28 * 2 ^ 27)); rw [BitVec.toNat_ofNat]; omega)])⟩
  rw [lo_cut, ← low ha]
  refine lo_newton _ (lo_newton _ (lo_newton _ ?_))
  rw [show 2#64 = (2 : W) from rfl, lo_xor, lo_xor, lo_cut, show up f 0 27 1 + cut f 0 27 = 3 * cut f 0 27 from
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_mul, up_toNat, cut_toNat _ _ _ (by decide), show (3 : W).toNat = 3 from rfl]; omega)]

/-- The end of a group, from 64·A and 128·B + e. -/
theorem last_eval {x y i a0 a1 b0 b1 : W} {A B G I v r fh gh : ℤ} (hx : x = word (64 * A)) (hy : y = word (128 * B) ∨ y = word (128 * B + 1)) (hi : lo i = .ofInt 32 I)
    (hv : sar (x + word (2 ^ 33)) 34 = word v) (hr : sar (y + word (2 ^ 34)) 35 = word r)
    (hf : lo (cut (a0 ||| up a1 0 34 30) 27 32) = .ofInt 32 fh) (hg : lo (cut (b0 ||| up b1 0 34 30) 27 32) = .ofInt 32 gh) :
    ∃ u q f g, inv521.last.eval F [x, y, word G, i, a0, a1, b0, b1] = [u, word v, q, word r, f, g] ∧ lo u = .ofInt 32 (I * (A * 2 ^ 27 - G * v)) ∧
      lo q = .ofInt 32 (I * (B * 2 ^ 27 - G * r)) ∧ lo f = .ofInt 32 (v * (gh - fh * G * I) + A) ∧ lo g = .ofInt 32 ((gh - fh * G * I) * r + B) := by
  have x1 : lo (up x 6 5 27) = .ofInt 32 (A * 2 ^ 27) := lo_iff.2 (by have := word_toNat (64 * A); rw [up_toNat, hx]; omega)
  have x2 : lo (cut x 6 58) = .ofInt 32 A := lo_iff.2 (by have := word_toNat (64 * A); rw [cut_toNat _ _ _ (by decide), hx]; omega)
  have := word_toNat (128 * B); have := word_toNat (128 * B + 1)
  have y1 : lo (up y 7 5 27) = .ofInt 32 (B * 2 ^ 27) := lo_iff.2 (by rw [up_toNat]; rcases hy with rfl | rfl <;> omega)
  have y2 : lo (cut y 7 57) = .ofInt 32 B := lo_iff.2 (by rw [cut_toNat _ _ _ (by decide)]; rcases hy with rfl | rfl <;> omega)
  have hv : Op.sar.eval (Op.add.eval x 8589934592#64 0#64) 34#64 0#64 = word v := hv
  have hr : Op.sar.eval (Op.add.eval y 17179869184#64 0#64) 35#64 0#64 = word r := hr
  generalize hG : word G = w
  have hG : lo w = .ofInt 32 G := hG ▸ lo_word G
  refine ⟨(inv521.last.eval F [x, y, w, i, a0, a1, b0, b1]).getD 0 0, (inv521.last.eval F [x, y, w, i, a0, a1, b0, b1]).getD 2 0,
    (inv521.last.eval F [x, y, w, i, a0, a1, b0, b1]).getD 4 0, (inv521.last.eval F [x, y, w, i, a0, a1, b0, b1]).getD 5 0, ?_⟩
  obtain ⟨σ, s, e, z⟩ := opened inv521.last [x, y, w, i, a0, a1, b0, b1] (by decide) rfl
  rw [z]; clear z
  simp only [inv521.last, Sat, Stmt.Sat, Stmt.width, cat1, cat2, evC, evN, Nat.reduceAdd, seg, List.range, List.range.loop, List.map, List.cons.injEq, and_true,
    List.getD_cons_zero, List.getD_cons_succ, true_and] at s e ⊢
  simp only [s, ← e, hv, hr, true_and]
  simp only [Op.eval, lo_cut _, lo_mul, lo_add, lo_sub, hf, hg, x1, x2, y1, y2, hi, hG, lo_word, ← BitVec.ofInt_mul, ← BitVec.ofInt_add, ofInt_sub, and_self]

theorem sign_eval (f : W) : inv521.sign.eval F [f] = [(1 - (f &&& 2)) <<< 20] := by
  have e : inv521.sign.eval F [f] = [up (0 - (up f 1 1 1 - 1)) 0 44 20] := by
    spell inv521.sign [f]
    simp only [Op.eval, newton, sar, true_and, and_true]
    repeat' constructor
  have a : up f 1 1 1 = f &&& 2 := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_and, show (2 : W).toNat = 2 ^ 1 from rfl, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (f.toNat / 2) with h | h <;> simp [up, Nat.shiftRight_eq_div_pow, h])
  rw [e, a, show 0 - ((f &&& 2) - 1) = 1 - (f &&& 2) by ring]
  generalize 1 - (f &&& 2) = t
  exact congrArg ([·]) (BitVec.eq_of_toNat_eq (by rw [up_toNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega))

theorem nine {y : List W} (l : y.length = 9) : ∃ a b c d e f g h i, y = [a, b, c, d, e, f, g, h, i] :=
  match y, l with | [_, _, _, _, _, _, _, _, _], _ => ⟨_, _, _, _, _, _, _, _, _, rfl⟩

def subs : List W → List W → W → List W
  | a :: r, m :: s, c => (a - m - (c &&& 1)) :: subs r s (Op.eval (.borrow 64) a m c)
  | _, _, _ => []

theorem subs_eq : ∀ (a m : List W) (c : Bool), a.length = m.length → number m + c.toNat ≤ number a → number (subs a m (W.ofBool c)) = number a - (number m + c.toNat)
  | [], [], c, _, _ => by simp [subs, number]
  | a :: r, m :: s, c, l, h => by
    have hc : (W.ofBool c).toNat % 2 = c.toNat := by cases c <;> rfl
    have hc' : (W.ofBool c &&& 1).toNat = c.toNat := by cases c <;> rfl
    have e : Op.eval (.borrow 64) a m (W.ofBool c) = W.ofBool (a.toNat < m.toNat + c.toNat) := by
      simp only [Op.eval, hc, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt m.isLt]
    have := a.isLt; have := m.isLt; have := c.toNat_le
    simp only [number] at h
    rw [subs, e, number, subs_eq r s _ (by simpa using l) (by by_cases k : a.toNat < m.toNat + c.toNat <;> simp [k] <;> omega), number, number,
      BitVec.toNat_sub, BitVec.toNat_sub, hc']
    by_cases k : a.toNat < m.toNat + c.toNat <;> simp [k] <;> omega

theorem reduce_of {f : List W → List W} {m : List W} (lm : m.length = 9)
    (h : ∀ y, y.length = 9 → f y = List.zipWith (Op.eval .mux (borrows y m 0)) y (subs y m 0)) (y) (l : y.length = 9) (lt : number y < 2 * number m) :
    number (f y) = number y % number m := by
  have b := borrows_eq y m false (l.trans lm.symm)
  have s := subs_eq y m false (l.trans lm.symm)
  have ls : (subs y m 0).length = 9 := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := nine l; obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := nine lm; rfl
  simp only [show W.ofBool false = 0 from rfl, Bool.toNat_false, add_zero] at b s
  rw [h y l, b]
  generalize subs y m 0 = z at *
  obtain ⟨_, _, _, _, _, _, _, _, _, ez⟩ := nine ls
  by_cases c : number y < number m
  · rw [Nat.mod_eq_of_lt c, decide_eq_true c]
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := nine l; rw [ez]; rfl
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), ← s (by omega), decide_eq_false c]
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := nine l; rw [ez]; rfl

end NistP.Small.X86.Invert
