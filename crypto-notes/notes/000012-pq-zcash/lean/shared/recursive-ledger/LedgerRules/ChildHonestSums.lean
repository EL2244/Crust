import LedgerRules.ChildRelation
import LedgerRules.ChildProgramTerms
/-! Honest sums, tag words and borrows. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.ChildWeights
open ByteBridge
theorem add_row (p q : UInt32) : AddRow (p + q) p q := by
  refine UInt32.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i l => ?_)
  show ((((p.toBitVec + q.toBitVec) ^^^ q.toBitVec) <<< 1 &&& ((p.toBitVec + q.toBitVec) ^^^ p.toBitVec) <<< 1 : BitVec 32)).getLsbD i =
    (((p.toBitVec + q.toBitVec) ^^^ p.toBitVec ^^^ q.toBitVec) ^^^ ((p.toBitVec + q.toBitVec) ^^^ p.toBitVec ^^^ q.toBitVec) <<< 1 : BitVec 32).getLsbD i
  generalize p.toBitVec = p; generalize q.toBitVec = q
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, l, decide_true, BitVec.getLsbD_add l]
  cases i with
  | zero => rw [BitVec.carry_zero]; cases p.getLsbD 0 <;> cases q.getLsbD 0 <;> simp
  | succ i =>
    simp only [show ¬ i + 1 < 1 by omega, decide_false, Nat.add_sub_cancel, BitVec.getLsbD_add (show i < 32 by omega), BitVec.carry_succ]
    cases p.getLsbD i <;> cases q.getLsbD i <;> cases p.getLsbD (i+1) <;> cases q.getLsbD (i+1) <;> cases BitVec.carry i p q false <;> rfl
abbrev Ins := Nat × Nat × Nat × Nat
def op (e : Ins) (v : Nat → UInt32) : UInt32 := if e.2.2.2 = 0 then v e.2.1 + v e.2.2.1 else ror (v e.2.1 ^^^ v e.2.2.1) (.ofNat e.2.2.2)
def rd (a : Array UInt32) (k : Nat) : UInt32 := a.getD k 0
def run : List Ins → Array UInt32 → Array UInt32 | [], a => a | e :: l, a => run l (a.setIfInBounds e.1 (op e (rd a)))
/-- m = the set of targets still to come -/
def wfP : List Ins → Nat → Bool
  | [], m => m == 0
  | e :: l, m => let n := m ^^^ 2^e.1; e.1 < 581 && m.testBit e.1 && !m.testBit e.2.1 && !m.testBit e.2.2.1 && wfP l n
theorem rd_set (a : Array UInt32) {d k} (x) (h : d < a.size) : rd (a.setIfInBounds d x) k = if d = k then x else rd a k := by
  simp only [rd, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, h]; split <;> rfl
theorem run_ok : ∀ l m a, wfP l m = true → a.size = 581 →
    (∀ k, m.testBit k = false → rd (run l a) k = rd a k) ∧ ∀ e ∈ l, rd (run l a) e.1 = op e (rd (run l a))
  | [], _, _, _, _ => ⟨fun _ _ => rfl, nofun⟩
  | e :: l, m, a, w, s => by
    simp only [wfP, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at w
    obtain ⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩ := w
    have ⟨i1, i2⟩ := run_ok l _ (a.setIfInBounds e.1 (op e (rd a))) w5 (by simpa using s)
    have k : ∀ k, m.testBit k = false → rd (run (e :: l) a) k = rd a k := fun k h => by
      have n : e.1 ≠ k := fun z => by simp [← z, w2] at h
      rw [run, i1 k (by simp [Nat.testBit_xor, h, Nat.testBit_two_pow, n]), rd_set _ _ (by omega), if_neg n]
    refine ⟨k, List.forall_mem_cons.2 ⟨?_, i2⟩⟩
    rw [op, k _ w3, k _ w4, run, i1 _ (by simp [Nat.testBit_xor, w2]), rd_set _ _ (by omega), if_pos rfl]; rfl
def mAll : Nat := (2^240 - 1) <<< 97 ||| (2^228 - 1) <<< 353
theorem prog_wf : wfP prog mAll = true := by decide +kernel
def Used (k : Nat) : Prop := k = 0 ∨ k = 63 ∨ k = 64 ∨ (81 ≤ k ∧ k ≤ 336) ∨ 353 ≤ k
instance : Decidable (Used k) := by unfold Used; infer_instance
def has (e : Ins) : Bool := prog.any fun x => x.1.beq e.1 && x == e
theorem adds_in : ∀ e ∈ adds, has (e.1, e.2.1, e.2.2, 0) = true ∧ Used e.1 ∧ Used e.2.1 ∧ Used e.2.2 := by decide +kernel
theorem nodes_in : ∀ e ∈ nodes, has e = true ∧ e.2.2.2 ≠ 0 ∧ Used e.1 ∧ Used e.2.1 ∧ Used e.2.2.1 := by decide +kernel
theorem adds_of {T : Nat → U} {u : Nat → UInt32} (z : u 0 = 0) (e : ∀ e ∈ prog, u e.1 = op e u)
    (h : ∀ h, h < 352 → Used (h+1) → u (h+1) = half T h) : Adds T := by
  let v := fun k => if 0 < k ∧ k ≤ 352 then half T (k-1) else u k
  have a : ∀ k, Used k → v k = u k := fun k q => by
    simp only [v]; split
    · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; exact (h k (by omega) q).symm
    · rfl
  have m : ∀ x, has x = true → u x.1 = op x u := fun x q => by
    simp only [has, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at q
    obtain ⟨y, my, _, rfl⟩ := q; exact e _ my
  refine ⟨v, z, fun k l => if_pos (by omega), fun x mx => ?_, fun x mx => ?_⟩
  · obtain ⟨p, q, r, s, t⟩ := nodes_in x mx
    rw [a _ r, a _ s, a _ t, m _ p, op, if_neg q]
  · obtain ⟨p, r, s, t⟩ := adds_in x mx
    rw [a _ r, a _ s, a _ t, m _ p]; exact add_row ..
theorem adds_zero {T : Nat → U} (h : ∀ w, 264 ≤ w → T w = 0) : Adds T :=
  adds_of (u := fun _ => 0) rfl (fun e _ => by simp [op, ror]) fun k _ q => by
    rw [half, h _ (by unfold Used at q; omega)]; split <;> rfl

def mkW (f : Nat → Bool) : Nat → U | 0 => 0 | n+1 => (if f n then eb n else 0) ^^^ mkW f n
theorem tb_eb {n} (h : n < 64) (j) : tb (eb n) j = decide (n = j) := by
  rw [tb, eb, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) h), Nat.testBit_two_pow]
theorem tb_mkW (f j) : ∀ n, n ≤ 64 → tb (mkW f n) j = (decide (j < n) && f j)
  | 0, _ => by simp [mkW, tb]
  | n+1, h => by
    rw [mkW, tb_xor, tb_mkW f j n (by omega)]
    by_cases q : n = j
    · subst q; cases t : f n <;> simp [tb_eb h, tb_zero]
    · have : (j < n + 1) = (j < n) := propext (by omega)
      cases f n <;> simp [tb_eb h, q, tb_zero, this]
theorem tb_W (f) {j} (h : j < 64) : tb (mkW f 64) j = f j := by simp [tb_mkW f j 64 (Nat.le_refl _), h]
theorem tb_ext {x y : U} (h : ∀ j, j < 64 → tb x j = tb y j) : x = y :=
  UInt64.toNat_inj.1 (Nat.eq_of_testBit_eq fun j => if l : j < 64 then h j l else
    (tb_hi x (by omega)).trans (tb_hi y (by omega)).symm)
/-- borrow into bit z -/
def bin (x y : U) (c : Bool) : Nat → Bool | 0 => c | z+1 => let b := bin x y c z; ((tb x z ^^ b) && (tb y z ^^ b)) ^^ tb y z
def bor (x y p : U) : U := mkW (fun z => bin x y (tb p 63) (z+1)) 64
theorem bor_ok (x y p) : Bor x y (bor x y p) p := tb_ext fun z l => by
  have : (if z = 0 then tb p 63 else tb (bor x y p) (z-1)) = bin x y (tb p 63) z := by
    cases z with
    | zero => rfl
    | succ z => exact tb_W _ (by omega)
  simp only [tb_and, tb_xor, tb_carry _ _ _ l, this]
  rw [bor, tb_W _ l, bin]; cases tb y z <;> simp
def bor4 (x y : Nat → U) : Nat → U | 0 => bor (x 0) (y 0) 0 | h+1 => bor (x (h+1)) (y (h+1)) (bor4 x y h)
theorem lt4' {x y D : W4} (a : Bor x.a y.a D.a 0) (b : Bor x.b y.b D.b D.a) (c : Bor x.c y.c D.c D.b) (d : Bor x.d y.d D.d D.c)
    (t : W4.lt x y = true) : tb D.d 63 = true := by
  have l0 := a.lt; have l1 := b.lt; have l2 := c.lt
  refine d.lt.2 ?_
  rw [W4.lt_iff, decide_eq_true_eq] at t
  simp only [W4.toNat, limbs, tb_zero] at *
  have := y.a.toNat_lt; have := y.b.toNat_lt; have := y.c.toNat_lt
  generalize tb D.a 63 = c0 at *; generalize tb D.b 63 = c1 at *; generalize tb D.c 63 = c2 at *
  cases c0 <;> cases c1 <;> cases c2 <;> simp at l0 l1 l2 ⊢ <;> omega

def jn (l h : UInt32) : U := .ofNat (l.toNat + 2^32 * h.toNat)
theorem lo_jn (l h) : lo (jn l h) = l ∧ hi (jn l h) = h := by
  have := l.toNat_lt; have := h.toNat_lt
  constructor <;> apply UInt32.toNat_inj.1 <;> simp [lo, hi, jn, Nat.shiftRight_eq_div_pow] <;> omega
def sums (B : Nat → U) : Array UInt32 := run prog (Array.ofFn (n := 581) fun k => if k.1 = 0 then 0 else half B (k.1 - 1))
def sw (a : Array UInt32) (w : Nat) : U := jn (rd a (2*w - 479)) (rd a (2*w - 478))
def gw (a : Array UInt32) (j : Nat) : U := if j < 2 then sw a (396+j) ^^^ sw a (399-j) else
  ((sw a (400+j) &&& (0x0000ffff0000ffff : U)) <<< (16 : U)) ^^^ ((sw a (400+j) &&& (0xffff0000ffff0000 : U)) >>> (16 : U))
/-- the row's tag words and the borrows of its fin sums, on base words B and their sums a -/
def fill (B : Nat → U) (a : Array UInt32) (w : Nat) : U :=
  if 412 ≤ w then bor4 (gw a) (fun h => B (248+h)) (w - 412) else if 408 ≤ w then bor4 (fun h => B (244+h)) (gw a) (w - 408)
  else if 288 ≤ w then sw a w else if 240 ≤ w ∧ w < 244 then gw a (w - 240) else B w
theorem fill_b (B a) {w} (h : w < 240 ∨ (244 ≤ w ∧ w < 288)) : fill B a w = B w := by
  rw [fill, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem fill_adds (B) : Adds (fill B (sums B)) := by
  have ⟨a, b⟩ := run_ok prog mAll (Array.ofFn (n := 581) fun k => if k.1 = 0 then 0 else half B (k.1 - 1)) prog_wf (by simp)
  have m : ∀ k, k < 97 → mAll.testBit k = false := by decide +kernel
  refine adds_of (u := rd (sums B)) ((a 0 (m 0 (by omega))).trans (by simp [rd])) b fun h l q => ?_
  unfold Used at q
  by_cases c : h < 96
  · rw [half, fill_b _ _ (by omega)]
    exact (a _ (m _ (by omega))).trans (by simp [rd, show h + 1 < 581 by omega, half])
  · rw [half, fill, if_neg (show ¬ 412 ≤ _ by omega), if_neg (show ¬ 408 ≤ _ by omega), if_pos (show 288 ≤ _ by omega), sw,
      (lo_jn ..).1, (lo_jn ..).2]
    split <;> exact congrArg _ (by omega)
theorem fill_bor (B a s) (hs : s < 2) (h) (hh : h < 4) : let T := fill B a
    Bor (T (244-4*s+h)) (T (240+8*s+h)) (T (408+4*s+h)) (if h = 0 then 0 else T (407+4*s+h)) := by
  have : (s = 0 ∨ s = 1) ∧ (h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3) := by omega
  rcases this with ⟨rfl | rfl, rfl | rfl | rfl | rfl⟩ <;> simp only [fill] <;> simp [bor4] <;> exact bor_ok ..
theorem fill_g (B a) : let T := fill B a
    T 240 = T 396 ^^^ T 399 ∧ T 241 = T 397 ^^^ T 398 ∧ ∀ j, j < 2 → T (242+j) =
    ((T (402+j) &&& (0x0000ffff0000ffff : U)) <<< (16 : U)) ^^^ ((T (402+j) &&& (0xffff0000ffff0000 : U)) >>> (16 : U)) := by
  refine ⟨by simp [fill, gw], by simp [fill, gw], fun j h => ?_⟩
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl <;> simp [fill, gw]
end LedgerRules.ChainCircuits.ChildWeights
