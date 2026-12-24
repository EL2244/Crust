import Proof.Port.Flat
import Proof.Routine.Sound
/-! # Numbers as slices, and operations on them -/
namespace PQ.Port
open Isa Isa.Sym PQ.Top
open NistP.Edge (Ty)

variable {τ : Nat → W}

theorem cat_bit (s : Slice) (r : Bits) (i : Nat) : (catNat τ (s :: r)).testBit i =
    if i < s.len then (s.src.eval τ).toNat.testBit (s.lo + i) else (catNat τ r).testBit (i - s.len) := by
  rw [catNat, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  split <;> simp [*]

theorem cat_lt : ∀ l : Bits, catNat τ l < 2 ^ width l
  | [] => by simp [catNat, width]
  | s :: r => by
    refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    rw [width] at hi
    rw [cat_bit, ite_eq_right (by omega)]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (cat_lt r) (Nat.pow_le_pow_right (by decide) (by omega)))

theorem cat_le {l : Bits} {n} (h : width l ≤ n) : catNat τ l < 2 ^ n :=
  Nat.lt_of_lt_of_le (cat_lt l) (Nat.pow_le_pow_right (by decide) h)

theorem isZero_bit {s : Slice} (h : Slice.isZero s = true) {i} (hi : i < s.len) : (s.src.eval τ).toNat.testBit (s.lo + i) = false := by
  unfold Slice.isZero at h
  split at h <;> rename_i e <;> rw [Nat.beq_eq] at h
  · have := congrArg (·.testBit i) h
    simpa [hi, e, Atom.eval] using this
  · omega

theorem zero_bit (n i : Nat) : ((zero n).src.eval τ).toNat.testBit i = false := by simp [zero, Atom.eval]

theorem cat_push (s : Slice) (r : Bits) : catNat τ (push s r) = catNat τ (s :: r) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  cases r with
  | nil =>
    rw [push]; cases z : Slice.isZero s
    · rfl
    · rw [cat_bit]; split
      · rw [isZero_bit z ‹_›]; simp [catNat]
      · simp [catNat]
  | cons t r =>
    rw [push]; cases z : Slice.isZero s
    · rw [Bool.cond_false]; simp only [Bool.cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq]
      split
      · rename_i c; simp only [cat_bit, ← c.1, ← c.2]
        by_cases a : i < s.len
        · rw [ite_eq_left (by omega), ite_eq_left a]
        · by_cases b : i < s.len + t.len
          · rw [ite_eq_left b, ite_eq_right a, ite_eq_left (by omega)]; congr 1; omega
          · rw [ite_eq_right b, ite_eq_right a, ite_eq_right (by omega)]; congr 1; omega
      · rfl
    · have zs := fun j (h : j < s.len) => isZero_bit (τ := τ) z h
      cases y : Slice.isZero t
      · rw [Bool.cond_true, Bool.cond_false]; simp only [Bool.cond_eq_ite, Nat.beq_eq]
        split
        · rename_i c; rw [cat_bit s, ite_eq_right (by omega), c]; rfl
        · rw [cat_bit, cat_bit s, zero_bit]
          show (if i < s.len then _ else (catNat τ _).testBit (i - s.len)) = _
          split
          · rw [zs _ ‹_›]
          · rfl
      · simp only [Bool.cond_true, cat_bit, zero_bit]
        show (if i < s.len + t.len then _ else (catNat τ _).testBit (i - (s.len + t.len))) = _
        by_cases a : i < s.len
        · rw [ite_eq_left (by omega), ite_eq_left a, zs _ a]
        · by_cases b : i < s.len + t.len
          · rw [ite_eq_left b, ite_eq_right a, ite_eq_left (by omega), isZero_bit y (by omega)]
          · rw [ite_eq_right b, ite_eq_right a, ite_eq_right (by omega)]; congr 1; omega

theorem width_push (s : Slice) (r : Bits) : width (push s r) ≤ s.len + width r := by
  cases r <;> simp only [push, Bool.cond_eq_ite] <;> (repeat' split) <;> simp only [width, zero] <;> omega

theorem cat_low : ∀ (l : Bits) (n : Nat), catNat τ (low l n) = catNat τ l % 2 ^ n
  | [], _ => by simp [low, catNat]
  | s :: r, n => by
    refine Nat.eq_of_testBit_eq fun i => ?_
    simp only [low, Bool.cond_eq_ite, Nat.ble_eq]
    split <;> simp only [cat_push, cat_bit, Nat.testBit_mod_two_pow, cat_low r]
    · by_cases a : i < n
      · simp [a, show i < s.len by omega]
      · simp [a, catNat]
    · by_cases a : i < s.len
      · simp [a, show i < n by omega]
      · simp only [a, ite_false]; congr 1; simp only [decide_eq_decide]; omega

theorem width_low : ∀ (l : Bits) (n : Nat), width (low l n) ≤ n
  | [], _ => by simp [low, width]
  | s :: r, n => by
    simp only [low, Bool.cond_eq_ite, Nat.ble_eq]
    split
    · exact width_push _ _
    · have := width_push s (low r (n - s.len)); have := width_low r (n - s.len); omega

theorem cat_high : ∀ (l : Bits) (n : Nat), catNat τ (high l n) = catNat τ l >>> n
  | [], _ => by simp [high, catNat]
  | s :: r, n => by
    refine Nat.eq_of_testBit_eq fun i => ?_
    simp only [high, Bool.cond_eq_ite, Nat.ble_eq]
    split <;> simp only [cat_push, cat_bit, Nat.testBit_shiftRight, cat_high r]
    · by_cases a : i < s.len - n
      · rw [ite_eq_left a, ite_eq_left (by omega), Nat.add_assoc]
      · rw [ite_eq_right a, ite_eq_right (by omega)]; congr 1; omega
    · rw [ite_eq_right (by omega)]; congr 1; omega

theorem beside_bit : ∀ (a : Bits) (n : Nat) (b : Bits), width a ≤ n → ∀ i, (catNat τ (beside a n b)).testBit i =
    if i < n then (catNat τ a).testBit i else (catNat τ b).testBit (i - n)
  | [], n, b, _, i => by rw [beside, cat_push, cat_bit, zero_bit]; simp only [catNat, zero, Nat.zero_testBit]; rfl
  | s :: r, n, b, h, i => by
    rw [width] at h
    rw [beside, cat_push, cat_bit, cat_bit, beside_bit r _ b (by omega)]
    by_cases c : i < s.len
    · simp [c, show i < n by omega]
    · by_cases d : i < n
      · simp [c, d, show i - s.len < n - s.len by omega]
      · rw [ite_eq_right c, ite_eq_right d, ite_eq_right (by omega)]; congr 1; omega

theorem lead_bit {b : Bits} {i} (h : i < lead b) : (catNat τ b).testBit i = false := by
  cases b with
  | nil => simp [catNat]
  | cons s r =>
    rw [lead] at h; cases z : Slice.isZero s <;> rw [z] at h
    · cases h
    · have h : i < s.len := h
      rw [cat_bit, ite_eq_left h, isZero_bit z h]

theorem cat_or {a b : Bits} (h : width a ≤ lead b) : catNat τ (beside a (width a) (high b (width a))) = catNat τ a ||| catNat τ b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [beside_bit _ _ _ (Nat.le_refl _), Nat.testBit_or, cat_high, Nat.testBit_shiftRight]
  split
  · rw [lead_bit (b := b) (by omega), Bool.or_false]
  · rw [Nat.testBit_lt_two_pow (cat_le (l := a) (by omega)), Bool.false_or]; congr 1; omega

theorem cat_result (a : Atom) (w : Nat) : catNat τ (result a w) = (a.eval τ).toNat % 2 ^ w := by
  rw [result, cat_push]; simp [catNat]

theorem constant_eq {b : Bits} {n} (h : constant b = some n) : catNat τ b = n := by
  unfold constant at h; split at h <;> cases h <;> simp [catNat, Atom.eval]

/-! ## Statements -/

def Runs (C : Isa.Calls) (τ : Nat → W) (o : List Atom) (S : St) (x : Out) : Prop := ∃ st, x = some (st, o) ∧ Sat C τ S.next st

variable {C : Isa.Calls} {o : List Atom} {S : St}

theorem not_runs : ¬Runs C τ o S none := fun ⟨_, h, _⟩ => nomatch h

theorem emit_runs {s k} (w : s.width = 1) (h : Runs C τ o S (emit s S k)) :
    s.Sat C τ S.next ∧ Runs C τ o { S with next := S.next + 1 } (k (.n S.next) { S with next := S.next + 1 }) := by
  obtain ⟨st, e, sat⟩ := h
  replace e := Option.map_eq_some_iff.1 e
  obtain ⟨⟨a, b⟩, e, f⟩ := e
  cases f
  exact ⟨sat.1, a, e, w ▸ sat.2⟩

theorem two_dvd {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ∣ 2 ^ b := by
  simpa using Int.natCast_dvd_natCast.2 (Nat.pow_dvd_pow 2 h)

theorem Runs.guard {c : Bool} {x} (h : Runs C τ o S (bif c then x else none)) : c = true ∧ Runs C τ o S x := by
  cases c
  · exact (not_runs h).elim
  · exact ⟨rfl, h⟩

theorem sval_mod (x : W) (w : Nat) : x.sval w % 2 ^ w = (x.toNat % 2 ^ w : Nat) := by
  have : ((x.toNat % 2 ^ w : Nat) : Int) % 2 ^ w = (x.toNat % 2 ^ w : Nat) := by
    rw [show (2 : Int) ^ w = ((2 ^ w : Nat) : Int) by simp, ← Int.natCast_emod, Nat.mod_mod]
  simp only [W.sval]; split
  · exact this
  · rw [show ((2 ^ w : Nat) : Int) = 2 ^ w by simp, Int.sub_emod_right]; exact this

theorem ofInt_mod (z : Int) {w : Nat} (h : w ≤ 64) : (((BitVec.ofInt 64 z).toNat % 2 ^ w : Nat) : Int) = z % 2 ^ w := by
  have p : (0 : Int) ≤ z % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  rw [BitVec.toNat_ofInt, Int.natCast_emod, Int.toNat_of_nonneg (by simpa using p)]
  simp only [Int.natCast_pow, Int.cast_ofNat_Int]
  exact Int.emod_emod_of_dvd _ (two_dvd h)

theorem atom_runs {l w sg k} (hw : w ≤ 64) (h : Runs C τ o S (atom l w sg S k)) :
    ∃ x n, (x.eval τ).toNat % 2 ^ w = catNat τ l % 2 ^ w ∧ Runs C τ o { S with next := n } (k x { S with next := n }) := by
  have dv : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow _ hw
  have cat : ∀ {l}, Runs C τ o S (emit (.cat l) S k) →
      ∃ x n, (x.eval τ).toNat % 2 ^ w = catNat τ l % 2 ^ w ∧ Runs C τ o { S with next := n } (k x { S with next := n }) := fun h => by
    obtain ⟨a, b⟩ := emit_runs rfl h
    exact ⟨_, _, by rw [Atom.eval, a, catEval, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ dv], b⟩
  unfold atom at h
  split at h
  · exact ⟨_, _, rfl, h⟩
  · rw [Bool.cond_eq_ite] at h; split at h
    · rename_i c; replace c := Nat.le_of_ble_eq_true (Bool.and_eq_true _ _ ▸ c : _ ∧ _).1
      refine ⟨_, _, Nat.eq_of_testBit_eq fun j => ?_, h⟩
      simp only [Nat.testBit_mod_two_pow, cat_bit]
      by_cases a : j < w
      · simp [a, Nat.lt_of_lt_of_le a c]
      · simp [a]
    · exact cat h
  · rename_i v n
    refine ⟨_, _, ?_, h⟩
    have e : (BitVec.ofNat 64 (v.toNat % 2 ^ n)).toNat % 2 ^ w = catNat τ [⟨.c v, 0, n⟩] % 2 ^ w := by
      rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ dv]; simp [catNat, Atom.eval]
    cases sg
    · exact e
    · rw [← e]; exact Int.ofNat_inj.1 (by rw [Atom.eval, Bool.cond_true, Op.eval, ofInt_mod _ hw, sval_mod])
  · exact cat h

theorem arith_runs {op w sg a b k} (h : Runs C τ o S (arith op w sg a b S k)) :
    ∃ (x y : W) (r : Bits) (n : Nat), w ≤ 64 ∧ x.toNat % 2 ^ w = catNat τ a % 2 ^ w ∧ y.toNat % 2 ^ w = catNat τ b % 2 ^ w ∧
      catNat τ r = (op.eval x y 0).toNat % 2 ^ w ∧ Runs C τ o { S with next := n } (k r { S with next := n }) := by
  rw [arith, Bool.cond_eq_ite] at h; split at h
  · rename_i c; rw [Nat.ble_eq] at c
    obtain ⟨x, n, e1, h⟩ := atom_runs c h
    obtain ⟨y, m, e2, h⟩ := atom_runs c h
    obtain ⟨s, h⟩ := emit_runs rfl h
    exact ⟨_, _, _, _, c, e1, e2, by rw [cat_result, Atom.eval, s]; rfl, h⟩
  · exact (not_runs h).elim

theorem val_signed {t : Ty} (hs : t.signed = true) {x : W} {a : Nat} (e : x.toNat % 2 ^ t.bits = a) :
    t.val a = x.sval t.bits := by
  simp only [Ty.val, W.sval, e, hs, true_and]
  split <;> split <;> first | omega | simp

theorem extend_runs {t : Ty} {a k} (hs : t.signed = true) (hw : t.bits ≤ 64) (wa : width a ≤ t.bits) (h : Runs C τ o S (extend a t.bits S k)) :
    ∃ x n, (x.eval τ).toInt = t.val (catNat τ a) ∧ Runs C τ o { S with next := n } (k x { S with next := n }) := by
  obtain ⟨x, n, e, h⟩ := atom_runs hw h
  rw [Nat.mod_eq_of_lt (cat_le wa)] at e
  rw [val_signed hs e]
  rw [Bool.cond_eq_ite] at h; split at h
  · rename_i c; rw [Nat.beq_eq] at c
    refine ⟨x, n, ?_, h⟩
    rw [c, W.sval, BitVec.toInt_eq_toNat_cond, Nat.mod_eq_of_lt (BitVec.isLt _)]
  · obtain ⟨s, h⟩ := emit_runs rfl h
    refine ⟨_, _, ?_, h⟩
    rw [Atom.eval, s, Op.eval]
    have p : 2 ^ t.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hw
    have q := Nat.mod_lt (x.eval τ).toNat (Nat.two_pow_pos t.bits)
    refine BitVec.toInt_ofInt_eq_self (by decide) ?_ ?_ <;> simp only [W.sval] <;> split <;> omega

theorem val_mod (t : Ty) (a : Nat) : t.val a % 2 ^ t.bits = (a : Int) % 2 ^ t.bits := by
  unfold Ty.val; split
  · exact Int.sub_emod_right _ _
  · rfl

theorem val_small {t : Ty} {a : Bits} (h : (!t.signed || Nat.blt (width a) t.bits) = true) : t.val (catNat τ a) = catNat τ a := by
  rw [Ty.val, ite_eq_right]
  rintro ⟨s, c⟩
  simp only [s, Bool.not_true, Bool.false_or, Nat.blt_eq] at h
  have := cat_lt (τ := τ) a
  have : 2 ^ (width a + 1) ≤ 2 ^ t.bits := Nat.pow_le_pow_right (by decide) h
  omega

theorem pat_eq {t : Ty} {z : Int} {r : Nat} (h : ((r % 2 ^ t.bits : Nat) : Int) = z % 2 ^ t.bits) : t.pat z = r % 2 ^ t.bits := by
  rw [Ty.pat, ← h, Int.toNat_natCast]

theorem toInt_mod (x : W) {w : Nat} (h : w ≤ 64) : ((x.toNat % 2 ^ w : Nat) : Int) = x.toInt % 2 ^ w := by
  rw [← ofInt_mod _ h, BitVec.ofInt_toInt]

theorem convert_runs {s t a k} (h : Runs C τ o S (convert s t a S k)) :
    ∃ r n, catNat τ r = t.pat (s.val (catNat τ a)) ∧ t.bits ≤ 64 ∧ Runs C τ o { S with next := n } (k r { S with next := n }) := by
  simp only [convert, Bool.cond_eq_ite, Bool.and_eq_true, Nat.ble_eq] at h
  split at h
  · rename_i c
    split at h
    · rename_i d
      refine ⟨_, _, ?_, c.2, h⟩
      rw [cat_low]
      by_cases e : t.bits ≤ s.bits
      · refine (pat_eq ?_).symm
        have dv : (2 : Int) ^ t.bits ∣ 2 ^ s.bits := two_dvd e
        rw [← Int.emod_emod_of_dvd (s.val _) dv, val_mod, Int.emod_emod_of_dvd _ dv]; simp
      · rw [val_small (by simpa [e] using d)]; exact (pat_eq (by simp)).symm
    · rename_i d
      obtain ⟨x, n, e, h⟩ := extend_runs (by cases hs : s.signed <;> simp_all) c.1.1 c.1.2 h
      exact ⟨_, _, by rw [cat_result, ← e]; exact (pat_eq (toInt_mod _ c.2)).symm, c.2, h⟩
  · exact (not_runs h).elim

theorem cong {w : Nat} {x : W} {a : Nat} {t : Ty} (e : x.toNat % 2 ^ w = a % 2 ^ w) (h : t.bits = w) :
    (x.toNat : Int) % 2 ^ w = t.val a % 2 ^ w := by
  subst h; rw [val_mod]; simpa using congrArg (Nat.cast : Nat → Int) e

theorem wrap64 (z : Nat) {w : Nat} (h : w ≤ 64) : ((z % 2 ^ 64 % 2 ^ w : Nat) : Int) = (z : Int) % 2 ^ w := by
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h)]; simp

theorem bitwise {f : Bool → Bool → Bool} {F : Nat → Nat → Nat} (hF : ∀ a b i, (F a b).testBit i = f (a.testBit i) (b.testBit i))
    (f0 : f false false = false) {a b : Bits} {x y : Nat} {w} (hw : w = max (width a) (width b))
    (e1 : x % 2 ^ w = catNat τ a % 2 ^ w) (e2 : y % 2 ^ w = catNat τ b % 2 ^ w) : F x y % 2 ^ w = F (catNat τ a) (catNat τ b) := by
  rw [Nat.mod_eq_of_lt (cat_le (by omega))] at e1 e2
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [← e1, ← e2]; simp only [hF, Nat.testBit_mod_two_pow]
  by_cases c : i < w <;> simp [c, f0]

theorem binary_runs {op t a b k r} (ev : NistP.Edge.Op.eval op t (catNat τ a) (catNat τ b) = some r) (h : Runs C τ o S (binary op t a b S k)) :
    compares op = false ∧ ∃ l n, catNat τ l = r ∧ Runs C τ o { S with next := n } (k l { S with next := n }) := by
  obtain ⟨c, h⟩ := Runs.guard h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at c
  have fit : ∀ z, t.fit z = some (t.pat z) := fun z => by simp [Ty.fit, c.2]
  have mul : ∀ {b' z}, Runs C τ o S (arith .mul t.bits true a b' S k) ∨ Runs C τ o S (arith .mul t.bits false a b' S k) →
      (catNat τ b' : Int) % 2 ^ t.bits = z % 2 ^ t.bits →
      ∃ l n, catNat τ l = t.pat (t.val (catNat τ a) * z) ∧ Runs C τ o { S with next := n } (k l { S with next := n }) := fun h hz => by
    obtain ⟨x, y, l, n, hw, e1, e2, e, h⟩ := h.elim arith_runs arith_runs
    refine ⟨l, n, e.trans (pat_eq ?_).symm, h⟩
    have e2 : (y.toNat : Int) % 2 ^ t.bits = _ := (by simpa using congrArg (Nat.cast : Nat → Int) e2 : _ = (catNat τ _ : Int) % 2 ^ t.bits).trans hz
    rw [Op.eval, BitVec.toNat_mul, wrap64 _ hw, Int.natCast_mul, Int.mul_emod, cong e1 rfl, e2, ← Int.mul_emod]
  cases op <;> simp only [NistP.Edge.Op.eval, fit, Option.some.injEq] at ev h <;> try exact (not_runs h).elim
  all_goals refine ⟨rfl, ?_⟩
  case add =>
    obtain ⟨x, y, l, n, hw, e1, e2, e, h⟩ := arith_runs h
    refine ⟨l, n, e.trans (ev ▸ (pat_eq ?_).symm), h⟩
    rw [Op.eval, BitVec.toNat_add, wrap64 _ hw, Int.natCast_add, Int.add_emod, cong e1 rfl, cong e2 rfl, ← Int.add_emod]
  case sub =>
    obtain ⟨x, y, l, n, hw, e1, e2, e, h⟩ := arith_runs h
    refine ⟨l, n, e.trans (ev ▸ (pat_eq ?_).symm), h⟩
    have dv : (2 : Int) ^ t.bits ∣ 2 ^ 64 := two_dvd hw
    rw [Op.eval, toInt_mod _ hw, BitVec.toInt_sub, ← Int.emod_emod_of_dvd _ dv, show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl,
      Int.bmod_emod, Int.emod_emod_of_dvd _ (show (2 : Int) ^ t.bits ∣ ((2 ^ 64 : Nat) : Int) from dv), Int.sub_emod, ← toInt_mod _ hw, ← toInt_mod _ hw, e1, e2, Int.sub_emod (t.val _), val_mod, val_mod]
    simp
  case mul => exact ev ▸ mul (by cases hs : t.signed <;> simp_all) (val_mod _ _).symm
  case xor =>
    obtain ⟨x, y, l, n, hw, e1, e2, e, h⟩ := arith_runs h
    exact ⟨l, n, by rw [e, Op.eval, BitVec.toNat_xor, ← ev]; exact bitwise Nat.testBit_xor rfl rfl e1 e2, h⟩
  case and =>
    split at h
    · rename_i n m
      simp only [mask, Option.bind_eq_some_iff, Bool.cond_eq_ite, Nat.beq_eq] at m
      obtain ⟨v, cv, m⟩ := m
      split at m <;> cases m
      rename_i p
      obtain ⟨g, h⟩ := h.guard
      obtain ⟨x, n, e, h⟩ := atom_runs (Nat.le_of_ble_eq_true g) h
      refine ⟨_, n, ?_, h⟩
      rw [cat_result, e, cat_low, Nat.mod_mod, ← ev, constant_eq cv, ← Nat.and_two_pow_sub_one_eq_mod, p]; rfl
    · obtain ⟨x, y, l, n, hw, e1, e2, e, h⟩ := arith_runs h
      exact ⟨l, n, by rw [e, Op.eval, BitVec.toNat_and, ← ev]; exact bitwise Nat.testBit_and rfl rfl e1 e2, h⟩
  case or =>
    simp only [Bool.cond_eq_ite, Nat.ble_eq, decide_eq_true_eq] at h
    split at h
    · exact ⟨_, _, ev ▸ cat_or ‹_›, h⟩
    split at h
    · exact ⟨_, _, by rw [cat_or ‹_›, Nat.or_comm, ev], h⟩
    split at h
    · rename_i e; exact ⟨_, _, by rw [← ev, ← e, Nat.or_self], h⟩
    · obtain ⟨x, y, l, n, hw, e1, e2, e, h⟩ := arith_runs h
      exact ⟨l, n, by rw [e, Op.eval, BitVec.toNat_or, ← ev]; exact bitwise Nat.testBit_or rfl rfl e1 e2, h⟩
  case shl =>
    split at h
    case h_2 => exact (not_runs h).elim
    rename_i n cb
    rw [constant_eq cb] at ev
    split at ev <;> cases ev
    rename_i d
    obtain ⟨-, h⟩ := Runs.guard h
    cases hs : t.signed <;> rw [hs] at h
    · refine ⟨_, _, ?_, h⟩
      rw [cat_low, cat_push, val_small (by simp [hs])]
      exact (pat_eq (by simp [catNat, zero, Atom.eval, Int.mul_comm])).symm
    · refine mul (.inl h) ?_
      rw [cat_result, Atom.eval, BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]; simp
  case shr =>
    split at h
    case h_2 => exact (not_runs h).elim
    rename_i n cb
    rw [constant_eq cb] at ev
    split at ev <;> cases ev
    obtain ⟨d, h⟩ := Runs.guard h
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at d
    rw [Bool.cond_eq_ite] at h; split at h
    · rename_i e
      refine ⟨_, _, ?_, h⟩
      have lt : catNat τ a >>> n < 2 ^ t.bits := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (cat_le d.2)
      rw [cat_high, val_small e, ← Nat.mod_eq_of_lt lt]
      exact (pat_eq (by simp)).symm
    · obtain ⟨x, m, e, h⟩ := extend_runs (by cases hs : t.signed <;> simp_all) c.1.1 d.2 h
      obtain ⟨s, h⟩ := emit_runs rfl h
      refine ⟨_, _, ?_, h⟩
      rw [cat_result, Atom.eval, s, ← e]
      refine (pat_eq ?_).symm
      rw [toInt_mod _ c.1.1, Op.eval, BitVec.toInt_sshiftRight, Atom.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.min_eq_left (by omega)]

end PQ.Port
