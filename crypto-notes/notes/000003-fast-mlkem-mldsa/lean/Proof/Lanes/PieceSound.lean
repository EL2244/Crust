import Proof.Lanes.Piece
import Proof.Lanes.FormSound
/-! # Soundness of the piecewise comparison -/
namespace PQ.Lanes
open Isa

theorem force_eq {α : Type} (a : Int) (k : Int → α) : force a k = k a := by
  unfold force; split <;> rfl

theorem push_eq {α : Type} (n : Nat) (v : α) (env : Nat → α) (i : Nat) : push n v env i = if i = n then v else env i := by
  unfold push
  by_cases h : i = n
  · subst h; simp
  · rw [ite_eq_right h]
    cases e : Nat.beq i n
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem nbeq_false {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

theorem izero_false' {a : Int} : izero a = false ↔ a ≠ 0 := by rw [← Bool.not_eq_true, izero_iff]

/-! ## Small programs -/

theorem RStep.of_eval (ν : Nat → Int) (s : Step) : (RStep.of s).eval ν = s.eval ν := by
  cases s <;> simp only [RStep.of, RStep.eval, ROp.eval, Opd.eval, Step.eval, Nat.beq, Bool.cond_true, ternI]
  case lt a b =>
    cases h : ile (b.eval ν) (a.eval ν)
    · rw [ite_eq_left (ile_false.1 h)]; rfl
    · rw [ite_eq_right (by have := ile_iff.1 h; omega)]; rfl
  case ite c a b =>
    cases h : izero (c.eval ν)
    · rw [ite_eq_right (izero_false'.1 h)]; rfl
    · rw [ite_eq_left (izero_iff.1 h)]; rfl
  case pick a t =>
    unfold pickI
    cases h : ineg (a.eval ν)
    · rw [ite_eq_right (by have := ineg_false.1 h; omega)]; rfl
    · rw [ite_eq_left (ineg_iff.1 h)]; rfl
  case shr a b => rw [p2_eq]

theorem rrun_small : ∀ (g : List Step) (vs : List Int) (ν : Nat → Int), (∀ i, ν i = vs.getD i 0) →
    rrun (g.map RStep.of) vs.length ν (vs.getLastD 0) = (runSteps vs g).getLastD 0
  | [], _, _, _ => rfl
  | s :: r, vs, ν, h => by
    have e : ν = fun i => vs.getD i 0 := funext h
    have := rrun_small r (vs ++ [s.eval ν]) (push vs.length (s.eval ν) ν) fun i => by
      rw [push_eq, h i]
      simp only [List.getD_eq_getElem?_getD]
      split
      · subst i; simp
      · rcases Nat.lt_or_ge i vs.length with c | c
        · rw [List.getElem?_append_left c]
        · rw [List.getElem?_eq_none c, List.getElem?_eq_none (by simp; omega)]
    simp only [List.map_cons, rrun, force_eq, RStep.of_eval, runSteps]
    rw [← e, ← this]
    simp

theorem argsOf_eq {α : Type} (z : α) (env : Lin × Nat → α) : ∀ (args : List (Lin × Nat)) (j i : Nat),
    argsOf z env args j i = if j ≤ i then (args.map env).getD (i - j) z else z
  | [], _, _ => by simp [argsOf]
  | a :: r, j, i => by
    rw [argsOf, push_eq, argsOf_eq z env r]
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right h]
      by_cases c : j ≤ i
      · rw [ite_eq_left (by omega), ite_eq_left c, show i - j = i - j.succ + 1 by omega]; rfl
      · rw [ite_eq_right (by omega), ite_eq_right c]

theorem rrun_args {g : List Step} (hg : g.isEmpty = false) (ν : Lin × Nat → Int) (args : List (Lin × Nat)) :
    rrun (g.map RStep.of) args.length (argsOf 0 ν args 0) 0 = Small.eval g (args.map ν) := by
  have := rrun_small g (args.map ν) (argsOf 0 ν args 0) fun i => by rw [argsOf_eq]; simp
  rw [List.length_map] at this
  rw [Small.eval, ← this]
  cases g with
  | nil => cases hg
  | cons s r => rfl

/-! ## Values on a piece -/

structure AV.Is (α : Nat → Int) (a : AV) (V : Int) : Prop where
  lo : a.lo ≤ V
  hi : V ≤ a.hi
  ex : a.ex = true → a.ts.Ok α ∧ V = a.c + a.ts.sum α

theorem Ts.allDvd_sum {α} (d : Int) : ∀ {a : Ts}, a.allDvd d = true → a.sum α = d * (a.divAll d).sum α
  | .nil, _ => by simp [Ts.sum, Ts.divAll]
  | .cons c k lo hi r, h => by
    simp only [Ts.allDvd, Bool.and_eq_true, izero_iff] at h
    have e := Int.mul_ediv_add_emod c d
    rw [h.1, add_zero] at e
    simp only [Ts.sum, Ts.divAll, Ts.allDvd_sum d h.2]
    rw [mul_add, ← mul_assoc, e]

theorem Ts.divAll_ok {α} (d : Int) : ∀ {a : Ts}, a.Ok α → (a.divAll d).Ok α
  | .nil, _ => trivial
  | .cons .., h => ⟨h.1, Ts.divAll_ok d h.2⟩

namespace AV
variable {α : Nat → Int} {a b c : AV} {A B C : Int}

theorem const_is (c : Int) : (const c).Is α c := ⟨le_refl _, le_refl _, fun _ => ⟨trivial, by simp [const, Ts.sum]⟩⟩

theorem aff_is {c : Int} {ts : Ts} (h : ts.Ok α) : (aff c ts).Is α (c + ts.sum α) :=
  ⟨by have := Ts.least_le h; simp only [aff]; omega, by have := Ts.le_most h; simp only [aff]; omega, fun _ => ⟨h, rfl⟩⟩

theorem box_is {lo hi V : Int} (h1 : lo ≤ V) (h2 : V ≤ hi) : (box lo hi).Is α V := by
  unfold box
  cases e : ieq lo hi
  · exact ⟨h1, h2, fun h => nomatch h⟩
  · have := ieq_iff.1 e
    rw [show V = lo by omega]; exact const_is lo

theorem Is.const (h : a.Is α A) (e : a.isConst = true) : A = a.lo := by
  have := ieq_iff.1 e; have := h.lo; have := h.hi; omega

theorem Is.add (ha : a.Is α A) (hb : b.Is α B) : (a.add b).Is α (A + B) :=
  ⟨add_le_add ha.lo hb.lo, add_le_add ha.hi hb.hi, fun e => by
    simp only [AV.add, Bool.and_eq_true] at e
    obtain ⟨o1, e1⟩ := ha.ex e.1
    obtain ⟨o2, e2⟩ := hb.ex e.2
    exact ⟨Ts.add_ok o1 o2, by simp only [AV.add, Ts.add_sum]; omega⟩⟩

theorem Is.scale (m : Int) (ha : a.Is α A) : (a.scale m).Is α (m * A) := by
  have ex : a.ex = true → (a.ts.scale m).Ok α ∧ m * A = m * a.c + (a.ts.scale m).sum α := fun e => by
    obtain ⟨o, e1⟩ := ha.ex e
    exact ⟨Ts.scale_ok m o, by rw [Ts.scale_sum, e1, mul_add]⟩
  unfold AV.scale
  cases e : ineg m
  · have := ineg_false.1 e
    exact ⟨mul_le_mul_of_nonneg_left ha.lo this, mul_le_mul_of_nonneg_left ha.hi this, ex⟩
  · have := (ineg_iff.1 e).le
    exact ⟨mul_le_mul_of_nonpos_left ha.hi this, mul_le_mul_of_nonpos_left ha.lo this, ex⟩

theorem Is.plus (ha : a.Is α A) (c : Int) : (a.plus c).Is α (A + c) :=
  ⟨by have := ha.lo; simp only [AV.plus]; omega, by have := ha.hi; simp only [AV.plus]; omega, fun e => by
    obtain ⟨o, e1⟩ := ha.ex e
    exact ⟨o, by simp only [AV.plus]; omega⟩⟩

theorem Is.tight (ha : a.Is α A) : a.tight.Is α A := by
  unfold AV.tight
  cases e : a.ex
  · exact ha
  · obtain ⟨o, e1⟩ := ha.ex e
    have := Ts.least_le o; have := Ts.le_most o; have := ha.lo; have := ha.hi
    exact ⟨by simp only [Bool.cond_true, imax_eq]; omega, by simp only [Bool.cond_true, imin_eq]; omega, fun _ => ⟨o, e1⟩⟩

theorem Is.named (ha : a.Is α A) {k : Nat} (hk : α k = A) : (a.named k).Is α A := by
  unfold AV.named
  cases a.ex
  · exact ⟨ha.lo, ha.hi, fun _ => ⟨⟨hk ▸ ⟨ha.lo, ha.hi⟩, trivial⟩, by simp [Ts.sum, hk]⟩⟩
  · exact ha

theorem Is.quot (ha : a.Is α A) {d : Int} (hd : 0 < d) : a.lo / d ≤ A / d ∧ A / d ≤ a.hi / d :=
  ⟨Int.ediv_le_ediv hd ha.lo, Int.ediv_le_ediv hd ha.hi⟩

theorem Is.div (ha : a.Is α A) {d : Int} (hd : 0 < d) : (a.div d).Is α (A / d) := by
  have q := ha.quot hd
  unfold AV.div
  cases e : ieq (a.lo / d) (a.hi / d)
  · cases f : a.ex && izero (a.c % d) && a.ts.allDvd d
    · exact box_is q.1 q.2
    · simp only [Bool.and_eq_true, izero_iff] at f
      obtain ⟨o, e1⟩ := ha.ex f.1.1
      have c := Int.mul_ediv_add_emod a.c d
      rw [f.1.2, add_zero] at c
      have : A / d = a.c / d + (a.ts.divAll d).sum α := by
        rw [e1, Ts.allDvd_sum d f.2]
        conv_lhs => rw [← c, ← mul_add]
        exact Int.mul_ediv_cancel_left _ hd.ne'
      rw [this]; exact aff_is (Ts.divAll_ok d o)
  · have := ieq_iff.1 e
    rw [show A / d = a.lo / d by omega]; exact const_is _

theorem Is.shift (ha : a.Is α A) {d : Int} (hd : 0 < d) (e : ieq (a.lo / d) (a.hi / d) = true) :
    (a.plus (-(a.lo / d * d))).Is α (A % d) := by
  have q := ha.quot hd
  have := ieq_iff.1 e
  have h := ha.plus (-(a.lo / d * d))
  rwa [show a.lo / d = A / d by omega, ← sub_eq_add_neg, mul_comm, ← Int.emod_def, mul_comm,
    show A / d = a.lo / d by omega] at h

theorem period {d : Int} (hd : 0 < d) (V : Int) : (box 0 (d - 1)).Is α (V % d) :=
  box_is (Int.emod_nonneg _ hd.ne') (by have := Int.emod_lt_of_pos V hd; omega)

theorem Is.mod (ha : a.Is α A) {d : Int} (hd : 0 < d) : (a.mod d).Is α (A % d) := by
  unfold AV.mod
  cases e : ieq (a.lo / d) (a.hi / d)
  · exact period hd A
  · exact ha.shift hd e

theorem Is.wrapU (ha : a.Is α A) (len : Nat) : (a.wrapU len).Is α (A % p2 len) := by
  unfold AV.wrapU
  cases e : ieq (a.lo / p2 len) (a.hi / p2 len)
  · cases f : a.ex
    · exact period (p2_pos len) A
    · obtain ⟨o, e1⟩ := ha.ex f
      have h := (aff_is (c := a.c) (Ts.low_ok len o)).mod (p2_pos len)
      have : A % p2 len = (a.c + (a.ts.low len).sum α) % p2 len := by
        rw [e1, Ts.high_low len, ← p2_eq, show a.c + (p2 len * (a.ts.high len).sum α + (a.ts.low len).sum α) =
          a.c + (a.ts.low len).sum α + p2 len * (a.ts.high len).sum α by ring, Int.add_mul_emod_self_left]
      rw [this]; exact h
  · exact ha.shift (p2_pos len) e

theorem Is.rest (ha : a.Is α A) {d : Int} (hd : 0 < d) (hb : b.Is α (A % d)) {k : Nat} (hk : α k = A / d) :
    (a.rest b d k).Is α (A % d) := by
  unfold AV.rest
  cases e : b.ex || !a.ex
  · simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at e
    obtain ⟨o, e1⟩ := ha.ex e.2
    refine ⟨hb.lo, hb.hi, fun _ => ⟨Ts.add_ok o ⟨hk ▸ ha.quot hd, trivial⟩, ?_⟩⟩
    simp only [Bool.cond_false, Ts.add_sum, Ts.sum, hk]
    rw [Int.emod_def, ← add_assoc, ← e1]; ring
  · exact hb

theorem Is.wrap (ha : a.Is α A) (len : Nat) (sg : Bool) {k : Nat} (hk : α k = (bif sg then A + p2 (len - 1) else A) / p2 len) :
    (a.wrap len sg k).Is α (PQ.Lanes.wrap A len sg) := by
  cases sg
  · exact ha.rest (p2_pos len) (ha.wrapU len) hk
  · have b := ha.plus (p2 (len - 1))
    have := (b.rest (p2_pos len) (b.wrapU len) hk).plus (-p2 (len - 1))
    rwa [← sub_eq_add_neg] at this

theorem Is.lt (ha : a.Is α A) (hb : b.Is α B) : (a.lt b).Is α (bif ile B A then 0 else 1) := by
  have d := (ha.add (hb.scale (-1))).tight
  have l := d.lo
  have h := d.hi
  unfold AV.lt
  dsimp only
  cases e : ineg (a.add (b.scale (-1))).tight.hi
  · cases f : ineg (a.add (b.scale (-1))).tight.lo
    · have := ineg_false.1 f
      rw [ile_iff.2 (show B ≤ A by omega)]; exact const_is 0
    · cases ile B A <;> exact box_is (lo := 0) (hi := 1) (by decide) (by decide)
  · have := ineg_iff.1 e
    rw [ile_false.2 (show A < B by omega)]; exact const_is 1

theorem Is.nonzero (ha : a.Is α A) (e : (ile 1 a.lo || ineg a.hi) = true) : izero A = false := by
  have := ha.lo; have := ha.hi
  simp only [Bool.or_eq_true, ile_iff, ineg_iff] at e
  exact izero_false'.2 (by omega)

theorem Is.zero (ha : a.Is α A) (e : (ile 1 a.lo || ineg a.hi) = false) (f : a.isConst = true) : izero A = true := by
  have := ha.const f; have := ieq_iff.1 f
  simp only [Bool.or_eq_false_iff, ile_false, ineg_false] at e
  exact izero_iff.2 (by omega)

theorem Is.eqz (ha : a.Is α A) : a.eqz.Is α (bif izero A then 1 else 0) := by
  unfold AV.eqz
  cases e : ile 1 a.lo || ineg a.hi
  · cases f : a.isConst
    · cases izero A <;> exact box_is (lo := 0) (hi := 1) (by decide) (by decide)
    · rw [ha.zero e f]; exact const_is 1
  · rw [ha.nonzero e]; exact const_is 0

theorem Is.ite (hc : c.Is α C) (ha : a.Is α A) (hb : b.Is α B) : (c.ite a b).Is α (bif izero C then B else A) := by
  unfold AV.ite
  cases e : ile 1 c.lo || ineg c.hi
  · cases f : c.isConst
    · have := ha.lo; have := ha.hi; have := hb.lo; have := hb.hi
      cases izero C <;> refine box_is ?_ ?_ <;> simp only [imin_eq, imax_eq, Bool.cond_false, Bool.cond_true] <;> omega
    · rw [hc.zero e f]; exact hb
  · rw [hc.nonzero e]; exact ha

theorem corners {l h l' h' x y : Int} (h1 : l ≤ x) (h2 : x ≤ h) (h3 : l' ≤ y) (h4 : y ≤ h') :
    min (min (l * l') (l * h')) (min (h * l') (h * h')) ≤ x * y ∧ x * y ≤ max (max (l * l') (l * h')) (max (h * l') (h * h')) := by
  have one : ∀ z : Int, min (z * l') (z * h') ≤ z * y ∧ z * y ≤ max (z * l') (z * h') := fun z => by
    rcases le_total 0 z with p | p
    · have := mul_le_mul_of_nonneg_left h3 p; have := mul_le_mul_of_nonneg_left h4 p; omega
    · have := mul_le_mul_of_nonpos_left h3 p; have := mul_le_mul_of_nonpos_left h4 p; omega
  have a := one l
  have b := one h
  rcases le_total 0 y with p | p
  · have := mul_le_mul_of_nonneg_right h1 p; have := mul_le_mul_of_nonneg_right h2 p; omega
  · have := mul_le_mul_of_nonpos_right h1 p; have := mul_le_mul_of_nonpos_right h2 p; omega

theorem Is.mul (ha : a.Is α A) (hb : b.Is α B) : (a.mul b).Is α (A * B) := by
  unfold AV.mul
  cases e : a.isConst
  · cases f : b.isConst
    · have := corners ha.lo ha.hi hb.lo hb.hi
      refine box_is ?_ ?_ <;> simp only [imin_eq, imax_eq]
      · exact this.1
      · exact this.2
    · rw [hb.const f, mul_comm A]; exact ha.scale _
  · rw [ha.const e]; exact hb.scale _

end AV

/-! ## Bits -/

theorem tern_lsb (imm : Nat) (x y z : W) {i : Nat} (hi : i < 64) :
    ((Op.tern imm).eval x y z).getLsbD i =
      imm.testBit (4 * (x.getLsbD i).toNat + 2 * (y.getLsbD i).toNat + (z.getLsbD i).toNat) := by
  have t : ∀ k (m : W), (ternBit imm k m).getLsbD i = (imm.testBit k && m.getLsbD i) := fun k m => by
    unfold ternBit; cases imm.testBit k <;> simp
  simp only [Op.eval, BitVec.getLsbD_or, t, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> simp

theorem ofInt_low (A : Int) {len : Nat} (h : len ≤ 64) : (((BitVec.ofInt 64 A).toNat % 2 ^ len : Nat) : Int) = A % p2 len := by
  rw [BitVec.toNat_ofInt, p2_eq]
  have p : (0 : Int) ≤ A % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg _ (by decide)
  push_cast
  rw [Int.toNat_of_nonneg (by simpa using p)]
  exact Int.emod_emod_of_dvd _ (by rw [show (18446744073709551616 : Int) = 2 ^ 64 by norm_num]; exact pow_dvd_pow 2 h)

theorem low_ext {x y : W} {len : Nat} (h : ∀ i, i < len → x.getLsbD i = y.getLsbD i) : x.toNat % 2 ^ len = y.toNat % 2 ^ len := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases c : i < len
  · simp only [c, decide_true, Bool.true_and]; exact h i c
  · simp [c]

theorem low_bit {x : W} {len i : Nat} (c : i < len) : x.getLsbD i = (x.toNat % 2 ^ len).testBit i := by
  rw [Nat.testBit_mod_two_pow]; simp only [c, decide_true, Bool.true_and]; rfl

namespace AV
variable {α : Nat → Int} {a b c : AV} {A B C : Int}

theorem Is.kinds (ha : a.Is α A) {len i : Nat} (hl : len ≤ 64) (hi : i < len) : (BitVec.ofInt 64 A).getLsbD i ∈ a.kinds len := by
  have both : ∀ x : Bool, x ∈ [false, true] := by decide
  have low := ofInt_low A hl
  unfold AV.kinds
  cases e : a.isConst
  · exact both _
  · rw [← ha.const e]
    cases f : izero (A % p2 len)
    · cases g : izero ((A + 1) % p2 len)
      · exact both _
      · have g := izero_iff.1 g
        have p := p2_pos len
        have : A % p2 len = p2 len - 1 := by
          obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero g
          rw [show A = p2 len - 1 + p2 len * (k - 1) by rw [mul_sub, ← hk]; ring, Int.add_mul_emod_self_left]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        have n : (BitVec.ofInt 64 A).toNat % 2 ^ len = 2 ^ len - 1 := by
          have q : 0 < 2 ^ len := Nat.two_pow_pos len
          rw [this, p2_eq] at low
          have : ((2 ^ len : Nat) : Int) = 2 ^ len := by push_cast; rfl
          omega
        rw [low_bit hi, n, Nat.testBit_two_pow_sub_one]; simp [hi]
    · rw [izero_iff.1 f] at low
      rw [low_bit hi, show (BitVec.ofInt 64 A).toNat % 2 ^ len = 0 by omega]; simp

theorem passes_low {imm len f} (ha : a.Is α A) (hb : b.Is α B) (hc : c.Is α C) (hl : len ≤ 64)
    (h : passes imm (a.kinds len) (b.kinds len) (c.kinds len) f = true) (y : W)
    (hy : ∀ i, y.getLsbD i = f ((BitVec.ofInt 64 A).getLsbD i) ((BitVec.ofInt 64 B).getLsbD i) ((BitVec.ofInt 64 C).getLsbD i)) :
    ternI imm len A B C = (y.toNat % 2 ^ len : Nat) := by
  unfold ternI
  congr 1
  refine low_ext fun i hi => ?_
  simp only [passes, List.all_eq_true, beq_iff_eq] at h
  rw [tern_lsb _ _ _ _ (by omega), hy]
  exact h _ (ha.kinds hl hi) _ (hb.kinds hl hi) _ (hc.kinds hl hi)

theorem ternI_box (imm len : Nat) (A B C : Int) : (box 0 (p2 len - 1)).Is α (ternI imm len A B C) := by
  refine box_is (Int.natCast_nonneg _) ?_
  have := Nat.mod_lt ((Op.tern imm).eval (.ofInt 64 A) (.ofInt 64 B) (.ofInt 64 C)).toNat (Nat.two_pow_pos len)
  have e : ((2 ^ len : Nat) : Int) = 2 ^ len := by push_cast; rfl
  unfold ternI; rw [p2_eq]; omega

theorem Is.bit (imm len : Nat) (ha : a.Is α A) (hb : b.Is α B) (hc : c.Is α C) :
    (AV.bit imm len a b c).Is α (ternI imm len A B C) := by
  unfold AV.bit
  cases e : a.isConst && b.isConst && c.isConst
  · dsimp only [Bool.cond_false]
    cases l : Nat.ble len 64
    · exact ternI_box ..
    · have hl := Nat.le_of_ble_eq_true l
      cases p1 : passes imm (a.kinds len) (b.kinds len) (c.kinds len) fun x _ _ => x
      · cases p2' : passes imm (a.kinds len) (b.kinds len) (c.kinds len) fun _ y _ => y
        · cases p3 : passes imm (a.kinds len) (b.kinds len) (c.kinds len) fun _ _ z => z
          · cases p4 : passes imm (a.kinds len) (b.kinds len) (c.kinds len) fun _ _ _ => false
            · exact ternI_box ..
            · rw [passes_low ha hb hc hl p4 0 (by simp)]; simpa using const_is 0
          · rw [passes_low ha hb hc hl p3 _ fun _ => rfl, ofInt_low _ hl]; exact hc.wrapU len
        · rw [passes_low ha hb hc hl p2' _ fun _ => rfl, ofInt_low _ hl]; exact hb.wrapU len
      · rw [passes_low ha hb hc hl p1 _ fun _ => rfl, ofInt_low _ hl]; exact ha.wrapU len
  · simp only [Bool.and_eq_true] at e
    rw [ha.const e.1.1, hb.const e.1.2, hc.const e.2]; exact const_is _

theorem getD_le_max : ∀ (t : List Nat) (i : Nat), t.getD i 0 ≤ t.foldr Nat.max 0
  | [], _ => by simp
  | x :: r, 0 => Nat.le_max_left ..
  | x :: r, i + 1 => Nat.le_trans (getD_le_max r i) (Nat.le_max_right ..)

theorem Is.pick (ha : a.Is α A) (t : List Nat) : (a.pick t).Is α (pickI t A) := by
  unfold AV.pick
  cases e : a.isConst
  · have := getD_le_max t A.toNat
    unfold pickI
    cases ineg A <;> refine box_is ?_ ?_ <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
  · rw [ha.const e]; exact const_is _

theorem Is.shr (ha : a.Is α A) (hb : b.Is α B) : (a.shr b).Is α (A / p2 B.toNat) := by
  unfold AV.shr
  cases e : b.isConst
  · have := ha.lo; have := ha.hi
    have p := p2_pos B.toNat
    generalize p2 B.toNat = d at p
    rcases le_total 0 A with s | s
    · have := Int.ediv_nonneg s p.le
      have := Int.ediv_le_self d s
      refine box_is ?_ ?_ <;> simp only [imin_eq, imax_eq] <;> omega
    · have : A / d ≤ 0 := Int.ediv_nonpos_of_nonpos_of_neg s p
      have : A ≤ A / d := Int.le_ediv_of_mul_le p (by nlinarith)
      refine box_is ?_ ?_ <;> simp only [imin_eq, imax_eq] <;> omega
  · rw [hb.const e]; exact ha.div (p2_pos _)

end AV

/-! ## Programs on a piece -/

section
variable {α ν : Nat → Int} {env : Nat → AV}

theorem termsA_is (h : ∀ i, (env i).Is α (ν i)) (c : Int) : ∀ l, (termsA env c l).Is α (c + sumTerms ν l)
  | [] => by simpa [sumTerms, termsA] using AV.const_is c
  | t :: r => by
    have := ((h t.2).scale t.1).add (termsA_is h c r)
    rwa [show t.1 * ν t.2 + (c + sumTerms ν r) = c + sumTerms ν (t :: r) by rw [sumTerms]; ring] at this

theorem Opd.abs_is (h : ∀ i, (env i).Is α (ν i)) (o : Opd) : (o.abs env).Is α (o.eval ν) := by
  have := (termsA_is h o.a.c o.a.terms).tight
  unfold Opd.abs Opd.eval
  cases Nat.beq o.s 0
  · exact this.div (p2_pos _)
  · exact this

theorem ROp.abs_is (h : ∀ i, (env i).Is α (ν i)) {o : ROp} {a : AV} (e : o.abs env = some a) : a.Is α (o.eval ν) := by
  have k := Opd.abs_is h
  cases o <;> simp only [ROp.abs] at e
  case div x d | mod x d =>
    cases z : Nat.beq d 0 <;> rw [z] at e <;> cases e
    have : (0 : Int) < d := by have := nbeq_false.1 z; omega
    first | exact (k x).div this | exact (k x).mod this
  all_goals cases e
  · exact k _
  · exact (k _).lt (k _)
  · exact (k _).eqz
  · exact (k _).ite (k _) (k _)
  · exact (k _).mul (k _)
  · exact AV.Is.bit _ _ (k _) (k _) (k _)
  · exact (k _).pick _
  · exact (k _).shr (k _)

def RStep.quot (ν : Nat → Int) (s : RStep) : Int :=
  bif Nat.beq s.len 0 then (match s.op with | .mod x d => x.eval ν / d | _ => 0)
  else (bif s.sg then s.op.eval ν + p2 (s.len - 1) else s.op.eval ν) / p2 s.len

theorem RStep.abs_is (h : ∀ i, (env i).Is α (ν i)) {s : RStep} {k : Nat} {a : AV} (h0 : α k = s.eval ν)
    (h1 : α (k + 1) = s.quot ν) (e : s.abs env k = some a) : a.Is α (s.eval ν) := by
  unfold RStep.abs at e
  split at e
  · cases e
  · rename_i b eb
    have hb := ROp.abs_is h eb
    unfold RStep.eval RStep.quot at *
    cases z : Nat.beq s.len 0 <;> rw [z] at e h0 h1
    · cases e; exact (hb.wrap _ _ h1).named h0
    · dsimp only [Bool.cond_true] at e h0 h1 ⊢
      split at e <;> cases e
      · rename_i x d eo
        rw [eo] at hb h0 h1 eb ⊢
        have : (0 : Int) < d := by
          simp only [ROp.abs] at eb
          cases y : Nat.beq d 0 <;> rw [y] at eb
          · have := nbeq_false.1 y; omega
          · cases eb
        exact ((Opd.abs_is h x).rest this hb h1).named h0
      · exact hb.named h0

/-- `α` has the values and quotients of the run from name `k` on. -/
def Names (α : Nat → Int) : List RStep → Nat → Nat → (Nat → Int) → Prop
  | [], _, _, _ => True
  | s :: r, n, k, ν => α k = s.eval ν ∧ α (k + 1) = s.quot ν ∧ Names α r (n + 1) (k + 2) (push n (s.eval ν) ν)

theorem Names.exists : ∀ (l : List RStep) (n k : Nat) (ν β : Nat → Int), ∃ α, (∀ i, i < k → α i = β i) ∧ Names α l n k ν
  | [], _, _, _, β => ⟨β, fun _ _ => rfl, trivial⟩
  | s :: r, n, k, ν, β => by
    obtain ⟨α, h1, h2⟩ := Names.exists r (n + 1) (k + 2) (push n (s.eval ν) ν) (push k (s.eval ν) (push (k + 1) (s.quot ν) β))
    refine ⟨α, fun i hi => ?_, ?_, ?_, h2⟩
    · rw [h1 i (by omega), push_eq, push_eq, ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [h1 k (by omega), push_eq, ite_eq_left rfl]
    · rw [h1 _ (by omega), push_eq, push_eq, ite_eq_right (by omega), ite_eq_left rfl]

theorem Names.congr {β : Nat → Int} : ∀ {l : List RStep} {n k : Nat} {ν : Nat → Int}, Names α l n k ν →
    (∀ i, i < k + 2 * l.length → β i = α i) → Names β l n k ν
  | [], _, _, _, _, _ => trivial
  | _ :: _, _, _, _, h, e => by
    simp only [List.length_cons] at e
    exact ⟨(e _ (by omega)).trans h.1, (e _ (by omega)).trans h.2.1, h.2.2.congr fun i hi => e i (by omega)⟩

theorem arun_is : ∀ (l : List RStep) (n k : Nat) {ν : Nat → Int} {env : Nat → AV} {last r : AV} {V : Int},
    Names α l n k ν → (∀ i, (env i).Is α (ν i)) → last.Is α V → arun l n k env last = some r → r.Is α (rrun l n ν V)
  | [], _, _, _, _, _, _, _, _, _, hl, e => by cases e; exact hl
  | s :: l, n, k, ν, env, last, r, V, N, h, _, e => by
    rw [arun] at e
    split at e
    · rename_i a ea
      have hv := RStep.abs_is h N.1 N.2.1 ea
      rw [rrun, force_eq]
      refine arun_is l _ _ N.2.2 (fun i => ?_) hv e
      rw [push_eq, push_eq]; split
      · exact hv
      · exact h i
    · cases e

theorem leaves_is : ∀ (b : Box) (j : Nat), InBox ν j b → (∀ i, j + b.length ≤ i → ν i = 0) → (∀ i, i < j + b.length → α i = ν i) →
    ∀ i, j ≤ i → (leaves b j i).Is α (ν i)
  | [], j, _, z, _, i, hi => by rw [z i hi]; exact AV.const_is 0
  | x :: r, j, h, z, a, i, hi => by
    simp only [List.length_cons] at z a
    rw [leaves, push_eq]; split
    · subst i
      have := a j (by omega)
      cases e : ieq x.1 x.2
      · exact ⟨h.1.1, h.1.2, fun _ => ⟨⟨this ▸ h.1, trivial⟩, by simp [Ts.sum, this]⟩⟩
      · have := ieq_iff.1 e; have := h.1
        rw [show ν j = x.1 by omega]; exact AV.const_is _
    · exact leaves_is r _ h.2 (fun i hi => z i (by omega)) (fun i hi => a i (by omega)) i (by omega)

def Target.Names (α ν : Nat → Int) (k : Nat) : Target → Prop
  | .fn _ _ g args => PQ.Lanes.Names α (g.map RStep.of) args.length k (argsOf 0 (argVal ν) args 0)
  | .lin _ => True

theorem Target.names (t : Target) (k : Nat) (ν β : Nat → Int) : ∃ α, (∀ i, i < k → α i = β i) ∧ t.Names α ν k := by
  cases t
  · exact Names.exists ..
  · exact ⟨β, fun _ _ => rfl, trivial⟩

theorem argAbs_is (h : ∀ i, (env i).Is α (ν i)) (a : Lin × Nat) : (argAbs env a).Is α (argVal ν a) := by
  unfold argAbs argVal
  cases z : Nat.beq a.2 0
  · exact (termsA_is h _ _).tight.mod (by have := Nat.ne_of_beq_eq_false z; omega)
  · exact termsA_is h _ _

theorem Target.abs_is (h : ∀ i, (env i).Is α (ν i)) {t : Target} {a : AV} {k : Nat} (N : t.Names α ν k)
    (e : t.abs env k = some a) : a.Is α (t.eval ν) := by
  cases t with
  | lin l => cases e; exact termsA_is h _ _
  | fn c d g args =>
    simp only [Target.abs] at e
    cases z : g.isEmpty <;> rw [z] at e
    · dsimp only [Bool.cond_false] at e
      split at e <;> cases e
      rename_i r er
      have := arun_is (α := α) (ν := argsOf 0 (argVal ν) args 0) _ _ _ N (fun i => by
        rw [argsOf_eq, argsOf_eq]
        simp only [Nat.zero_le, ite_true, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases args[i - 0]?
        · exact AV.const_is 0
        · exact argAbs_is h _) (AV.const_is 0) er
      rw [rrun_args z] at this
      rw [Target.eval, add_comm]; exact (this.scale d).plus c
    · cases e

end

theorem divides_dvd {m : Nat} {a : Int} (h : divides m a = true) : (m : Int) ∣ a := Int.dvd_of_emod_eq_zero (izero_iff.1 h)

theorem Lemma.piece_sound {L : Lemma} {b : Box} (hl : b.length = L.box.length) (h : L.piece b = true) : L.On b := by
  intro ν z hb
  obtain ⟨β, b1, b2⟩ := Names.exists L.steps L.box.length L.box.length ν ν
  obtain ⟨α, a1, a2⟩ := L.target.names (L.box.length + 2 * L.steps.length) ν β
  have env : ∀ i, (leaves b 0 i).Is α (ν i) := fun i => leaves_is b 0 hb (fun i hi => z i (by omega))
    (fun i hi => (a1 i (by omega)).trans (b1 i (by omega))) i (Nat.zero_le _)
  unfold Lemma.piece at h
  split at h
  · rename_i r t er et
    have hr := arun_is _ _ _ (b2.congr a1) env (AV.const_is 0) er
    have ht := Target.abs_is env a2 et
    have d := (hr.add (ht.scale (-1))).tight
    simp only [Bool.and_eq_true, ile_iff] at h
    refine ⟨⟨h.1.1.trans hr.lo, hr.hi.trans h.1.2⟩, ?_⟩
    rw [show L.result ν - L.target.eval ν = rrun L.steps L.box.length ν 0 + -1 * L.target.eval ν by rw [Lemma.result]; ring]
    have h2 := h.2
    cases e : (r.add (t.scale (-1))).tight.isConst <;> rw [e] at h2
    · simp only [Bool.cond_false, Bool.and_eq_true] at h2
      rw [(d.ex h2.1.1).2, Ts.allDvd_sum _ h2.2]
      exact dvd_add (divides_dvd h2.1.2) (Dvd.intro _ rfl)
    · rw [d.const e]; exact divides_dvd h2
  · cases h

theorem corner_eq {ν : Nat → Int} : ∀ (b : Box) (j : Nat), InBox ν j b → (b.all fun x => ieq x.1 x.2) = true →
    (∀ i, j + b.length ≤ i → ν i = 0) → ∀ i, j ≤ i → corner b j i = ν i
  | [], j, _, _, z, i, hi => (z i hi).symm
  | x :: r, j, h, p, z, i, hi => by
    simp only [List.all_cons, Bool.and_eq_true, ieq_iff] at p
    rw [corner, push_eq]; split
    · subst i; have := h.1; omega
    · exact corner_eq r _ h.2 p.2 (fun i hi => z i (by simp only [List.length_cons]; omega)) i (by omega)

theorem Lemma.point_sound {L : Lemma} {b : Box} (hl : b.length = L.box.length) (h : L.point b = true) : L.On b := by
  intro ν z hb
  unfold Lemma.point at h
  rw [Bool.and_eq_true] at h
  have e : corner b 0 = ν := funext fun i => corner_eq b 0 hb h.1 (fun i hi => z i (by omega)) i (Nat.zero_le _)
  have h2 := h.2
  rw [e] at h2
  split at h2
  · rename_i t et
    have : t = L.target.eval ν := by
      cases c : L.target <;> rw [c] at et <;> simp only [Target.run] at et
      · rename_i c d g args
        cases z : g.isEmpty <;> rw [z] at et <;> cases et
        rw [rrun_args z]; rfl
      · cases et; rfl
    simp only [force_eq, Bool.and_eq_true, ile_iff] at h2
    exact ⟨h2.1, this ▸ divides_dvd h2.2⟩
  · cases h2

theorem InBox.set {ν : Nat → Int} : ∀ {b : Box} {j : Nat} (i : Nat), InBox ν j b →
    ∃ v, (Box.lo b i ≤ v ∧ v ≤ Box.hi b i) ∧ ∀ lo hi, lo ≤ v → v ≤ hi → InBox ν j (b.set i (lo, hi))
  | [], _, _, _ => ⟨0, ⟨le_refl _, le_refl _⟩, fun _ _ _ _ => trivial⟩
  | _ :: _, j, 0, h => ⟨ν j, h.1, fun _ _ h1 h2 => ⟨⟨h1, h2⟩, h.2⟩⟩
  | _ :: _, _, i + 1, h => by
    obtain ⟨v, hv, k⟩ := InBox.set i h.2
    exact ⟨v, hv, fun lo hi h1 h2 => ⟨h.1, k lo hi h1 h2⟩⟩

theorem Lemma.On.split {L : Lemma} {b : Box} (i : Nat) (x : Int) (h1 : L.On (b.set i (b.lo i, x)))
    (h2 : L.On (b.set i (x + 1, b.hi i))) : L.On b := fun ν z hb => by
  obtain ⟨v, hv, k⟩ := hb.set i
  rcases le_or_gt v x with c | c
  · exact h1 ν z (k _ _ hv.1 c)
  · exact h2 ν z (k _ _ c hv.2)

/-- For chains of pieces that are written out. -/
theorem Lemma.On.join {L : Lemma} {b b1 b2 : Box} (i : Nat) (x : Int) (e1 : b.set i (b.lo i, x) = b1)
    (e2 : b.set i (x + 1, b.hi i) = b2) (h1 : L.On b1) (h2 : L.On b2) : L.On b :=
  Lemma.On.split i x (e1 ▸ h1) (e2 ▸ h2)

theorem eachFrom_sound {f : Int → Bool} : ∀ (n : Nat) (v : Int), eachFrom f n v = true → ∀ u, v ≤ u → u < v + n → f u = true
  | 0, _, _, _, h1, h2 => by omega
  | n + 1, v, h, u, h1, h2 => by
    rw [eachFrom, force_eq, Bool.and_eq_true] at h
    rcases h1.eq_or_lt with c | c
    · exact c ▸ h.1
    · exact eachFrom_sound n _ h.2 u c (by push_cast at h2; omega)

theorem Cut.check_sound {L : Lemma} : ∀ (c : Cut) (b : Box), b.length = L.box.length → c.check L b = true → L.On b
  | .piece, _, hl, h => L.piece_sound hl h
  | .point, _, hl, h => L.point_sound hl h
  | .split i x l r, b, hl, h => by
    rw [Cut.check, Bool.and_eq_true] at h
    exact .split i x (l.check_sound _ (by simpa using hl) h.1) (r.check_sound _ (by simpa using hl) h.2)
  | .each i r, b, hl, h => fun ν z hb => by
    obtain ⟨v, hv, k⟩ := hb.set i
    rw [Cut.check] at h
    exact r.check_sound _ (by simpa using hl) (eachFrom_sound _ _ h v hv.1 (by omega)) ν z (k v v (le_refl _) (le_refl _))

theorem Lemma.check_sound {L : Lemma} {c : Cut} {b : Box} (h : L.check c b = true) : L.On b := by
  rw [Lemma.check, Bool.and_eq_true] at h
  exact c.check_sound b (Nat.eq_of_beq_eq_true h.1) h.2

end PQ.Lanes
