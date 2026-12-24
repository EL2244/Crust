import Model.Lighter.Inst
import Model.Lighter.Rows
import Model.Lighter.PaA
import Model.Reject.NumL
import Model.Reject.Laws
import Model.Reject.Test1
/-! The rows are in order, and the cuts of the weights hold. -/
namespace Lighter.Pa
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Skel E2E
variable {p : Part} {L : Rat}
open Lighter.Part.Pa (mean_bE entryLaw_E)
/-- The weight of the sign i, given the signs y of the rows. -/
def wt (p : Part) (y : Nat → Bool) (i : Nat) : Int := p.a.getD i 0 + sumTo p.rows.length fun e => (p.rows.getD e []).getD i 0 * sgn (y e)
def numr (p : Part) (x y : Nat → Bool) : Int := sumTo p.a.length fun i => sgn (x i) * wt p y i
def sqs (p : Part) (y : Nat → Bool) : Int := sumTo p.a.length fun i => wt p y i * wt p y i
def Chk (p : Part) (L : Rat) : Prop :=
  (∀ y, y < 2 ^ p.rows.length → sumTo p.a.length (wt p fun j => y.testBit j) % p.den = 0 ∧
    ∀ i, i < p.a.length → 2 * wt p (fun j => y.testBit j) i % p.den = 0) ∧
  (sumTo (2 ^ p.rows.length) fun y => ((sqs p fun j => y.testBit j : Int) : Rat)) * p.n = p.G * L * 2 ^ p.rows.length * (p.den * p.den)
instance : Decidable (Chk p L) := by unfold Chk; infer_instance
theorem entry_eq (p : Part) (b : Nat → Bool) : p.entry b = numr p b (fun e => b (p.a.length + e)) / p.den := rfl
theorem wt_congr (p : Part) {y y' : Nat → Bool} (h : ∀ i, i < p.rows.length → y i = y' i) : wt p y = wt p y' := by
  funext i; unfold wt
  rw [sumTo_congr (g := fun e => (p.rows.getD e []).getD i 0 * sgn (y' e)) fun e he => by rw [h e he]]
theorem exists_bits (n : Nat) (b : Nat → Bool) : ∃ x, x < 2 ^ n ∧ ∀ i, i < n → b i = x.testBit i := by
  induction n generalizing b with
  | zero => exact ⟨0, by decide, fun _ h => absurd h (by omega)⟩
  | succ n ih =>
    obtain ⟨x, hx, e⟩ := ih fun i => b (i + 1)
    refine ⟨2 * x + (b 0).toNat, by rw [Nat.pow_succ]; have := Bool.toNat_le (b 0); omega, fun i hi => ?_⟩
    cases i with
    | zero => rw [Nat.testBit_zero]; cases b 0 <;> simp <;> omega
    | succ i =>
      rw [Nat.testBit_succ, show (2 * x + (b 0).toNat) / 2 = x by have := Bool.toNat_le (b 0); omega]
      exact e i (by omega)
theorem dvd_sgn (d : Int) (W : Nat → Int) (x : Nat → Bool) (n : Nat) (h : ∀ i, i < n → d ∣ 2 * W i) :
    d ∣ sumTo n W - sumTo n fun i => sgn (x i) * W i := by
  induction n with
  | zero => rw [sumTo_zero, sumTo_zero]; exact Int.dvd_zero d
  | succ n ih =>
    have a := ih fun i hi => h i (by omega)
    have b := Int.dvd_add a (h n (by omega))
    rw [sumTo_succ, sumTo_succ]
    generalize sumTo n W = s at *
    generalize (sumTo n fun i => sgn (x i) * W i) = t at *
    cases x n
    · rw [show s + W n - (t + sgn false * W n) = s - t + 2 * W n by rw [show sgn false = -1 from rfl]; omega]; exact b
    · rw [show s + W n - (t + sgn true * W n) = s - t by rw [show sgn true = 1 from rfl]; omega]; exact a
theorem dvd_all (h : Chk p L) (x y : Nat → Bool) : (p.den : Int) ∣ numr p x y := by
  obtain ⟨z, hz, e⟩ := exists_bits p.rows.length y
  obtain ⟨a, b⟩ := h.1 z hz
  have c := Int.dvd_sub (Int.dvd_of_emod_eq_zero a) (dvd_sgn p.den _ x _ fun i hi => Int.dvd_of_emod_eq_zero (b i hi))
  rw [numr, wt_congr p e]
  rwa [Int.sub_sub_self] at c
theorem sym_of (h : Chk p L) (b : Nat → Bool) : p.entry (fun i => if i < p.a.length then !b i else b i) = -p.entry b := by
  rw [entry_eq, entry_eq, ← Int.neg_ediv_of_dvd (dvd_all h b _)]; congr 1
  unfold numr
  rw [← sumTo_neg]
  refine sumTo_congr fun i hi => ?_
  dsimp only
  rw [if_pos hi, wt_congr p (y' := fun e => b (p.a.length + e)) fun e _ => if_neg (by omega)]
  cases b i <;> simp [sgn]
theorem sq_mean (W : Nat → Int) (n : Nat) : vecE LawsA.bE false n (fun x =>
    (((sumTo n fun i => sgn (x i) * W i) * (sumTo n fun i => sgn (x i) * W i) : Int) : ℝ)) = ((sumTo n fun i => W i * W i : Int) : ℝ) := by
  induction n with
  | zero => rw [BasicAux.vecE_zero, sumTo_zero, sumTo_zero]; rfl
  | succ n ih =>
    have m := mean_vecE mean_bE false n
    rw [vecE_snoc, sumTo_succ, Ring.intCast_add, ← ih, ← m.const ((W n * W n : Int) : ℝ), ← m.add]
    congr 1; funext x
    have e : ∀ a, (sumTo (n + 1) fun i => sgn (upd x n a i) * W i) = (sumTo n fun i => sgn (x i) * W i) + sgn a * W n := fun a => by
      rw [sumTo_succ, LawsA.upd_self, sumTo_congr (g := fun i => sgn (x i) * W i) fun i hi => by rw [LawsA.upd_lt x a hi]]
    unfold LawsA.bE
    dsimp only
    rw [e, e]
    generalize (sumTo n fun i => sgn (x i) * W i) = s
    simp only [sgn, Bool.false_eq_true, if_false, if_true, Ring.intCast_mul, Ring.intCast_add, Ring.intCast_neg, Ring.intCast_one]
    grind
theorem var_of (h : Chk p L) (hd : 0 < p.den) : p.entryLaw.E (fun z => ((z * z : Int) : Rat)) * p.n = p.G * L := by
  have a := LawsB.bits_E p.rows.length fun y => ((sqs p y : Int) : Rat)
  rw [Circ.sumBits_eq] at a
  have e : p.entryLaw.E (fun z => ((z * z : Int) : Rat)) * (p.den * p.den) = (draws fairBit false p.rows.length).E fun y => ((sqs p y : Int) : Rat) := by
    apply Real.ofRat_inj
    have m := mean_vecE mean_bE false p.a.length
    rw [Real.ofRat_mul, entryLaw_E, LawsA.draws_E, Part.En, ← lin_mul_right (mean_vecE mean_bE false p.signs).toLinExp, Part.signs,
      LawsA.vecE_append, LawsA.comm_bE.vec false p.a.length _ _ (mean_vecE mean_bE false p.rows.length).toLinExp]
    congr 1; funext y
    rw [Real.ofRat_intCast, sqs, ← sq_mean]
    congr 1; funext x
    have q : p.entry (LawsA.app p.a.length x y) = numr p x y / p.den := by
      rw [entry_eq]; congr 1
      refine sumTo_congr fun i hi => ?_
      rw [wt_congr p (y' := y) fun e _ => by unfold LawsA.app; rw [if_neg (by omega), Nat.add_sub_cancel_left]]
      unfold LawsA.app; rw [if_pos hi]
    have d := Int.ediv_mul_cancel (dvd_all h x y)
    rw [q, Real.ofRat_intCast, Real.ofRat_mul, Real.ofRat_natCast]
    show _ = ((numr p x y * numr p x y : Int) : ℝ)
    generalize numr p x y / p.den = u at *
    rw [← d]
    simp only [Ring.intCast_mul, Ring.intCast_natCast]
    grind
  have b := h.2
  rw [← a, ← e] at b
  have n1 : (2 : Rat) ^ p.rows.length ≠ 0 := Skel.pow_ne_zero' (by decide) _
  have n2 : ((p.den : Nat) : Rat) ≠ 0 := by simp; omega
  generalize ((p.den : Nat) : Rat) = D at *
  generalize (2 : Rat) ^ p.rows.length = T at *
  grind
def Rest (p : Part) (L : Rat) : Prop :=
  (p.core.length * 2 ^ p.lw = p.n ∧ p.lw ≤ 16 ∧ 4 ≤ p.m ∧ p.m ≤ 8) ∧
  (∀ a, a < p.core.length → ∀ b, b < p.core.length → sumTo p.core.length (fun z => Had.pm (p.core.getD z 0) a * Had.pm (p.core.getD z 0) b)
    = if a = b then (p.core.length : Int) else 0) ∧ (∀ r ∈ p.rows, r.length = p.a.length) ∧
  1 / 4 ≤ p.al ∧ p.al ≤ 5 ∧ 4 ≤ p.G ∧ p.G ≤ 36 ∧ p.G % 2 = 0 ∧ 1944 % p.G = 0 ∧ 2 ^ 31 ≤ L ∧ L ≤ 2 ^ 33 ∧ 0 < p.den ∧ p.zb ≤ 2 ^ 14
instance : Decidable (Rest p L) := by unfold Rest; infer_instance
theorem ok_of (h : Chk p L) (r : Rest p L) : p.Ok L :=
  ⟨r.1, r.2.1, var_of h r.2.2.2.2.2.2.2.2.2.2.2.1, sym_of h, r.2.2.1, r.2.2.2⟩
theorem ok65 : row65.Ok :=
  ⟨ok_of (by decide +kernel) (by decide +kernel), ok_of (by decide +kernel) (by decide +kernel), by decide, by decide, by decide +kernel⟩
theorem ok65p : row65p.Ok :=
  ⟨ok_of (by decide +kernel) (by decide +kernel), ok_of (by decide +kernel) (by decide +kernel), by decide, by decide, by decide +kernel⟩
theorem ok87 : row87.Ok :=
  ⟨ok_of (by decide +kernel) (by decide +kernel), ok_of (by decide +kernel) (by decide +kernel), by decide, by decide, by decide +kernel⟩
theorem ok44 : row44.Ok :=
  ⟨ok_of (by decide +kernel) (by decide +kernel), ok_of (by decide +kernel) (by decide +kernel), by decide, by decide, by decide +kernel⟩

/-- A check of CutAt at the order s. -/
def cutB (W l m : Rat) (s : Nat) : Bool :=
  let x := (s + 2) * (s + 1) * W / 2
  decide (1 ≤ l) && decide (0 ≤ x) && decide (x.num.toNat < x.den * 2 ^ 40) &&
    decide (3 / 2 * ((Sm.posHi (2 ^ 400) 40 x.num.toNat x.den : Nat) : Rat) ≤ m * l ^ s * ((2 ^ 400 : Nat) : Rat))
theorem cut_of {W l m : Rat} {s : Nat} (h : cutB W l m s = true) : CutAt W l m := by
  simp only [cutB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, s, ?_⟩
  have ex : ((s : ℝ) + 2) * ((s : ℝ) + 1) * ofRat W / 2 = ofRat ((s + 2) * (s + 1) * W / 2) := by
    rw [Real.ofRat_div, Real.ofRat_mul, Real.ofRat_mul, Real.ofRat_add, Real.ofRat_add]; rfl
  rw [ex]
  generalize ((s : Rat) + 2) * (s + 1) * W / 2 = x at *
  have e := (Sm.enc_pos Sm.isExp (S := 2 ^ 400) (k := 40) (Nat.two_pow_pos _) x.den_pos h3).2
  have q : ofRat x = ((x.num.toNat : Nat) : ℝ) / ((x.den : Nat) : ℝ) := by
    rw [← Real.ofRat_natCast, ← Real.ofRat_natCast, ← Real.ofRat_div, ← Rat.intCast_natCast x.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.2 h2)]
    rw [← Rat.intCast_natCast x.den, ← Rat.divInt_eq_div, Rat.num_divInt_den]
  have c := Real.ofRat_le.2 h4
  rw [Real.ofRat_mul, Real.ofRat_mul, Real.ofRat_mul, Real.ofRat_pow, Real.ofRat_div, Real.ofRat_natCast, Real.ofRat_natCast] at c
  have p := Noise.cast_pos (K := ℝ) (Nat.two_pow_pos 400)
  rw [q]
  change (3 : ℝ) / 2 * _ ≤ _ at c
  generalize ((2 ^ 400 : Nat) : ℝ) = S at *
  apply Noise.le_of_mul_le p
  grind
def cutsB (C : Num) : Bool := [false, true].all fun i => (List.range 128).any (cutB (32 * C.Bt i) (C.l' i) (C.m' i)) &&
  [false, true].all fun l => (List.range 128).any (cutB (32 * C.Bt i) (C.l i l) (C.m i l))
theorem cuts_of {C : Num} (h : cutsB C = true) : C.Cuts := fun i => by
  simp only [cutsB, List.all_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨s, -, a⟩, b⟩ := h i (by cases i <;> simp)
  refine ⟨cut_of a, fun l => ?_⟩
  obtain ⟨s, -, a⟩ := b l (by cases l <;> simp)
  exact cut_of a
end Lighter.Pa
