import ExactSeeds.Prep.Proof.GatesLines
import ExactSeeds.Prep.Proof.GatesRound
import ExactSeeds.Prep.Proof.GatesSort
/-! # Gates for the parts of a design: flags, payloads and slots -/
noncomputable section
namespace ExactSeeds.Prep.Gates
open Classical Finset Batch Lines Sizes
open Common hiding shown
open Proof.Table (lineAt_lt digitAt_lt)
open scoped BigOperators

variable {N : ℕ} {D : Design N} {b : Stock → ℕ} {S : Finset (Gate (world D))}
variable (hT : D.times = schedule D.k D.sortRounds) (hN : D.Narrow) (hb : D.Within b) (h : Lined S)
/-- The flags and payloads of part `i` are known, and the high bits of an attempt. -/
def Placed (T : Finset (Gate (world D))) (P : Part) (i : ℕ) : Prop := (Flat T (88 + D.k) fun ω => ω.x.flag P i) ∧
  (∀ p, ∀ e < 11, Known T (88 + D.k + 5) fun ω => ω.x.pay P i p e) ∧
  (P = .low → ∀ t, ∀ e < 4, Known T (88 + D.k + 5) fun ω => (ω.x.mid i t).w1 (ω.x.mid i t).z e)
include hT hN h in
theorem rounded (i : ℕ) : Builds S (1536 • (40, 42)) (Placed · .low i) := by
  have line (l) : Skew S 49 fun ω => bit (D.line ω.v .round l) := by simpa [hT, schedule, Stock.family] using h .round l
  refine (Builds.each 1536 fun t _ => rounding hN.1 hN.2.1 (line (1536 * i + t))).imp fun T _ k =>
    ⟨fun t => ?_, fun t e _ => ?_, fun _ t e he => ((k t t.2).2.1 e he).mono (by omega)⟩
  · by_cases a : t < 6 * 256
    exacts [((k t a).1.mono (by omega)).congr fun ω => dif_pos a, .of_zero fun ω => dif_neg a]
  · by_cases a : t < 6 * 256
    exacts [(((k t a).2.2 e).mono (by omega)).congr fun ω => congrFun (dif_pos a) e, .of_zero fun ω => congrFun (dif_neg a) e]
include hT hb in
theorem flagged (hd : ∀ l < b .nonce, ∀ e < 20, Known S 44 fun ω => ω.x.digits l e) {P : Part} (hP : P ≠ .low) (i : ℕ) :
    Builds S ((P.width * P.height) • (9, 9)) (Placed · P i) := by
  have pub (t) : (world D).Public 47 fun ω => lineAt D.batch ω.s.r ω.x.top P i t := by
    simpa [hT, schedule] using public_lineAt (D := D) P i t
  have route (t) {g : Case D → ℕ → Bit} (hg : ∀ l < b .nonce, Known S 47 (g · l)) :
      Known S 47 fun ω => (lineAt D.batch ω.s.r ω.x.top P i t).elim 0 (g ω) :=
    .route (pub t) (fun ω l e => (lineAt_lt e).trans_le (hb _ ω.fits .nonce)) hg
  have flag (ω : Case D) : ω.x.flag P i = ω.x.part (fun l => agree (ω.x.digits l) 9 19) P i := by cases P <;> first | rfl | cases hP rfl
  have pay (ω : Case D) : ω.x.pay P i = ω.x.part (fun l => noncePay (ω.x.digits l)) P i := by cases P <;> first | rfl | cases hP rfl
  refine (Builds.each _ fun t _ => agrees (W := world D) (τ := 47)
    (x := fun ω e => (lineAt D.batch ω.s.r ω.x.top P i t).elim 0 (ω.x.digits · e)) 9 10 fun e he => (route t fun l hl => (hd l hl _ (by omega)).mono (by omega)).mono (by omega)).imp fun T s k =>
      ⟨fun t => ?_, fun t e _ => ?_, fun e => absurd e hP⟩
  · by_cases a : t < P.width * P.height
    · refine ((Known.ite ((pub t).mono (by omega) |>.map (· = none)) .zero (k t a)).mono (by omega)).congr fun ω => ?_
      refine (congrFun (flag ω) t).trans ?_
      change (lineAt D.batch ω.s.r ω.x.top P i t).elim _ _ = _
      cases lineAt D.batch ω.s.r ω.x.top P i t <;> simp
    · exact .of_zero fun ω => (congrFun (flag ω) t).trans (congrArg (Option.elim · 0 _) (if_neg fun c => a c.2))
  · refine (((route t (g := fun ω l => noncePay (ω.x.digits l) e) fun l hl => .cond
      (fun c => (hd l hl e (by omega)).mono (by omega)) fun _ => .cond (fun _ => (hd l hl 19 (by omega)).mono (by omega))
        fun _ => .zero).up s).mono (by omega)).congr fun ω => ?_
    rw [pay]
    change (lineAt D.batch ω.s.r ω.x.top P i t).elim (0 : ℕ → Bit) _ e = _
    cases lineAt D.batch ω.s.r ω.x.top P i t <;> rfl

/-- The places, tables and marks of the slots of part `i` are known. -/
def Slotted (T : Finset (Gate (world D))) (P : Part) (i : ℕ) : Prop := ∀ j < (D.lay P).slots,
  (Flat T (D.times.theta - 1) fun ω => (D.lay P).place (ω.x.flag P i) j) ∧ (Flat T D.times.depth fun ω => (ω.x.slot P i j).A) ∧
    (Flat T D.times.depth fun ω => (ω.x.slot P i j).B) ∧ Known T D.times.depth fun ω => (ω.x.slot P i j).lam
include hT hN h in
theorem slots {P : Part} {i : ℕ} (hp : Placed S P i) : Builds S (sorting (D.lay P) + (D.lay P).slots • (106, 106)) (Slotted · P i) := by
  have line (l) : Skew S 1 fun ω => bit (D.line ω.v (.mask P) l) := by simpa [hT, schedule, Stock.family] using h (.mask P) l
  have le : Sizes.sortRounds (D.lay P) ≤ D.sortRounds := le_sup (f := fun P => Sizes.sortRounds (D.lay P)) (mem_univ P)
  have pos : 13 ≤ Sizes.sortRounds (D.lay P) := Nat.le_add_left ..
  refine (slotted (W := world D) (D.lay P) (P = .low) (x := fun ω j => D.line ω.v (.mask P) ((D.lay P).slots * i + j)) hp.1 hp.2.1
    (fun j _ => (line _).mono (by omega)) fun ω j => small_le hN ω.v rfl _).imp fun T _ k j hj => ?_
  obtain ⟨k₁, k₂, k₃, k₄⟩ := k j hj
  have number (ω : Case D) : ω.x.number P i j = fold 10 3 (D.line ω.v (.mask P) ((D.lay P).slots * i + j) +
      payNumber ((D.lay P).got (ω.x.flag P i) (ω.x.pay P i) j) +
      @ite _ (P = .low) (propDecidable _) (1 + (D.lay P).got (ω.x.flag P i) (ω.x.pay P i) j 9).val 0) := by
    simp only [Run.number]
    split_ifs <;> rfl
  rw [hT]
  simp only [schedule]
  refine ⟨k₁.mono (by omega), fun e => ?_, fun e => ?_, k₄.mono (by omega)⟩
  · exact (Known.cond (p := e < 34) (fun _ => (k₂ e).mono (by omega)) fun _ => .zero).congr fun ω => by simp only [← number]; rfl
  · exact (Known.cond (p := e < 32) (fun _ => (k₃ e).mono (by omega)) fun _ => .zero).congr fun ω => by simp only [← number]; rfl
include hT hN hb h in
/-- All parts that are sorted. -/
theorem allParts (hd : ∀ l < b .nonce, ∀ e < 20, Known S 44 fun ω => ω.x.digits l e) : Builds S
    (∑ P, D.parts b P • ((P.width * P.height) • (if P = .low then (40, 42) else (9, 9)) + sorting (D.lay P) +
      (D.lay P).slots • (106, 106))) fun T => ∀ P, ∀ i < D.parts b P, Placed T P i ∧ Slotted T P i := by
  refine .univ fun P => .each _ fun i _ => ?_
  rw [add_assoc]
  refine Builds.seq ?_ fun T s => slots hT hN fun c l => (h c l).up s
  split_ifs with e
  exacts [e ▸ rounded hT hN h i, flagged hT hb hd e i]

include hb in
/-- A part that is made and not sorted has no line. -/
theorem idle (ω : Case D) {P : Part} {i : ℕ} (hi : i < made ω.s.r P) (hp : ¬ i < D.parts b P) :
    P ≠ .low ∧ ∀ t, lineAt D.batch ω.s.r ω.x.top P i t = none := by
  have a : i < b (.mask P) / (D.lay P).slots := (Nat.le_div_iff_mul_le (D.lay P).pos).2
    ((mul_comm ..).trans_le ((Nat.mul_le_mul_left _ hi).trans (hb _ ω.fits (.mask P))))
  have c : b (if P = .low then .round else .nonce) < i * (P.width * P.height) :=
    (Nat.div_lt_iff_lt_mul (by cases P <;> decide)).1 (by rw [Design.parts, lt_min_iff] at hp; omega)
  have low : P ≠ .low := by
    rintro rfl
    have : 1536 * ω.s.r.attempts.length ≤ b .round := hb _ ω.fits .round
    change i < ω.s.r.attempts.length at hi
    change b .round < i * 1536 at c
    omega
  refine ⟨low, fun t => ?_⟩
  rw [if_neg low] at c
  have : D.lines ω.s.r ≤ b .nonce := hb _ ω.fits .nonce
  unfold lineAt pick
  split_ifs
  · refine List.getElem?_eq_none ((List.length_filter_le ..).trans (List.length_range.trans_le (this.trans ?_)))
    cases P <;> simp only [first, Part.width, Part.height, reduceCtorEq, if_true, if_false, ne_eq, not_true] at * <;> omega
  · rfl
include hb in
theorem gives_lt (ω : Case D) {P : Part} {i : ℕ} (g : ω.x.opened.Gives D.batch 0 ω.s.r P i) : i < D.parts b P := by
  by_contra c
  obtain ⟨a, e⟩ := idle hb ω g.1.1 c
  exact g.1.2.2 a 0 (by cases P <;> decide) (e 0)
end ExactSeeds.Prep.Gates
