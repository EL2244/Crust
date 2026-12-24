import ExactSeeds.Prep.Proof.WiredParts
import ExactSeeds.Prep.Proof.GatesTop
/-! # The written program of a batch gives all openings and outputs -/
noncomputable section
namespace ExactSeeds.Prep.Wired
open Classical Finset Batch Lines Sizes Wiring
open Common hiding shown
open Gates (Case small_le bit_top bits_le bit_zero)
open ExactSeeds.Proof (bit_num num_lt bit_div bit_mod)
open Proof.Table (digitAt_lt)
open scoped BigOperators

variable {N : ℕ} {D : Design N} {b : Stock → ℕ} {F : ℕ → Wiring.Gate (Plan.View N) (In D.n D.ι)} {B B' L : ℕ}
variable (hT : D.times = schedule D.k D.sortRounds) (hN : D.Narrow) (hb : D.Whole b) (thin : D.Thin L B B')
variable {line : Stock → ℕ → (plan D b).Bits} (h : Lined D b F B L line) {nonce : ℕ → (plan D b).Bits × (plan D b).Sum}
  {ten : Use → ℕ → (plan D b).Bits} {made' : Part → ℕ → (plan D b).Made}
variable (hn : ∀ l < b .nonce, Holds (world D F B) 44 (L + 1) (nonce l).2 fun ω => bit (D.line ω.v .nonce l) 20 +
    carry (Lines.below 23 (bit (D.line ω.v .nonce l))) (summandQ (bit (D.line ω.v .nonce l))) 0 20)
  (hd : ∀ u, ∀ l < b (.digit u), ∀ e < 10, Holds (world D F B) 20 (3 * L + 2) (ten u l e) fun ω => bit (ω.x.ten u l) e)
  (hp : ∀ P, ∀ i < D.parts b P, (∀ t < P.width * P.height, Placed F B L P i t ((made' P i).1 t)) ∧ Slotted F B B' L P i (made' P i).2)
include thin in
theorem wide_le : 3 * L + 106 ≤ B' := le_trans (by omega) (thin.2.2.2 .low).2.2
include hT hb thin h hn in
theorem top_ok (l e) : Holds (world D F B) (D.times.opens (.top l e : Opening D.n) - 1) B' ((plan D b).opens line nonce ten made' (.top l e))
    fun ω => D.opened ω.x.opened (.top l e) := by
  have wide := wide_le thin
  have top : D.times.top = 45 := by rw [hT]; rfl
  change Holds (world D F B) (D.times.top + e - 1) _ _ fun ω : Case D => bit (ω.x.top l) e
  simp only [Plan.opens]
  by_cases hl : l.val < b .nonce
  swap
  · rw [if_neg hl]
    refine .of_zero fun ω => ?_
    rw [show ω.x.top l = 0 from if_neg fun a => hl (lt_of_lt_of_le a (hb.1 _ ω.fits .nonce))]
    exact bit_zero _
  rw [if_pos hl]
  have r := reads_request (F := F) (B := B) (fun r => l.val < D.lines r) 0
  have form (ω : Case D) : ω.x.top l = if l.val < D.lines ω.s.r then topDigits (bit (D.line ω.v .nonce l)) (bit (D.line ω.v .nonce l) 20 +
    carry (Lines.below 23 (bit (D.line ω.v .nonce l))) (summandQ (bit (D.line ω.v .nonce l))) 0 20) else 0 := rfl
  have t (i) : Holds (world D F B) (1 + i) L (line .nonce l i) fun ω => bit (D.line ω.v .nonce l) i := by
    simpa [hT, schedule, Stock.family] using h .nonce l hl i
  have step (e : ℕ) (he : e < 2) := ((t (21 + e)).add ((t (20 + e)).when (reads_bit l (he.trans (by decide))))).when r
  have not (x y : Bit) : (if y = 0 then x else 0) = x * (1 + y) := by revert x y; decide
  fin_cases e
  · refine ((hn l hl).when r).le.congr fun ω => ?_
    rw [form]
    split_ifs
    exacts [(bit_top ..).1, bit_zero _]
  · refine ((step 0 (by omega)).le ⟨by rw [top]; decide, by omega⟩).congr fun ω => ?_
    rw [form, not]
    split_ifs
    exacts [by rw [(bit_top ..).1]; exact (bit_top ..).2.1, bit_zero _]
  · refine ((step 1 (by omega)).le ⟨by rw [top]; decide, by omega⟩).congr fun ω => ?_
    rw [form, not]
    split_ifs
    exacts [by rw [(bit_top ..).2.1]; exact (bit_top ..).2.2, bit_zero _]
include hT hb thin h hn hd hp in
theorem opens_ok (y) : Holds (world D F B) (D.times.opens y - 1) B' ((plan D b).opens line nonce ten made' y)
    fun ω => D.opened ω.x.opened y := by
  have wide := wide_le thin
  have high : D.times.high = 21 := by rw [hT]; rfl
  have form (ω : Case D) (u l) : ω.x.shown u l = if l < D.digits ω.s.r u then
    (if ω.x.ten u l / 64 = 0 then none else some (ω.x.ten u l / 2 ^ u.bits)) else none := rfl
  have none' (ω : Case D) {u l} (a : ¬ l < b (.digit u)) : ω.x.shown u l = none :=
    if_neg fun c => a (lt_of_lt_of_le c (hb.1 _ ω.fits (.digit u)))
  cases y with
  | top l e => exact top_ok hT hb thin h hn l e
  | high u l e =>
    change Holds (world D F B) (D.times.high - 1) _ _ fun ω : Case D => bit ((ω.x.shown u l).getD 0) (6 - u.bits + e)
    simp only [Plan.opens]
    split_ifs with a
    · refine ((hd u l a (6 + e) (by omega)).when (reads_request (fun r => l.val < D.digits r u) 0)).le.congr fun ω => ?_
      rw [form]
      split_ifs with a c
      · exact (bit_zero _).trans ((bit_zero _).symm.trans (c ▸ bit_div _ 6 e))
      · rw [Option.getD_some, bit_div, ← add_assoc, Nat.add_sub_cancel' (bits_le u)]
      · exact bit_zero _
    · exact .of_zero fun ω => by rw [none' ω a]; exact bit_zero _
  | mid u l e =>
    change Holds (world D F B) (D.times.high + 1 - 1) _ _ fun ω : Case D => if e.val < 6 - u.bits then bit ((ω.x.shown u l).getD 0) e else 0
    simp only [Plan.opens]
    by_cases a : l.val < b (.digit u) ∧ e.val < 6 - u.bits
    · rw [if_pos a]
      refine ((hd u l a.1 (u.bits + e) (by omega)).when (reads_kept u l)).le.congr fun ω => (if_pos a.2).trans ?_
      cases c : ω.x.shown u l with
      | none => exact (bit_zero _).trans (if_neg (not_not.2 rfl)).symm
      | some y =>
        rw [if_pos (Option.some_ne_none y), ← bit_div]
        rw [form] at c
        split_ifs at c
        cases c
        rfl
    · rw [if_neg a]
      refine .of_zero fun ω => ite_eq_right_iff.2 fun c => ?_
      rw [none' ω fun d => a ⟨d, c⟩]
      exact bit_zero _
  | theta u l e =>
    have late : 21 ≤ D.times.theta - 1 := by simp only [hT, schedule]; omega
    have six := bits_le u
    change Holds (world D F B) (D.times.theta - 1) _ _ fun ω : Case D => bit (((digitAt D.batch ω.s.r ω.x.shown u
      (l / (D.lay u.1).slots) (l % (D.lay u.1).slots)).map (ω.x.link u (l / (D.lay u.1).slots) (l % (D.lay u.1).slots))).getD 0) e
    simp only [Plan.opens]
    split_ifs with a
    · refine (Holds.route (W := world D F B) (reads_digitAt u _ _) (fun ω l e => (digitAt_lt e).2.trans_le (hb.1 _ ω.fits (.digit u)))
        fun l' hl => (((hp u.1 _ a.1).2 _ (Nat.mod_lt _ (D.lay u.1).pos)).1 _).add (hd u l' hl e (by omega))).le.congr fun ω => ?_
      cases digitAt D.batch ω.s.r ω.x.shown u _ _ with
      | none => exact bit_zero _
      | some y => exact (congrFun (bit_num ..) _).trans (if_pos a.2)
    · refine .of_zero fun ω => ?_
      cases c : digitAt D.batch ω.s.r ω.x.shown u _ _ with
      | none => exact bit_zero _
      | some y => exact (congrFun (bit_num ..) _).trans (if_neg fun d => a ⟨(digitAt_lt c).1.trans_le (hb.2.2 _ ω.fits _), d⟩)
include hT hb thin hp in
theorem gives_ok (y) : Holds (world D F B) D.times.depth B' ((plan D b).gives made' y)
    fun ω => D.value ((computed ω.x).cut D.batch ω.s.r (ω.x.opened.Gives D.batch 0 ω.s.r)) .bit y := by
  have wide := wide_le thin
  have gate (P i) {a} {g : Case D → Bit} (hg : i < D.parts b P → Holds (world D F B) D.times.depth B' a g) :
      Holds (world D F B) D.times.depth B' ((plan D b).given P i a) fun ω => if ω.x.opened.Gives D.batch 0 ω.s.r P i then g ω else 0 := by
    unfold Plan.given
    split_ifs with c
    · exact ((hg c).when (reads_gives P i)).le ⟨by simp only [hT, schedule]; omega, le_rfl⟩
    · exact .of_zero fun ω => if_neg fun d => c (d.1.1.trans_le (hb.2.2 _ ω.fits P))
  have slot (P) (l : Fin D.n) (a : l / (D.lay P).slots < D.parts b P) := (hp P _ a).2 _ (Nat.mod_lt l (D.lay P).pos)
  have cut (ω : Case D) (P) (l : Fin D.n) {f : ExactSeeds.Slot → Bit} (hf : f ⟨0, 0, 0, 0, 0, 0⟩ = 0) :
      f (((computed ω.x).cut D.batch ω.s.r (ω.x.opened.Gives D.batch 0 ω.s.r)).slot (l / (D.lay P).slots) P (l % (D.lay P).slots)) =
        if ω.x.opened.Gives D.batch 0 ω.s.r P (l / (D.lay P).slots) then
          f (ω.x.slot P (l / (D.lay P).slots) (l % (D.lay P).slots)) else 0 := by
    simp only [Handed.cut, computed, Nat.mod_lt _ (D.lay P).pos, and_true]
    split_ifs
    exacts [rfl, hf]
  cases y with
  | w1 l e =>
    have lt : l.val % 1536 < 6 * 256 := Nat.mod_lt _ (by decide)
    refine (gate .low (l / 1536) fun a => (((hp _ _ a).1 _ lt).2.2 rfl lt e e.2).le
      ⟨by simp only [hT, schedule]; omega, by omega⟩).congr fun ω => ?_
    simp only [Design.value, Handed.cut, computed]
    split_ifs
    · rw [Run.w1, ZMod.val_natCast, Nat.mod_eq_of_lt (b := 16) (num_lt 4 _), bit_num]
      exact if_pos e.2
    · exact bit_zero _
  | table P l high k =>
    cases high
    · exact (gate P _ fun a => (slot P l a).2.2.1 k).congr fun ω => cut ω P l (f := (·.B k)) rfl
    · exact (gate P _ fun a => (slot P l a).2.1 k k.2).congr fun ω => cut ω P l (f := (·.A k)) rfl
  | lam P l => exact (gate P _ fun a => (slot P l a).2.2.2).congr fun ω => cut ω P l (f := (·.lam)) rfl
  | part f i t => cases f <;> exact .zero
  | gate | vector | zeta => exact .zero
end ExactSeeds.Prep.Wired
