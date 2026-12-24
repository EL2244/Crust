import ExactSeeds.Prep.Proof.WiredWorld
import ExactSeeds.Prep.Proof.WiredRound
import ExactSeeds.Prep.Proof.WiredSort
/-! # The written parts of a batch: flags, payloads and slots -/
noncomputable section
namespace ExactSeeds.Prep.Wired
open Classical Finset Batch Lines Sizes Wiring
open Common hiding shown
open Gates (Case small_le)
open Proof.Table (lineAt_lt)
open scoped BigOperators

variable {N : ℕ} {D : Design N} {b : Stock → ℕ} {F : ℕ → Wiring.Gate (Plan.View N) (In D.n D.ι)} {B B' L : ℕ}
variable (hT : D.times = schedule D.k D.sortRounds) (hN : D.Narrow) (hb : D.Whole b) (thin : D.Thin L B B')
variable {line : Stock → ℕ → (plan D b).Bits} (h : Lined D b F B L line) {nonce : ℕ → (plan D b).Bits × (plan D b).Sum}
variable (hd : ∀ l < b .nonce, ∀ e < 20, Holds (world D F B) 44 (2 * L + 1) ((nonce l).1 e) fun ω => ω.x.digits l e)
variable (F B L) in
/-- The flag, the payload and the high bits at place `t` of part `i`. -/
def Placed (P : Part) (i t : ℕ) (x : Spot (Plan.View N) (In D.n D.ι)) : Prop :=
  Holds (world D F B) (88 + D.k) 1 x.flag (fun ω => ω.x.flag P i t) ∧
  (∀ e < 11, Holds (world D F B) (88 + D.k + 5) (2 * L + 3) (x.pay e) fun ω => ω.x.pay P i t e) ∧
  (P = .low → ∀ ht : t < 6 * 256, ∀ e < 4,
    Holds (world D F B) (88 + D.k + 5) (2 * L + 3) (x.w1 e) fun ω => (ω.x.mid i ⟨t, ht⟩).w1 (ω.x.mid i ⟨t, ht⟩).z e)
include hT hN hb thin h hd in
theorem spot_ok {P : Part} {i t : ℕ} (hi : i < D.parts b P) (ht : t < P.width * P.height) :
    Builds (world D F B) ((plan D b).spot line nonce P i t) (Placed F B L P i t) := by
  obtain ⟨-, cap, -⟩ := thin
  unfold Plan.spot
  split_ifs with low
  · subst low
    change t < 6 * 256 at ht
    have lt : 1536 * i + t < b .round := by have := hb.2.1; omega
    have l : Skew (world D F B) 49 L (line .round (1536 * i + t)) fun ω => bit (D.line ω.v .round (1536 * i + t)) := by
      simpa [hT, schedule, Stock.family] using h .round _ lt
    refine (rounding_ok hN.1 hN.2.1 l cap).imp fun x k => ⟨k.1.le.congr fun ω => dif_pos ht, fun e _ => ?_, fun _ _ e he => (k.2.1 e he).le⟩
    exact (k.2.2 e).le.congr fun ω => congrFun (dif_pos ht) e
  · have top : D.times.top + 2 = 47 := by rw [hT]; rfl
    have route (e) (he : e < 20) := (Holds.route (W := world D F B) (reads_lineAt (b := b) P i t) (f := fun ω l => ω.x.digits l e)
      (fun ω l c => (lineAt_lt c).trans_le (hb.1 _ ω.fits .nonce)) fun l hl => hd l hl e he).le (τ' := 47) ⟨by omega, le_rfl⟩
    have flag (ω : Case D) : ω.x.flag P i = ω.x.part (fun l => agree (ω.x.digits l) 9 19) P i := by
      cases P <;> first | rfl | cases low rfl
    have pay (ω : Case D) : ω.x.pay P i = ω.x.part (fun l => noncePay (ω.x.digits l)) P i := by cases P <;> first | rfl | cases low rfl
    refine (agrees_ok (W := world D F B) (τ := 47) (m := 2 * L + 1) (u := fun ω e => (lineAt D.batch ω.s.r ω.x.top P i t).elim 0 (ω.x.digits · e)) 9 10
      (fun e he => (route (9 + e) (by omega)).le) (by change _ ≤ B ∧ _ ≤ B; omega)).bind fun f hf =>
        .pure ⟨?_, fun e _ => ?_, fun c => absurd c low⟩
    · refine ((hf.when (c := fun ω : Case D => lineAt D.batch ω.s.r ω.x.top P i t ≠ none) fun s hs ω =>
        congrArg (· ≠ none) (reads_lineAt (b := b) (F := F) (B := B) P i t s hs ω)).le ⟨by omega, le_rfl⟩).congr fun ω => ?_
      refine (congrFun (flag ω) t).trans ?_
      change (lineAt D.batch ω.s.r ω.x.top P i t).elim _ _ = _
      cases lineAt D.batch ω.s.r ω.x.top P i t <;> simp
    · refine (Holds.cond (fun c => (route e (by omega)).le) fun _ => .cond (fun _ => (route 19 (by omega)).le) fun _ => .zero).congr
        fun ω => ?_
      rw [pay]
      change (lineAt D.batch ω.s.r ω.x.top P i t).elim (0 : ℕ → Bit) _ e = _
      cases lineAt D.batch ω.s.r ω.x.top P i t
      exacts [by simp, rfl]
include hN in
theorem spot_cost (P : Part) (i t : ℕ) : Costs ((plan D b).spot line nonce P i t) (if P = .low then (40, 42) else (9, 9)) := by
  unfold Plan.spot
  split_ifs
  exacts [rounding_cost hN.1 hN.2.1 _, (agrees_cost 9 10).last]

variable (F B B' L) in
/-- The places, tables and marks of the slots of part `i`. -/
def Slotted (P : Part) (i : ℕ) (x : ℕ → Wiring.Slot (Plan.View N) (In D.n D.ι)) : Prop := ∀ j < (D.lay P).slots,
  (Flat (world D F B) (D.times.theta - 1) (B' - (3 * L + 2)) (x j).place fun ω => (D.lay P).place (ω.x.flag P i) j) ∧
    (∀ k < 34, Holds (world D F B) D.times.depth B' ((x j).high k) fun ω => (ω.x.slot P i j).A k) ∧
    (Flat (world D F B) D.times.depth B' (below 32 (x j).low) fun ω => (ω.x.slot P i j).B) ∧
    Holds (world D F B) D.times.depth B' (x j).lam fun ω => (ω.x.slot P i j).lam
include hT hN hb thin h hd in
theorem part_ok {P : Part} {i : ℕ} (hi : i < D.parts b P) : Builds (world D F B) ((plan D b).part line nonce P i) fun x =>
    (∀ t < P.width * P.height, Placed F B L P i t (x.1 t)) ∧ Slotted F B B' L P i x.2 := by
  have le : Sizes.sortRounds (D.lay P) ≤ D.sortRounds := le_sup (f := fun P => Sizes.sortRounds (D.lay P)) (mem_univ P)
  have pos : 13 ≤ Sizes.sortRounds (D.lay P) := Nat.le_add_left ..
  have far (ω : Case D) {t} (a : ¬ t < P.width * P.height) : ω.x.flag P i t = 0 ∧ ω.x.pay P i t = 0 := by
    cases P
    · exact ⟨dif_neg a, dif_neg a⟩
    all_goals exact ⟨congrArg (Option.elim · 0 _) (if_neg fun c => a c.2), congrArg (Option.elim · 0 _) (if_neg fun c => a c.2)⟩
  have mask (j) (hj : j < (D.lay P).slots) : Skew (world D F B) (88 + D.k) L (line (.mask P) ((D.lay P).slots * i + j))
      fun ω => bit (D.line ω.v (.mask P) ((D.lay P).slots * i + j)) := by
    have a : (i + 1) * (D.lay P).slots ≤ b (.mask P) := (Nat.le_div_iff_mul_le (D.lay P).pos).1 (lt_min_iff.1 hi).1
    refine (h (.mask P) _ (by rw [add_mul, mul_comm] at a; omega)).le ⟨?_, le_rfl⟩
    simp only [hT, schedule, Stock.family, reduceCtorEq, if_false]
    omega
  obtain ⟨-, c₁, c₂, c₃⟩ := id thin
  obtain ⟨c₃, c₄, c₅⟩ := c₃ P
  refine (Builds.upTo' _ fun t ht => spot_ok hT hN hb thin h hd hi ht).bind fun x hx =>
    (slots_ok (W := world D F B) (τ := 88 + D.k) (m' := 2 * L + 3) (D.lay P) (P = .low) (f := fun ω => ω.x.flag P i)
      (g := fun ω => ω.x.pay P i) (fun t => ?_) (fun t e he => ?_) mask (fun ω j => small_le hN ω.v rfl _)
      ⟨by change _ ≤ B; omega, by change _ ≤ B; omega, c₂, c₃, c₄⟩).bind fun s k => .pure ⟨hx.1, fun j hj => ?_⟩
  · by_cases a : t < P.width * P.height
    · exact (hx.1 t a).1
    · rw [hx.2 t (not_lt.1 a)]
      exact .of_zero fun ω => (far ω a).1
  · by_cases a : t < P.width * P.height
    · exact (hx.1 t a).2.1 e he
    · rw [hx.2 t (not_lt.1 a)]
      exact .of_zero fun ω => congrFun (far ω a).2 e
  obtain ⟨k₁, k₂, k₃, k₄⟩ := k j hj
  have number (ω : Case D) : ω.x.number P i j = fold 10 3 (D.line ω.v (.mask P) ((D.lay P).slots * i + j) +
      payNumber ((D.lay P).got (ω.x.flag P i) (ω.x.pay P i) j) +
      if P = .low then (1 + (D.lay P).got (ω.x.flag P i) (ω.x.pay P i) j 9).val else 0) := rfl
  have wide : spread (D.lay P) ≤ (2 * (D.lay P).size + 24) * spread (D.lay P) := Nat.le_mul_of_pos_left _ (by omega)
  rw [hT]
  simp only [schedule]
  refine ⟨k₁.le, fun e he => (k₂ e).le.congr fun ω => ?_, fun e => ?_, k₄.le⟩
  · simp only [← number]
    exact if_pos he
  · exact (Holds.cond (p := e < 32) (fun _ => (k₃ e).le) fun _ => .zero).congr fun ω => by simp only [← number]; rfl
include hN in
theorem part_cost (P : Part) (i : ℕ) : Costs ((plan D b).part line nonce P i)
    ((P.width * P.height) • (if P = .low then (40, 42) else (9, 9)) + sorting (D.lay P) + (D.lay P).slots • (106, 106)) :=
  ((Costs.upTo _ (spot_cost hN P i)).bind fun _ => Costs.last (slots_cost _ _ _ _ _)).mono (add_assoc ..).ge
end ExactSeeds.Prep.Wired
