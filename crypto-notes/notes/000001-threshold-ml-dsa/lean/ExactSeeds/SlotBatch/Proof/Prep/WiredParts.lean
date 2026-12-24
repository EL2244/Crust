import ExactSeeds.SlotBatch.Proof.Prep.WiredWorld
import ExactSeeds.SlotBatch.Proof.Prep.WiredRound
import ExactSeeds.Prep.Proof.WiredSort
/-! # The written parts of a slot: flags, payloads and test slots -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Wired
open Classical Finset Batch Lines
open Common hiding shown
open ExactSeeds.Prep.Wiring
open ExactSeeds.Prep.Sizes (sorting schedule)
open Gates (Case small_le round_slot mask_slot nonce_slot)
open Proof.Table (lineAt_lt)
open scoped BigOperators

variable {N : ℕ} {D : Design N} {Λ : D.Pattern} {b : Stock → ℕ} {r : BatchReq N} {s : D.base.σ}
  {F : ℕ → ExactSeeds.Prep.Wiring.Gate (Plan.View N) (In D.n D.ι)} {B B' L : ℕ}
variable (hT : D.times = schedule D.k D.sortRounds) (hN : D.Narrow) (hb : D.Whole b) (drops : Λ.Drops) (steady : Λ.Steady) (thin : D.Thin L B B')
variable {line : Stock → ℕ → (plan D Λ b r).Bits} (h : Lined D Λ b r s F B L line) {nonce : ℕ → (plan D Λ b r).Bits × (plan D Λ b r).Sum}
variable (hd : ∀ l < b .nonce, Λ.line r .nonce l = s → ∀ e < 20, Holds (world D Λ r s F B) 44 (2 * L + 1) ((nonce l).1 e) fun ω => ω.x.digits l e)
variable (Λ r s F B L) in
/-- The flag, the payload and the high bits at place `t` of part `i`. -/
def Placed (P : Part) (i t : ℕ) (x : Spot (Plan.View N) (In D.n D.ι)) : Prop :=
  Holds (world D Λ r s F B) (88 + D.k) 1 x.flag (fun ω => ω.x.flag P i t) ∧
  (∀ e < 11, Holds (world D Λ r s F B) (88 + D.k + 5) (2 * L + 3) (x.pay e) fun ω => ω.x.pay P i t e) ∧
  (P = .low → ∀ ht : t < 6 * 256, ∀ e < 4,
    Holds (world D Λ r s F B) (88 + D.k + 5) 1 (x.w1 e) (fun ω => (ω.x.mid i ⟨t, ht⟩).w1 (ω.x.mid i ⟨t, ht⟩).z e) ∧ Single (x.w1 e))
include hT hN hb drops steady thin h hd in
theorem place_ok {P : Part} {i t : ℕ} (hi : i < b (.mask P) / (D.lay P).slots) (m : Λ.part r P i = s) (ht : t < P.width * P.height) :
    Builds (world D Λ r s F B) ((plan D Λ b r).place line nonce P i t) (Placed Λ r s F B L P i t) := by
  obtain ⟨-, cap, -⟩ := thin
  unfold Plan.place
  split_ifs with low
  · subst low
    change t < 6 * 256 at ht
    have lt : 1536 * i + t < b .round := by have := hb.2; omega
    have l : Skew (world D Λ r s F B) 49 L (line .round (1536 * i + t)) fun ω => bit (D.line ω.s.r ω.v .round (1536 * i + t)) := by
      simpa [hT, schedule, Stock.family] using h .round _ lt ((round_slot drops steady i ht).trans m)
    refine (firstSteps_ok hN.1 hN.2.1 l cap).bind fun y hy => (lastSteps_ok hy (by change _ ≤ B; omega)).imp fun x k =>
      ⟨k.1.le.congr fun ω => dif_pos ht, fun e _ => ?_, fun _ _ e he => ⟨(k.2.1 e he).1.le, (k.2.1 e he).2⟩⟩
    exact (k.2.2 e).le.congr fun ω => congrFun (dif_pos ht) e
  · have top : D.times.top + 2 = 47 := by rw [hT]; rfl
    have route (e) (he : e < 20) : Holds (world D Λ r s F B) 47 (2 * L + 1) (.route (D.times.top + 2) (b .nonce)
        (fun v => (plan D Λ b r).lineOf v P i t) fun l => if Λ.line r .nonce l = Λ.part r P i then (nonce l).1 e else 0)
        fun ω => (lineAt D.batch ω.s.r ω.x.top P i t).elim 0 (ω.x.digits · e) :=
      ((Holds.route (W := world D Λ r s F B) (reads_lineAt (b := b) drops steady P i t)
        (fun ω l c => (lineAt_lt c).trans_le (hb.1 _ ω.fits .nonce)) fun l hl => .cond (fun c => hd l hl (c.trans m) e he) fun _ => .zero).le
          ⟨by omega, le_rfl⟩).congr fun ω => by
        cases c : lineAt D.batch ω.s.r ω.x.top P i t with
        | none => rfl
        | some l => exact (if_pos (nonce_slot drops steady c)).symm
    have flag (ω : Case D) : ω.x.flag P i = ω.x.part (fun l => agree (ω.x.digits l) 9 19) P i := by
      cases P <;> first | rfl | cases low rfl
    have pay (ω : Case D) : ω.x.pay P i = ω.x.part (fun l => noncePay (ω.x.digits l)) P i := by cases P <;> first | rfl | cases low rfl
    refine (agrees_ok (W := world D Λ r s F B) (τ := 47) (m := 2 * L + 1)
      (u := fun ω e => (lineAt D.batch ω.s.r ω.x.top P i t).elim 0 (ω.x.digits · e)) 9 10
      (fun e he => (route (9 + e) (by omega)).le) (by change _ ≤ B ∧ _ ≤ B; omega)).bind fun f hf =>
        .pure ⟨?_, fun e _ => ?_, fun c => absurd c low⟩
    · refine ((hf.when (c := fun ω : Case D => lineAt D.batch ω.s.r ω.x.top P i t ≠ none) fun τ hs ω =>
        congrArg (· ≠ none) (reads_lineAt (b := b) (s := s) (F := F) (B := B) drops steady P i t τ hs ω)).le ⟨by omega, le_rfl⟩).congr fun ω => ?_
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
theorem place_cost (P : Part) (i t : ℕ) : Costs ((plan D Λ b r).place line nonce P i t) (if P = .low then (40, 46) else (9, 9)) := by
  unfold Plan.place
  split_ifs
  exacts [((firstSteps_cost hN.1 hN.2.1 _).bind fun y => lastSteps_cost y).mono (by decide), (agrees_cost 9 10).last]

variable (Λ r s F B B' L) in
/-- The places, tables and marks of the test slots of part `i`. -/
def Slotted (P : Part) (i : ℕ) (x : ℕ → ExactSeeds.Prep.Wiring.Slot (Plan.View N) (In D.n D.ι)) : Prop := ∀ j < (D.lay P).slots,
  (Flat (world D Λ r s F B) (D.times.theta - 1) (B' - (3 * L + 2)) (x j).place fun ω => (D.lay P).place (ω.x.flag P i) j) ∧
    (∀ k < 34, Holds (world D Λ r s F B) D.times.depth B' ((x j).high k) fun ω => (ω.x.slot P i j).A k) ∧
    (Flat (world D Λ r s F B) D.times.depth B' (below 32 (x j).low) fun ω => (ω.x.slot P i j).B) ∧
    Holds (world D Λ r s F B) D.times.depth B' (x j).lam fun ω => (ω.x.slot P i j).lam
include hT hN hb drops steady thin h hd in
theorem whole_ok {P : Part} {i : ℕ} (hi : i < b (.mask P) / (D.lay P).slots) (m : Λ.part r P i = s) :
    Builds (world D Λ r s F B) ((plan D Λ b r).whole line nonce P i) fun x =>
      (∀ t < P.width * P.height, Placed Λ r s F B L P i t (x.1 t)) ∧ Slotted Λ r s F B B' L P i x.2 := by
  have le : ExactSeeds.Prep.Sizes.sortRounds (D.lay P) ≤ D.sortRounds :=
    le_sup (f := fun P => ExactSeeds.Prep.Sizes.sortRounds (D.lay P)) (mem_univ P)
  have pos : 13 ≤ ExactSeeds.Prep.Sizes.sortRounds (D.lay P) := Nat.le_add_left ..
  have far (ω : Case D) {t} (a : ¬ t < P.width * P.height) : ω.x.flag P i t = 0 ∧ ω.x.pay P i t = 0 := by
    cases P
    · exact ⟨dif_neg a, dif_neg a⟩
    all_goals exact ⟨congrArg (Option.elim · 0 _) (if_neg fun c => a c.2), congrArg (Option.elim · 0 _) (if_neg fun c => a c.2)⟩
  have mask (j) (hj : j < (D.lay P).slots) : Skew (world D Λ r s F B) (88 + D.k) L (line (.mask P) ((D.lay P).slots * i + j))
      fun ω => bit (D.line ω.s.r ω.v (.mask P) ((D.lay P).slots * i + j)) := by
    have a : (i + 1) * (D.lay P).slots ≤ b (.mask P) := (Nat.le_div_iff_mul_le (D.lay P).pos).1 hi
    refine (h (.mask P) _ (by rw [add_mul, mul_comm] at a; omega) ((mask_slot drops steady P i hj).trans m)).le ⟨?_, le_rfl⟩
    simp only [hT, schedule, Stock.family, reduceCtorEq, if_false]
    omega
  obtain ⟨-, c₁, c₂, c₃⟩ := id thin
  obtain ⟨c₃, c₄, c₅⟩ := c₃ P
  refine (Builds.upTo' _ fun t ht => place_ok hT hN hb drops steady thin h hd hi m ht).bind fun x hx =>
    (slots_ok (W := world D Λ r s F B) (τ := 88 + D.k) (m' := 2 * L + 3) (D.lay P) (P = .low) (f := fun ω => ω.x.flag P i)
      (g := fun ω => ω.x.pay P i) (fun t => ?_) (fun t e he => ?_) mask (fun ω j => small_le hN ω.s.r ω.v rfl _)
      ⟨by change _ ≤ B; omega, by change _ ≤ B; omega, c₂, c₃, c₄⟩).bind fun y k => .pure ⟨hx.1, fun j hj => ?_⟩
  · by_cases a : t < P.width * P.height
    · exact (hx.1 t a).1
    · rw [hx.2 t (not_lt.1 a)]
      exact .of_zero fun ω => (far ω a).1
  · by_cases a : t < P.width * P.height
    · exact (hx.1 t a).2.1 e he
    · rw [hx.2 t (not_lt.1 a)]
      exact .of_zero fun ω => congrFun (far ω a).2 e
  obtain ⟨k₁, k₂, k₃, k₄⟩ := k j hj
  have number (ω : Case D) : ω.x.number P i j = fold 10 3 (D.line ω.s.r ω.v (.mask P) ((D.lay P).slots * i + j) +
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
theorem whole_cost (P : Part) (i : ℕ) : Costs ((plan D Λ b r).whole line nonce P i)
    ((P.width * P.height) • (if P = .low then (40, 46) else (9, 9)) + sorting (D.lay P) + (D.lay P).slots • (106, 106)) :=
  ((Costs.upTo _ (place_cost hN P i)).bind fun _ => Costs.last (slots_cost _ _ _ _ _)).mono (add_assoc ..).ge
end ExactSeeds.SlotBatch.Prep.Wired
