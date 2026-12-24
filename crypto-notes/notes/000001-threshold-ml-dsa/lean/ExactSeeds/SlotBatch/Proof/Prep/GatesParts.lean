import ExactSeeds.SlotBatch.Proof.Prep.GatesLines
import ExactSeeds.Prep.Proof.GatesSort
/-! # Gates for the parts of a slot: flags, payloads and test slots -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Gates
open Classical Finset Batch Lines
open Common hiding shown
open Proof.Table (lineAt_lt)
open ExactSeeds.Prep.Gates
open ExactSeeds.Prep.Sizes (sorting schedule)
open SlotBatch.Proof.Batch (byStock_some)
open scoped BigOperators

/-- The signal of the line that a public value names in a set, or 0. -/
theorem routeIn {W : World} {S : Finset (Gate W)} {τ : ℕ} {α : Type} {o : W.Ω → Option α} (ho : W.Public τ o) {A : Finset α}
    (hn : ∀ ω l, o ω = some l → l ∈ A) {g : W.Ω → α → Bit} (hg : ∀ l ∈ A, Known S τ (g · l)) :
    Known S τ fun ω => (o ω).elim 0 (g ω) :=
  .select ho (insertNone A) (fun ω => mem_insertNone.2 fun l h => hn ω l h) (g := fun y ω => y.elim 0 (g ω)) fun
    | none, _ => .zero
    | some l, h => hg l (some_mem_insertNone.1 h)

variable {N : ℕ} {D : Design N} {b : Stock → ℕ} {Λ : D.Pattern} {r : BatchReq N} {s : D.base.σ} {S : Finset (Gate (here Λ r s))}
section Slots
variable (drops : Λ.Drops) (steady : Λ.Steady)
include steady in
theorem line_eq (r r' : BatchReq N) : Λ.line r' = Λ.line r := by
  unfold Design.Pattern.line
  rw [(steady r' r).2.1, (steady r' r).2.2]
include drops steady
/-- All lines of a rounding or a mask lie in the slot of their part, since some request holds each of them. -/
theorem round_slot (i : ℕ) {t : ℕ} (ht : t < 1536) : Λ.line r .round (1536 * i + t) = Λ.part r .low i := by
  have := drops.rounds ⟨∅, none, 0, 0, 0, List.replicate (i + 1) default⟩ (1536 * i + t) (by
    simp only [Design.count, List.length_replicate]; omega)
  rwa [line_eq steady r, (steady _ r).1, show (1536 * i + t) / 1536 = i by omega] at this
theorem mask_slot (P : Part) (i : ℕ) {j : ℕ} (hj : j < (D.lay P).slots) :
    Λ.line r (.mask P) ((D.lay P).slots * i + j) = Λ.part r P i := by
  have := drops.masks ⟨∅, none, i + 1, i + 1, 0, List.replicate (i + 1) default⟩ P ((D.lay P).slots * i + j) (by
    have : made (N := N) ⟨∅, none, i + 1, i + 1, 0, List.replicate (i + 1) default⟩ P = i + 1 := by cases P <;> simp [made]
    rw [Design.count, this, Nat.mul_succ]; omega)
  rwa [line_eq steady r, (steady _ r).1, Nat.mul_add_div (D.lay P).pos, Nat.div_eq_of_lt hj, add_zero] at this
theorem nonce_slot {r' top P i t l} (h : lineAt D.batch r' top P i t = some l) : Λ.line r .nonce l = Λ.part r P i := by
  unfold lineAt at h
  split_ifs at h
  rw [show (D.batch.fill r').get = _ from drops.nonces r'] at h
  rw [← line_eq steady r r', ← (steady r' r).1]
  exact (byStock_some h).2.2.2
theorem digit_slot {r' shown u i j l} (h : digitAt D.batch r' shown u i j = some l) :
    Λ.line r (.digit l.1) l.2 = Λ.part r u.1 i := by
  unfold digitAt at h
  split_ifs at h
  obtain ⟨m, k, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [show (D.batch.seat r').get = _ from drops.digits r'] at k
  rw [← line_eq steady r r', ← (steady r' r).1]
  exact congrArg Prod.fst (byStock_some k).2.2.2
end Slots

variable (hT : D.times = schedule D.k D.sortRounds) (hN : D.Narrow) (hb : D.Within b) (h : Lined S) (drops : Λ.Drops)
  (steady : Λ.Steady)
/-- The flags and payloads of part `i` are known, and the digits of the high bits of an attempt are gates. -/
def Placed (T : Finset (Gate (here Λ r s))) (P : Part) (i : ℕ) : Prop := (Flat T (88 + D.k) fun ω => ω.x.flag P i) ∧
  (∀ p, ∀ e < 11, Known T (88 + D.k + 5) fun ω => ω.x.pay P i p e) ∧
  (P = .low → ∀ t, ∀ e < 4, Single T (88 + D.k + 5) fun ω => (ω.x.mid i t).w1 (ω.x.mid i t).z e)
include hT hN h drops steady in
theorem rounded {i : ℕ} (m : Λ.part r .low i = s) : Builds S (1536 • (40, 46)) (Placed · .low i) := by
  have line (t) (ht : t < 1536) : Skew S 49 fun ω => bit (D.line ω.s.r ω.v .round (1536 * i + t)) := by
    simpa [hT, schedule, Stock.family] using h .round _ ((round_slot drops steady i ht).trans m)
  refine (Builds.each 1536 fun t ht => rounding hN.1 hN.2.1 (line t ht)).imp fun T _ k =>
    ⟨fun t => ?_, fun t e _ => ?_, fun _ t e he => ((k t t.2).2.1 e he).up Subset.rfl (by omega)⟩
  · by_cases a : t < 6 * 256
    exacts [((k t a).1.mono (by omega)).congr fun ω => dif_pos a, .of_zero fun ω => dif_neg a]
  · by_cases a : t < 6 * 256
    exacts [(((k t a).2.2 e).mono (by omega)).congr fun ω => congrFun (dif_pos a) e, .of_zero fun ω => congrFun (dif_neg a) e]
include hT hb drops steady in
theorem flagged (hd : ∀ l ∈ mine b Λ r s .nonce, ∀ e < 20, Known S 44 fun ω => ω.x.digits l e) {P : Part} (hP : P ≠ .low) {i : ℕ}
    (m : Λ.part r P i = s) : Builds S ((P.width * P.height) • (9, 9)) (Placed · P i) := by
  have pub (t) : (here Λ r s).Public 47 fun ω => lineAt D.batch ω.s.r ω.x.top P i t := by
    simpa [hT, schedule] using public_lineAt (z := ⟨Λ.group r, s⟩) P i t
  have route (t) {g : Case D → ℕ → Bit} (hg : ∀ l ∈ mine b Λ r s .nonce, Known S 47 (g · l)) :
      Known S 47 fun ω => (lineAt D.batch ω.s.r ω.x.top P i t).elim 0 (g ω) :=
    routeIn (pub t) (fun ω l e => mem_filter.2 ⟨mem_range.2 ((lineAt_lt e).trans_le (hb _ ω.fits .nonce)),
      (nonce_slot drops steady e).trans m⟩) hg
  have flag (ω : Case D) : ω.x.flag P i = ω.x.part (fun l => agree (ω.x.digits l) 9 19) P i := by cases P <;> first | rfl | cases hP rfl
  have pay (ω : Case D) : ω.x.pay P i = ω.x.part (fun l => noncePay (ω.x.digits l)) P i := by cases P <;> first | rfl | cases hP rfl
  refine (Builds.each _ fun t _ => agrees (W := here Λ r s) (τ := 47)
    (x := fun ω e => (lineAt D.batch ω.s.r ω.x.top P i t).elim 0 (ω.x.digits · e)) 9 10 fun e he =>
      (route t fun l hl => (hd l hl _ (by omega)).mono (by omega)).mono (by omega)).imp fun T sub k =>
      ⟨fun t => ?_, fun t e _ => ?_, fun e => absurd e hP⟩
  · by_cases a : t < P.width * P.height
    · refine ((Known.ite ((pub t).mono (by omega) |>.map (· = none)) .zero (k t a)).mono (by omega)).congr fun ω => ?_
      refine (congrFun (flag ω) t).trans ?_
      change (lineAt D.batch ω.s.r ω.x.top P i t).elim _ _ = _
      cases lineAt D.batch ω.s.r ω.x.top P i t <;> simp
    · exact .of_zero fun ω => (congrFun (flag ω) t).trans (congrArg (Option.elim · 0 _) (if_neg fun c => a c.2))
  · refine (((route t (g := fun ω l => noncePay (ω.x.digits l) e) fun l hl => .cond
      (fun c => (hd l hl e (by omega)).mono (by omega)) fun _ => .cond (fun _ => (hd l hl 19 (by omega)).mono (by omega))
        fun _ => .zero).up sub).mono (by omega)).congr fun ω => ?_
    rw [pay]
    change (lineAt D.batch ω.s.r ω.x.top P i t).elim (0 : ℕ → Bit) _ e = _
    cases lineAt D.batch ω.s.r ω.x.top P i t <;> rfl

/-- The places, tables and marks of the slots of part `i` are known. -/
def Slotted (T : Finset (Gate (here Λ r s))) (P : Part) (i : ℕ) : Prop := ∀ j < (D.lay P).slots,
  (Flat T (D.times.theta - 1) fun ω => (D.lay P).place (ω.x.flag P i) j) ∧ (Flat T D.times.depth fun ω => (ω.x.slot P i j).A) ∧
    (Flat T D.times.depth fun ω => (ω.x.slot P i j).B) ∧ Known T D.times.depth fun ω => (ω.x.slot P i j).lam
include hT hN h drops steady in
theorem slots {P : Part} {i : ℕ} (m : Λ.part r P i = s) (hp : Placed S P i) :
    Builds S (sorting (D.lay P) + (D.lay P).slots • (106, 106)) (Slotted · P i) := by
  have line (j) (hj : j < (D.lay P).slots) : Skew S 1 fun ω => bit (D.line ω.s.r ω.v (.mask P) ((D.lay P).slots * i + j)) := by
    simpa [hT, schedule, Stock.family] using h (.mask P) _ ((mask_slot drops steady P i hj).trans m)
  have le : ExactSeeds.Prep.Sizes.sortRounds (D.lay P) ≤ D.sortRounds := le_sup (f := fun P => ExactSeeds.Prep.Sizes.sortRounds (D.lay P)) (mem_univ P)
  have pos : 13 ≤ ExactSeeds.Prep.Sizes.sortRounds (D.lay P) := Nat.le_add_left ..
  refine (slotted (W := here Λ r s) (D.lay P) (P = .low) (x := fun ω j => D.line ω.s.r ω.v (.mask P) ((D.lay P).slots * i + j)) hp.1 hp.2.1
    (fun j hj => (line j hj).mono (by omega)) fun ω j => small_le hN ω.s.r ω.v rfl _).imp fun T _ k j hj => ?_
  obtain ⟨k₁, k₂, k₃, k₄⟩ := k j hj
  have number (ω : Case D) : ω.x.number P i j = fold 10 3 (D.line ω.s.r ω.v (.mask P) ((D.lay P).slots * i + j) +
      payNumber ((D.lay P).got (ω.x.flag P i) (ω.x.pay P i) j) +
      @ite _ (P = .low) (propDecidable _) (1 + (D.lay P).got (ω.x.flag P i) (ω.x.pay P i) j 9).val 0) := by
    simp only [Run.number]
    split_ifs <;> rfl
  rw [hT]
  simp only [schedule]
  refine ⟨k₁.mono (by omega), fun e => ?_, fun e => ?_, k₄.mono (by omega)⟩
  · exact (Known.cond (p := e < 34) (fun _ => (k₂ e).mono (by omega)) fun _ => .zero).congr fun ω => by simp only [← number]; rfl
  · exact (Known.cond (p := e < 32) (fun _ => (k₃ e).mono (by omega)) fun _ => .zero).congr fun ω => by simp only [← number]; rfl
variable (b Λ r s) in
/-- The parts of a kind in the slot. -/
abbrev parts (P : Part) : Finset ℕ := {i ∈ range (b (.mask P) / (D.lay P).slots) | Λ.part r P i = s}
include hT hN hb h drops steady in
/-- All parts of the slot. -/
theorem allParts (hd : ∀ l ∈ mine b Λ r s .nonce, ∀ e < 20, Known S 44 fun ω => ω.x.digits l e) : Builds S
    (∑ P, #(parts b Λ r s P) • ((P.width * P.height) • (if P = .low then (40, 46) else (9, 9)) + sorting (D.lay P) +
      (D.lay P).slots • (106, 106))) fun T => ∀ P, ∀ i ∈ parts b Λ r s P, Placed T P i ∧ Slotted T P i := by
  refine .univ fun P => (Builds.all _ fun i hi => ?_).mono (sum_const _).le
  have m := (mem_filter.1 hi).2
  rw [add_assoc]
  refine Builds.seq ?_ fun T sub => slots hT hN (fun c l e => (h c l e).up sub) drops steady m
  split_ifs with e
  · subst e
    exact rounded hT hN h drops steady m
  · exact flagged hT hb drops steady hd e m
include hb in
/-- Each part that is made has its mask lines under the bound. -/
theorem made_mem (ω : Case D) {P : Part} {i : ℕ} (m : Λ.part r P i = s) (hi : i < made ω.s.r P) : i ∈ parts b Λ r s P :=
  mem_filter.2 ⟨mem_range.2 ((Nat.le_div_iff_mul_le (D.lay P).pos).2
    ((mul_comm ..).trans_le ((Nat.mul_le_mul_left _ hi).trans (hb _ ω.fits (.mask P))))), m⟩
end ExactSeeds.SlotBatch.Prep.Gates
