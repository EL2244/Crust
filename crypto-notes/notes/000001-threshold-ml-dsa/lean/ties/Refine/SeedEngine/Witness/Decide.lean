import Refine.SeedEngine.Witness.Words
import Refine.SeedEngine.Statement.Link
import Refine.SeedEngine.Statement.Parts
import Refine.SeedEngine.Proof.Plan.Facts
/-! # The rules on plans can be decided -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit

deriving instance DecidableEq for program.Ring, program.Unit, program.Use, Family, Cut, Kind, Op, Factors

instance (priority := high) {α : Type} [DecidableEq α] {c : Prop} {i : Decidable c} [j : Decidable c] (x a b : α) :
    Decidable (x = @ite α c i a b) := decidable_of_iff (x = @ite α c j a b) (by rw [Subsingleton.elim i j])
instance (a b : U32) : Decidable (∀ j, a.val.testBit j → b.val.testBit j) :=
  decidable_of_iff (∀ j ∈ List.range 32, a.val.testBit j → b.val.testBit j) ⟨fun h j e => h j (List.mem_range.2 <| by
    by_contra c
    rw [Nat.testBit_lt_two_pow (a.hBounds.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c)))] at e
    cases e) e, fun h j _ => h j⟩
instance (o : Op) : Decidable (∃ r i, o = .Drawn r i) := by
  cases o <;> first | exact isTrue ⟨_, _, rfl⟩ | exact isFalse (by simp)
instance (o : Kind) : Decidable (∃ k, o = .Cut k) := by
  cases o <;> first | exact isTrue ⟨_, rfl⟩ | exact isFalse (by simp)
instance (x y z : Option Usize) (p : Usize → Prop) [DecidablePred p] : Decidable (∃ a o u, x = some a ∧ y = some o ∧ z = some u ∧ p o) :=
  decidable_of_iff (x.isSome ∧ z.isSome ∧ ∃ o ∈ y, p o) (by cases x <;> cases y <;> cases z <;> simp)
instance (r : Ring) : Decidable (PlainRing r) := by unfold PlainRing; infer_instance
instance (o : Op) : Decidable (∃ b, o = .Low b) := by cases o <;> first | exact isTrue ⟨_, rfl⟩ | exact isFalse (by simp)
instance (r : Ring) : Decidable (∃ n, r = .Z n) := by cases r <;> first | exact isTrue ⟨_, rfl⟩ | exact isFalse (by simp)
instance (r : Ring) : Decidable (∃ n, r = .L n) := by cases r <;> first | exact isTrue ⟨_, rfl⟩ | exact isFalse (by simp)
instance (r : Ring) (p : Usize → Prop) [DecidablePred p] : Decidable (∃ n, r = .Z n ∧ p n) := by
  cases r with
  | Z n => exact decidable_of_iff (p n) (by simp)
  | _ => exact isFalse (by simp)
instance (r : Ring) (p : Usize → Prop) [DecidablePred p] : Decidable (∃ n, r = .L n ∧ p n) := by
  cases r with
  | L n => exact decidable_of_iff (p n) (by simp)
  | _ => exact isFalse (by simp)
instance (r : Ring) (p : Usize → Prop) [DecidablePred p] : Decidable (∀ n, r = .L n → p n) := by
  cases r with
  | L n => exact decidable_of_iff (p n) (by simp)
  | _ => exact isTrue (by simp)
instance (r : Ring) : Decidable (WideRing r) := decidable_of_iff
  (((∃ n, r = .Z n ∧ 1 ≤ n.val ∧ n.val ≤ 41) ∨ ∃ n, r = .L n ∧ 1 ≤ n.val ∧ n.val ≤ 41) ∨ r = .P ∨ r = .Six ∨ r = .Large ∨ r = .Large6) (by
    simp only [WideRing, or_and_right, exists_or])
instance (r : Ring) : Decidable (ShortRing r) := by unfold ShortRing; infer_instance
instance (r : Ring) : Decidable (LaneRing r) := by unfold LaneRing; infer_instance
instance (x : Shown) : Decidable (IsPicks x) := by unfold IsPicks; infer_instance
instance (o : Kind) : Decidable (∃ k, o = .Note k) := by
  cases o <;> first | exact isTrue ⟨_, rfl⟩ | exact isFalse (by simp)
instance (o : Op) : Decidable (∀ l p, o ≠ .Pick l p) := by
  cases o <;> first | exact isFalse fun h => h _ _ rfl | exact isTrue (by simp)
instance (x : View) : Decidable (ViewOk x) := by unfold ViewOk; infer_instance
instance (x : Usize) : Decidable (Size x) := by unfold Size; infer_instance
instance (d : Dot) : Decidable (DotOk d) := decidable_of_iff (_ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
instance (priority := high) {c p r : Prop} {i : Decidable c} [j : Decidable c] [Decidable p] [Decidable r] : Decidable (@ite Prop c i p r) :=
  decidable_of_iff (c ∧ p ∨ ¬ c ∧ r) (by by_cases c <;> simp [*])
instance (r : Ring) : Decidable (RingOk r) := by unfold RingOk; infer_instance
instance (n : ℕ) (x : program.Unit) : Decidable (Numbered n x) := by
  cases x with
  | Number b => exact decidable_of_iff (b.val = 2 ∧ n ≤ 16 ∨ b.val = 4 ∧ 16 < n ∧ n ≤ 32 ∨ b.val = 8 ∧ 32 < n) (by
      simp only [Numbered, program.Unit.Number.injEq, exists_eq_left']; split_ifs <;> omega)
  | _ => exact isFalse (by simp [Numbered])
instance (x : program.Unit) : Decidable (∃ n, Numbered n x) :=
  decidable_of_iff (Numbered 0 x ∨ Numbered 17 x ∨ Numbered 33 x) ⟨fun h => h.elim (⟨_, ·⟩) (·.elim (⟨_, ·⟩) (⟨_, ·⟩)), fun ⟨n, b, e, h⟩ => by
    split_ifs at h
    exacts [.inl ⟨b, e, h⟩, .inr (.inl ⟨b, e, h⟩), .inr (.inr ⟨b, e, h⟩)]⟩
instance (r : Ring) (x : program.Unit) : Decidable (FitsUnit r x) := by cases r <;> unfold FitsUnit <;> dsimp only <;> infer_instance
instance (r : Ring) (x : program.Unit) : Decidable (SecondUnit r x) :=
  decidable_of_iff (x = .Up ∧ r = .P ∨ x = .Down ∧ (∃ k, r = .Z k ∧ k.val = 41) ∨ x = .Small ∧ (r = .P ∨ r = .Residue)) (by
    refine or_congr_right (or_congr_left (and_congr_right fun _ => ⟨fun ⟨k, e, h⟩ => e ▸ (Proof.zRing_val (by norm_num)).2 h, fun e => ?_⟩))
    exact ⟨_, e, (Proof.zRing_val (by norm_num)).1 rfl⟩)
instance (o : Op) (p : Usize → Prop) [DecidablePred p] : Decidable (∃ G a, o = .Drawn G a ∧ p G) := by
  cases o with
  | Drawn G a => exact decidable_of_iff (p G) (by simp)
  | _ => exact isFalse (by simp)
variable (P : Plan) (a b c : ℕ) (r : Ring)
instance : Decidable (FromSmall P a) := by unfold FromSmall; infer_instance
instance : Decidable (IsWire P a r b) := by unfold IsWire; infer_instance
instance : Decidable (IsShown P a r b) := by unfold IsShown; infer_instance
instance : Decidable (Feeds P a b) := by unfold Feeds; infer_instance
instance : Decidable (StarOk P r a b c) := decidable_of_iff (let p := (node P c).count.val / 256; IsWire P c r (256 * p) ∧
    ((∃ n, r = .Z n) ∧ 256 ∣ a ∧ IsWire P b r (p * a) ∨ (r = .P ∨ r = .Large) ∧ a ≤ 256 ∧ p ≤ 32 ∧ IsWire P b r (256 * p)))
  ⟨fun h => ⟨_, h⟩, fun ⟨p, h⟩ => by rwa [h.1.2.2, Nat.mul_div_cancel_left _ (by norm_num)]⟩
instance (d : Dot) (x : View) : Decidable (SideOk P r d x) := by unfold SideOk; infer_instance
instance (d : Dot) : Decidable (DotFits P r d) := decidable_of_iff ((r = .Bit ∨ r = .Short) ∧ DotOk d ∧
    (r = .Bit ∧ d.cols.val ≤ 256 ∨ r ≠ .Bit ∧ d.cols.val ≤ 26) ∧ max d.rows.val d.cols.val * d.inner.val * d.outer.val < cap ∧ SideOk P r d d.left)
  (by unfold DotFits; by_cases c : r = .Bit <;> simp [c])
instance (t : Step) : Decidable (WideStep P t) := by unfold WideStep; infer_instance
/-- The bits of the last ring over 2^n in a list, or 1. -/
def bitsIn (l : List Ring) : Usize := l.foldl (fun n x => match x with | .L k => k | _ => n) (u 1)
instance (l : List Ring) : Decidable (∃ n : Usize, 1 ≤ n.val ∧ n.val ≤ 41 ∧ l.Sublist [.K, .F, .L n, .Six, .P26, .Large6]) :=
  decidable_of_iff (1 ≤ (bitsIn l).val ∧ (bitsIn l).val ≤ 41 ∧ l.Sublist [.K, .F, .L (bitsIn l), .Six, .P26, .Large6]) ⟨fun h => ⟨_, h⟩, fun ⟨n, h1, h2, h⟩ => by
    have one : (u 1).val = 1 := rfl
    by_cases m : .L n ∈ l
    · have e : bitsIn l = n := by
        have all : ∀ (k : List Ring) (a : Usize), (∀ j, .L j ∈ k → j = n) → a = n ∨ .L n ∈ k →
            k.foldl (fun n x => match x with | .L k => k | _ => n) a = n := fun k => by
          induction k with
          | nil => exact fun a _ e => by simpa using e
          | cons x k ih =>
            refine fun a f e => ih _ (fun j m => f j (List.mem_cons_of_mem _ m)) ?_
            cases x <;> first | exact .inl (f _ List.mem_cons_self) | simpa using e
        exact all l _ (fun j m => by simpa using h.subset m) (.inr m)
      exact e.symm ▸ ⟨h1, h2, h⟩
    · have s : l.Sublist [.K, .F, .Six, .P26, .Large6] := by simpa [List.erase_of_not_mem m] using h.erase (.L n)
      have e : bitsIn l = u 1 := by
        have all : ∀ k : List Ring, (∀ j, .L j ∉ k) → k.foldl (fun n x => match x with | .L k => k | _ => n) (u 1) = u 1 := fun k => by
          induction k with
          | nil => exact fun _ => rfl
          | cons x k ih =>
            intro f
            cases x <;> first | exact (f _ List.mem_cons_self).elim | exact ih fun j m => f j (List.mem_cons_of_mem _ m)
        exact all l fun j m => by simpa using s.subset m
      exact e.symm ▸ ⟨by rw [one], by rw [one]; omega, s.trans (.cons₂ _ (.cons₂ _ (.cons _ (.refl _))))⟩⟩
instance (f : Form) : Decidable (FormOk P f r a) := by unfold FormOk; infer_instance
instance (t : keys.Terms) : Decidable (Valid t) := by unfold Valid; infer_instance
instance : Decidable (NodeOk P a) := by
  unfold NodeOk
  dsimp only
  cases (node P a).op <;> dsimp only <;> infer_instance
set_option synthInstance.maxSize 4096 in
instance : Decidable (StepOk P a) := by
  unfold StepOk
  dsimp only
  cases (step P a).kind <;> dsimp only <;> infer_instance
/-- modOf with a test that the kernel runs. -/
def modOf' (t : ℕ) : ℕ := if ∃ w ∈ (sides P t).head?, (node P w).ring = .Short then 1 else 0
theorem modOf_eq : modOf P = modOf' P := funext fun _ => by unfold modOf modOf'; congr
instance : Decidable (TiesOk P) := by
  have h : TiesOk P ↔ TiesOk P := .rfl
  conv at h => rhs; unfold TiesOk; rw [modOf_eq]
  exact decidable_of_iff' _ h
instance (k : Kind) : Decidable (IsPlace P a k r b) := by unfold IsPlace; infer_instance
instance : Decidable (IsGiven P a b) := by unfold IsGiven; infer_instance
instance (n : Numbers) : Decidable (NumbersOk P n) := by
  have h : NumbersOk P n ↔ NumbersOk P n := .rfl
  conv at h => rhs; unfold NumbersOk; rw [modOf_eq]
  refine @decidable_of_iff' _ _ h ?_
  cases n.factors <;> dsimp only <;> infer_instance
instance (d : Dealer) (u : Sums) : Decidable (SumsOk P d u) := by unfold SumsOk; infer_instance
instance (d : Dealer) : Decidable (DealerOk P d) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩
instance : Decidable (LinkOk P) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩
instance : Decidable (P.firm = none) := decidable_of_iff (P.firm.isNone = true) Option.isNone_iff_eq_none
instance : Decidable (Framed P) := decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩
instance : Decidable (P.seals = none) := decidable_of_iff (P.seals.isNone = true) Option.isNone_iff_eq_none
instance : Decidable (Regular P) := decidable_of_iff (_ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
instance : Decidable (Plain P) := decidable_of_iff (_ ∧ _) ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩
instance : Decidable (Simple P) := decidable_of_iff (_ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
instance : Decidable (OnFields P) := decidable_of_iff (_ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
theorem ite_inst {α : Type} {c : Prop} {i : Decidable c} [j : Decidable c] (a b : α) : @ite α c i a b = @ite α c j a b := by
  rw [Subsingleton.elim i j]

end Refine.SeedEngine.Batch.Witness
