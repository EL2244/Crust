import Refine.GlazeNamed.Proof.Carried.Answer.Both
import Refine.GlazeNamed.Proof.Carried.StartLive
import Glaze.Centred.Game.Witness.Fits
import Glaze.Centred.Game.Proof.Honest.Choices
import Common.Tools.Given
/-! # A table that is constant where the run needs it -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
namespace Reach
abbrev row : Row := ⟨⟨17, 8, 11, 112500, 24000, 50000, 774, 2102, 12, 8, 4036⟩, 8, 8, (7.2, 1.475), 1, none, [], false⟩
abbrev Δ₀ : Dealer row := Glaze.Game.Witness.dealer row fun _ _ => True
abbrev Y₀ : Setup := ⟨row, Δ₀, Δ₀.steering, fun _ => exactly row .spec, fun _ _ _ => (0, 0), ([17], []), 48, ∅, ⟨1, 0, 0, 0, 0, 0, 8, 1, 0, 0, 0, 0⟩, 1⟩
theorem row_mem : row ∈ rows := by decide +kernel
/-- The word whose normal value is zero. -/
def nought : Word 192 := ⟨2 ^ 191 - 1, by norm_num⟩
def places : Finset (Fin 8192) := Finset.univ.map (Fin.castLEEmb (n := 27) (by norm_num))
def table (o : Out) (w : Twist .spec) (z : Sealed) : Y₀.Tables
  | .inl (.inl (.inl _)) => o
  | .inl (.inl (.inr (.inl (.inl x)))) => match x with | .padCommit .. => 0 | .cellPad .. => 0 | .content .. => 0 | .mask .. => 0
  | .inl (.inl (.inr (.inl (.inr x)))) => match x with
    | .tossCommit .. => 0 | .checkCommit .. => 0 | .toss .. => 0 | .link _ => 0 | .tossOut .. => w | .checkSeed .. => 0 | .weights .. => 0
    | .view .. => 0 | .pads .. => 0 | .checkPad .. => 0 | .shareCommit .. => 0
  | .inl (.inl (.inr (.inr x))) => match x with
    | .leaf .. => 0 | .node .. => 0 | .degree .. => 0 | .block .. => 0 | .entries .. => 0 | .tree .. => 0 | .mix _ => 0
    | .points .. => fun j => ((2 ^ 20 + j.val : ℕ) : Score) | .finish .. => (0, places)
  | .inl (.inr x) => match x with
    | .pool .. => (fun _ => (fun _ => nought, 0, 0), 0, 0, 0) | .salt .. => 0 | .commit .. => (0 : Fin 48 → Fin 256)
    | .score .. => fun _ => nought | .start .. => 0 | .block .. => z
  | .inr x => match x with
    | .trial a b c => (Named.Ora₇.trial a b c).law.support_nonempty.some | .basis .. => 0 | .picks _ => 0 | .name .. => 0 | .view .. => 0

theorem mem_each {α : Type} : ∀ {n : ℕ} {p : Fin n → PMF α} {v : Fin n → α}, (∀ j, v j ∈ (p j).support) → v ∈ (Common.each n p).support
  | 0, _, _, _ => (PMF.mem_support_pure_iff _ _).2 (Subsingleton.elim _ _)
  | _ + 1, _, v, h => (PMF.mem_support_bind_iff _ _ _).2 ⟨v 0, h 0, (PMF.mem_support_bind_iff _ _ _).2
      ⟨_, mem_each fun j => h j.succ, (PMF.mem_support_pure_iff _ _).2 (Fin.cons_self_tail v).symm⟩⟩
theorem mem_given {α : Type} {p : PMF α} {P : α → Prop} {x} (h : x ∈ p.support) (c : P x) : x ∈ (Common.given p P).support := by
  rw [Common.given, dif_pos ⟨x, c, h⟩]; exact (PMF.mem_support_filter_iff _).2 ⟨c, h⟩
theorem mem_unif {α : Type} [Fintype α] [Nonempty α] (x : α) : x ∈ (Common.unif α).support := PMF.mem_support_uniformOfFintype x
theorem nought_mem : nought ∈ normalWord.support := mem_given (mem_unif _) (by unfold Word.Kept nought; norm_num)
theorem point_val (j : Fin 6) : ((2 ^ 20 + j.val : ℕ) : Score).val = 2 ^ 20 + j.val := ZMod.val_cast_of_lt (by have := j.isLt; norm_num; omega)
theorem drawn {o w z} (hw : w ∈ Rotation.spec.twist.support) (hz : z ∈ (sealing 0).support) : Y₀.Drawn (table o w z) := by
  rintro (((_ | (x | x) | x) | x) | x)
  · exact mem_unif (α := Out) o
  · cases x <;> exact mem_unif _
  · cases x
    case tossOut => exact hw
    all_goals exact mem_unif _
  · cases x <;> try exact mem_unif _
    · refine mem_given (mem_unif _) ⟨fun a b e => Fin.ext ?_, fun j => ?_⟩
      · have := congrArg ZMod.val e
        simp only [table, point_val] at this
        omega
      · show _ ≤ ZMod.val ((2 ^ 20 + j.val : ℕ) : Score)
        rw [point_val]; omega
    · exact mem_given (mem_unif _) (by simp [table, places])
  · cases x
    case block => exact hz
    case salt => exact mem_unif (α := B32) _
    case commit => exact mem_unif (α := Fin 48 → Fin 256) _
    case start => exact mem_unif (α := Fin (2 ^ 63)) 0
    · refine (PMF.mem_support_bind_iff _ _ _).2 ⟨fun _ => (fun _ => nought, 0, 0), mem_each fun _ => ?_, ?_⟩
      · exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, mem_each fun _ => nought_mem,
          (PMF.mem_support_bind_iff _ _ _).2 ⟨_, mem_unif _, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
      · exact (PMF.mem_support_bind_iff _ _ _).2 ⟨0, mem_unif _, (PMF.mem_support_bind_iff _ _ _).2 ⟨0, mem_unif _,
          (PMF.mem_support_bind_iff _ _ _).2 ⟨0, mem_unif _, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩⟩
    · exact mem_each fun _ => nought_mem
  · cases x
    case trial a b c => exact (Named.Ora₇.trial a b c).law.support_nonempty.some_mem
    all_goals exact mem_unif (α := Dig) _
theorem exists_twist : ∃ w ∈ Rotation.spec.twist.support, w.shift = 0 ∧ w.shift' = 0 := by
  obtain ⟨ω, h⟩ := Rotation.spec.law.support_nonempty
  exact ⟨⟨ω, 0, 0, 0⟩, (PMF.mem_support_bind_iff _ _ _).2 ⟨ω, h, (PMF.mem_support_bind_iff _ _ _).2 ⟨0, mem_unif _,
    (PMF.mem_support_bind_iff _ _ _).2 ⟨0, mem_unif _, (PMF.mem_support_bind_iff _ _ _).2 ⟨0, mem_unif _,
      (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩⟩⟩, rfl, rfl⟩

variable {o : Out} {w : Twist .spec} {z : Sealed}
theorem picks (h : JointTest.Fit (Common.sampleInBall o)) (R k mu x) : picked (table o w z) R k mu x = some (Common.sampleInBall o) := by
  have : ∃ j, R.pick k x (fun _ => Common.sampleInBall o) = some j := by
    unfold JointTest.Rules.pick
    have e : (List.finRange 64).filter (fun _ => decide (JointTest.Fit (Common.sampleInBall o))) = List.finRange 64 :=
      List.filter_eq_self.2 fun _ _ => decide_eq_true h
    simp only [e]
    generalize (if R.ten then _ else _ : ℕ) = v
    split
    · exact ⟨0, rfl⟩
    · exact Option.ne_none_iff_exists'.1 fun n => List.cons_ne_nil _ _ (List.argmin_eq_none.1 n)
  obtain ⟨j, hj⟩ := this
  show (R.pick k x fun _ => Common.sampleInBall o).map _ = _
  rw [hj]; rfl
/-- The opening that the adversary makes up. -/
def blank : Proof := ⟨0, 0, 0, 0, 0, 0, fun p => if p ∈ places then some (0, 0, .replicate 13 0) else none⟩
def made (d : ℕ) : Opening := ⟨0, 0, .replicate d 0, 0, .replicate d 0, blank⟩
theorem climb_zero {δ : Type} [Zero δ] (g : (x : Ora₃ Y₀.G) → x.Ans) (node : δ → δ → Code₃ Y₀.G δ) (h : ∀ a b, fixed g (node a b) = .pure 0) :
    ∀ d p, p < 2 ^ d → fixed g (HashTree.climb node d p 0 (.replicate d 0)) = .pure (some 0)
  | 0, p, hp => by obtain rfl : p = 0 := by omega
                   rfl
  | d + 1, p, hp => by
    rw [List.replicate_succ, HashTree.climb, fix_bind, climb_zero g node h d _ (by rw [pow_succ] at hp; split <;> omega), PMF.pure_bind,
      Option.elim_some, fix_map]
    split <;> rw [h, PMF.pure_map]
theorem checks {id j} {B : Glaze.Game.Shape} {s : Shown} (h : s.1 < B.size) (hc : ∀ k, |s.2.2.1 k| ≤ 1) :
    Answer.Checks (table o w z) (made (Glaze.Game.depth B)) (id, j, 0) B s := by
  have dp : B.blocks + B.size ≤ 2 ^ Glaze.Game.depth B := Nat.le_pow_clog (by norm_num) _
  have w0 : widen 0 = 0 := funext fun i => by unfold widen; split <;> rfl
  have pf (b : Name Y₀.G) : fixed (argued (table o w z)) (blank.check b s 0 0) = .pure True := by
    unfold Proof.check
    iterate 5 (rw [fix_bind]; refine (PMF.pure_bind _ _).trans ?_)
    rw [fix_bind, fixed_each₅ _ _ _ (fun p => if p ∈ places then some 0 else none) fun p => ?_, PMF.pure_bind]
    · refine Answer.pure_true.2 ⟨hc, rfl, rfl, fun p hp => if_pos hp, fun j i => ?_⟩
      have c0 : Values.col (0, 0) i = 0 := funext fun g => by unfold Values.col; split <;> rfl
      dsimp only
      rw [show argued (table o w z) (.mix _) j = 0 from rfl]
      simp [blank, c0, Mix.rules, Mix.laws, poly, maskOne, maskTwo, overΩ, spread]
    · show Common.fixed (argued (table o w z)) ((if p ∈ places then blank.shown p else none).elim _ _) = _
      by_cases c : p ∈ places
      · simp only [blank, if_pos c, Option.elim_some]
        rw [fix_bind]
        exact (PMF.pure_bind _ _).trans (climb_zero _ _ (fun _ _ => rfl) 13 p p.isLt)
      · simp only [if_neg c]; rfl
  unfold Answer.Checks Opening.check
  rw [fix_bind]
  refine (PMF.pure_bind _ _).trans ?_
  show Common.fixed (argued (table o w z)) (HashTree.climb _ _ _ (widen 0) (.replicate _ 0) >>= _) = _
  rw [w0, fix_bind, climb_zero _ _ (fun _ _ => rfl) _ _ (by omega), PMF.pure_bind]
  show Common.fixed (argued (table o w z)) (HashTree.climb _ _ _ 0 (.replicate _ 0) >>= _) = _
  rw [fix_bind, climb_zero _ _ (fun _ _ => rfl) _ _ ((Nat.div_le_self ..).trans_lt (by omega)), PMF.pure_bind, fix_bind]
  exact (congrArg (PMF.bind · _) (pf _)).trans ((PMF.pure_bind _ _).trans (Answer.pure_true.2 ⟨h, rfl, rfl, trivial⟩))
end Reach

end Refine.Glaze.Play
