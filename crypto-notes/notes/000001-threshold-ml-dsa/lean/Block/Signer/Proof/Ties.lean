import Block.Signer.Statement
import Block.Signer.Proof.Chain.Spec
import MoulinTracked.Signer.Proof.Ties
/-! # The statement's functions are those of the chain -/
noncomputable section
namespace BlockSigner
open Common Moulin Classical Function
open IdealSigner (width)
open MoulinTracked.Signer (lines18 Widths newPick)
set_option linter.unusedSectionVars false

class Setting where (D : KeySet) (R : Rule) (C : Caps)
def KeySet.floors (D : KeySet) : ℕ × ℕ := if D = .six then (9716, 1050) else (9182, 1193)
@[reducible] def widths (D : KeySet) : @Widths lines18 :=
  @Widths.mk lines18 D.floors (show (0 : ℝ) < 477308375200 by norm_num) (show (0 : ℝ) < 165 by norm_num)
@[reducible] instance kit [S : Setting] : Moulin.Proof.Lines.Kit := @MoulinTracked.Signer.old lines18 (widths S.D)
def Params.old (k : Params) : Moulin.Proof.Lines.Row :=
  ⟨k.row.g₁, k.row.g₂, k.lift₁, k.lift₂, 181888, 3184000000, k.row.lo, k.row.hi, 122, k.row.d₁, k.row.d₂⟩
/-- The names of blocks that a key set admits, in a row. -/
def KeySet.name : KeySet → ℕ → Name
  | four, n => (n / 2, if n % 2 = 0 then .first else .second) | five, n => (n, .second) | six, n => (n, .third)
def KeySet.num : KeySet → Name → ℕ | four, no => 2 * no.1 + (if no.2 = .first then 0 else 1) | _, no => no.1
theorem KeySet.name_mem (D : KeySet) (n : ℕ) : (D.name n).2 ∈ D.sets := by
  cases D <;> simp only [name, sets] <;> (try split_ifs) <;> simp
theorem KeySet.num_name (D : KeySet) (n : ℕ) : D.num (D.name n) = n := by
  cases D <;> simp only [name, num]
  by_cases h : n % 2 = 0 <;> (simp [h]; omega)
theorem KeySet.name_num {D : KeySet} {no : Name} (h : no.2 ∈ D.sets) : D.name (D.num no) = no := by
  obtain ⟨n, k⟩ := no
  cases D <;> cases k <;> simp [name, num, sets] at h ⊢ <;> omega
theorem KeySet.name_injective (D : KeySet) : Injective D.name := LeftInverse.injective D.num_name
def fileOf (f : ℕ) : Bytes := (Encodable.decode f).getD []
theorem fileOf_encode (b : Bytes) : fileOf (Encodable.encode b) = b := by simp [fileOf]
def place (D : KeySet) (C : Caps) (n : ℕ) : ℕ := let no := D.name n
  if no.1 < C.coins no.2 then (if D = .four ∧ no.2 = .second then C.coins .first else 0) + no.1 else C.blocks D + n % 2
def setAt (D : KeySet) (C : Caps) (b : ℕ) : Params :=
  if b < C.blocks D then (D.name (if b < C.coins .first then 0 else 1)).2 else (D.name (b - C.blocks D)).2
theorem setAt_mem (D C b) : setAt D C b ∈ D.sets := by unfold setAt; split_ifs <;> exact D.name_mem _
theorem place_lt (D : KeySet) (C : Caps) (n : ℕ) : place D C n < C.blocks D ↔ (D.name n).1 < C.coins (D.name n).2 := by
  unfold place; dsimp only
  refine ⟨fun h => by_contra fun c => by rw [if_neg c] at h; omega, fun h => ?_⟩
  rw [if_pos h]
  cases D <;> simp only [KeySet.name, Caps.blocks, KeySet.sets] at h ⊢
  · rw [Finset.sum_pair (by decide)]; by_cases e : n % 2 = 0 <;> simp [e] at h ⊢ <;> omega
  all_goals simpa using h
theorem setAt_place (D : KeySet) (C : Caps) (n : ℕ) : setAt D C (place D C n) = (D.name n).2 := by
  unfold setAt
  by_cases h : (D.name n).1 < C.coins (D.name n).2
  · rw [if_pos ((place_lt D C n).2 h), place, if_pos h]
    cases D <;> simp only [KeySet.name] at h ⊢
    by_cases e : n % 2 = 0 <;> simp [e] at h ⊢
    simp [h]
  · rw [if_neg (mt (place_lt D C n).1 h), place, if_neg h, Nat.add_sub_cancel_left]
    cases D <;> simp [KeySet.name]
instance steering [S : Setting] : Chain.Steer where
  place := place S.D S.C
  rowAt b := (setAt S.D S.C b).old
  offset f A w := ranked (moved S.D S.R (fileOf f) A w)
  high f A w j := let p := moved S.D S.R (fileOf f) A w; bucket (p (ranked p j))
  Refuses f A w := Repeats S.D (moved S.D S.R (fileOf f) A w)
variable [S : Setting]
def caps : Moulin.Proof.Lines.Box.Caps := ⟨1, S.C.resharings, S.C.blocks S.D, S.C.attempts⟩
theorem rowOf_eq (n : ℕ) : Chain.rowOf n = (S.D.name n).2.old := congrArg Params.old (setAt_place ..)
theorem rowOf_num {no : Name} (h : no.2 ∈ S.D.sets) : Chain.rowOf (S.D.num no) = no.2.old := by rw [rowOf_eq, KeySet.name_num h]
variable (k : Params)
theorem dither_eq : dither k.row.d₁ k.row.d₂ = Moulin.Proof.Lines.dither k.old := rfl
theorem noise_eq (u) : noise u = Moulin.Proof.Lines.Coin.gn u := rfl
theorem tilt_eq (c x s) : linearForm c (cross k.row x s) (gram k.row s) = Moulin.Proof.Lines.logRatio k.old x s c := rfl
theorem accepts_eq (v r) : Accepts k.row v r = Moulin.Proof.Lines.Accepts k.old v r := rfl
theorem bits_eq (s) : testBits s = Moulin.Proof.Lines.bits Moulin.Proof.Lines.Class.c32.row s := @MoulinTracked.Signer.bits_eq lines18 (widths S.D) s
theorem residue_eq (x : Vec 5 Fp × Vec 6 Fp) (d : Pair) :
    ((fun i => residue k.lift₁ (x.1 i) (d.1 i), fun i => residue k.lift₂ (x.2 i) (d.2 i)) : Pair) =
      Moulin.Proof.Lines.residue k.old x d := rfl
theorem rate_eq (v : Fp) : publicChance k v = Moulin.Proof.Lines.Chain.rate k.old v := by
  open Moulin.Proof.Window in
  have l : Moulin.Proof.Lines.Chain.constants.lam = 1 / (6 * MoulinTracked.Rejection.source18.variance) := rfl
  open Moulin.Proof.Window in
  have n : Moulin.Proof.Lines.Chain.constants.nat = 6 * MoulinTracked.Rejection.source18.variance := rfl
  open Moulin.Proof.Window in rw [Moulin.Proof.Lines.Chain.rate, n, Cid, Cdig, fh0, tI, xI, hU]
  open Moulin.Proof.Window in simp only [pI, l, Fin.val_zero, pow_zero]
  rfl
theorem lift_eq (x : Vec 5 Fp × Vec 6 Fp) (d : Pair) : (liftVec k.lift₁ x.1 d.1, liftVec k.lift₂ x.2 d.2) =
    (modq (d + Moulin.Proof.Lines.residue k.old x d).1, modq (d + Moulin.Proof.Lines.residue k.old x d).2) := by
  rw [← residue_eq]
  exact Prod.ext (funext fun i => Correct.liftForm ..) (funext fun i => Correct.liftForm ..)
theorem point_eq (f A mu w) : Chain.points (Encodable.encode f) A mu w = point (moved S.D S.R f A w) mu := by
  funext j; simp only [Chain.points, Chain.Steer.high, fileOf_encode, point]
theorem refuses_eq (f A w) : Chain.Steer.Refuses (Encodable.encode f) A w = Repeats S.D (moved S.D S.R f A w) := by
  simp only [Chain.Steer.Refuses, fileOf_encode]
theorem offset_eq (f A w) : Chain.Steer.offset (Encodable.encode f) A w = ranked (moved S.D S.R f A w) := by
  simp only [Chain.Steer.offset, fileOf_encode]
theorem pick_eq {Q : Type} {V : Q → Type} (h : Bytes → Prog Q V Out) (f A mu w) :
    pick S.D (moved S.D S.R f A w) h mu = Option.map newPick <$> Chain.steer (Encodable.encode f) h A mu w := by
  simp only [pick, Chain.steer, point_eq, refuses_eq, offset_eq]
  split_ifs
  · rfl
  · simp only [_root_.map_bind, map_pure, Option.map_map]; rfl
end BlockSigner
