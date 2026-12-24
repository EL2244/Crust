import MoulinTracked.Signer.Statement
import Moulin.IdealSigner.Proof.Cheap
import Moulin.Proof.Lines.Rows.Bridge
/-! # The statement's functions are those of the games below -/
noncomputable section
namespace MoulinTracked.Signer
open Common Moulin Classical Function
open IdealSigner (width)

class Widths [K : Kit] where
  f : ℕ × ℕ
  var_pos : 0 < K.source.variance
  split_pos : 0 < K.source.split
def cls : Size → Moulin.Proof.Lines.Class | .small => .c32 | .large => .c128
@[reducible] instance old [K : Kit] [W : Widths] : Moulin.Proof.Lines.Kit where
  Pub := K.Pub
  Sec := K.Sec
  m := K.m
  src := K.source
  var_pos := W.var_pos
  split_pos := W.split_pos
  th := K.threshold
  base _ := cls K.size
  win _ := (K.lo, K.hi)
  dith _ := (K.d₁, K.d₂)
  floors _ := W.f
def oldRow (k : Size) (lo hi : ℕ) (d₁ d₂ : ℕ × ℕ) : Moulin.Proof.Lines.Row :=
  { (cls k).stock with wlo := lo, whi := hi, d1 := d₁, d2 := d₂ }
def newPick (p : Moulin.Proof.Lines.Pick) : Pick := ⟨p.k, p.ct, p.c⟩
theorem wideWidth_eq : wideWidth = Moulin.Proof.Lines.sW := rfl
theorem width_eq (d) : width d = Moulin.Proof.Lines.Chain.width d := rfl
theorem key_eq : Stock.key = Moulin.Proof.Lines.keyLaw := IdealSigner.key_eq
variable [K : Kit] [W : Widths]
abbrev R : Moulin.Proof.Lines.Row := Moulin.Proof.Lines.Class.c32.row
theorem row_old (c : Moulin.Proof.Lines.Class) : c.row = oldRow K.size K.lo K.hi K.d₁ K.d₂ := rfl
theorem kind_eq (no) : Moulin.Proof.Lines.Rows.kind no = .c32 := rfl
theorem dither_eq : dither K.d₁ K.d₂ = Moulin.Proof.Lines.dither R := rfl
theorem noise_eq (u) : noise u = Moulin.Proof.Lines.Coin.gn u := rfl
theorem scales : (R.sc1 = row.g₁ ∧ R.sc2 = row.g₂) ∧ R.lift1 = K.size.lift₁ ∧ R.lift2 = K.size.lift₂ := by
  rw [R, row_old, row]; cases K.size <;> exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
theorem tilt_eq (c x s) : linearForm c (cross row x s) (gram row s) = Moulin.Proof.Lines.logRatio R x s c := by
  rw [R, row_old, row]; cases K.size <;> rfl
theorem accepts_eq (v r) : Accepts row v r = Moulin.Proof.Lines.Accepts R v r := rfl
theorem bits_eq (s) : testBits s = Moulin.Proof.Lines.bits R s := by
  simp only [Moulin.Proof.Lines.bits, Moulin.Proof.Lines.Rows.gram'_eq]; rw [R, row_old]; cases K.size <;> rfl
theorem ranked_eq (A w j) : ranked A w j = Moulin.Proof.Lines.least R A w j := by rw [R, row_old]; cases K.size <;> rfl
theorem point_eq (A mu w) : hashPoint A mu w = Moulin.Proof.Lines.points R A mu w := by
  funext j; rw [hashPoint, ranked_eq]; rfl
theorem residue_eq (x : Vec 5 Fp × Vec 6 Fp) (d : Pair) :
    ((fun i => residue K.size.lift₁ (x.1 i) (d.1 i), fun i => residue K.size.lift₂ (x.2 i) (d.2 i)) : Pair) =
      Moulin.Proof.Lines.residue R x d := by
  rw [R, row_old]; cases K.size <;> rfl
theorem rate_eq (v : Fp) : publicChance v = Moulin.Proof.Lines.Chain.rate R v := by
  open Moulin.Proof.Window in
  have l : Moulin.Proof.Lines.Chain.constants.lam = 1 / (6 * K.source.variance) := rfl
  open Moulin.Proof.Window in
  have n : Moulin.Proof.Lines.Chain.constants.nat = 6 * K.source.variance := rfl
  open Moulin.Proof.Window in rw [Moulin.Proof.Lines.Chain.rate, n, Cid, Cdig, fh0, tI, xI, hU]
  open Moulin.Proof.Window in simp only [pI, l, Fin.val_zero, pow_zero]
  rfl
theorem pick_eq {Q : Type} {V : Q → Type} (h : Bytes → Prog Q V Out) (A mu w) :
    pick h A mu w = Option.map newPick <$> Moulin.Proof.Lines.pickOffset R h A mu w := by
  simp only [pick, Moulin.Proof.Lines.pickOffset, point_eq, ranked_eq, _root_.map_bind, map_pure, Option.map_map]; rfl
theorem lift_eq (x : Vec 5 Fp × Vec 6 Fp) (d : Pair) :
    (liftVec K.size.lift₁ x.1 d.1, liftVec K.size.lift₂ x.2 d.2) =
      (modq (d + Moulin.Proof.Lines.residue R x d).1, modq (d + Moulin.Proof.Lines.residue R x d).2) := by
  rw [← residue_eq]
  exact Prod.ext (funext fun i => Correct.liftForm ..) (funext fun i => Correct.liftForm ..)
end MoulinTracked.Signer
