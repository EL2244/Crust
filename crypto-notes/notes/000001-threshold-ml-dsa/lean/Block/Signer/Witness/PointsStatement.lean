import Block.Signer.Statement
/-! # Controls on the points of an opening and on the rate

The matrices in these controls are special, with constant entries in the first column. So they test the premises of `Points`, which holds for
each matrix, and they are no attacks on a key. -/
noncomputable section
namespace BlockSigner.Witness
open Common Moulin

/-- The chance that `y` is a point at key set 4, if the file may depend on the honest part of `w`. -/
def hits (R : Rule) (file : Vec 6 Fq → Bytes) (A : Mat) (mu y : Bytes) : ENNReal :=
  (unif (Vec 6 Fq)).toOuterMeasure {w | ∃ j, point (moved .four R (file w) A (rounded w 0 0)) mu j = y}
/-- Control: the centred row can fix row 0, so the term `2^-5360` of the plain pick fails at key set 4. -/
def Lost : Prop := ∃ R file A mu y, 1 / 2 ^ 5360 < hits R (fun _ => file) A mu y
/-- Control: a file of the written length that is named after `w` opens can fix two rows, so the term `2^-4465` fails for it. -/
def LateFile : Prop := ∃ R file A mu y, (∀ w, (file w).length = 619840) ∧ 1 / 2 ^ 4465 < hits R file A mu y
/-- Control: at the first set `p₀` passes 0.66 for some `v`, so the bound 0.608 of key set 5 fails at key set 4. -/
def Tight : Prop := ∃ v, 0.66 < publicChance .first v
end BlockSigner.Witness
