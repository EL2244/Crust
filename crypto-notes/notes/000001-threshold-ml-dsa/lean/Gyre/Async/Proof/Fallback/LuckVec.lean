import Gyre.Async.Proof.Signing.LuckDef
import Gyre.Async.Statement.Game.Fallback
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base.Luck
open Classical Function Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Luck Gyre.Async.Hiding
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L]

abbrev Ub (L : Type) := MulCall (V L) → V L
section Calls
variable (s : Sid ℕ (V L)) (ds : List (Stmts ℕ (V L))) (st : Step) (j : ℕ) (hs : List (List (V L) × ℕ)) (ts v : List (V L))
abbrev callM (n : ℕ) : MulCall (V L) := ⟨s, ds, st, j, n, ⟨none, hs, ts, v⟩⟩
def roundsM : List (MulCall (V L)) := (List.range ((v.length - 1) / 2)).map fun b => callM s ds st j hs ts (v.take (2 * b + 2)) 2
end Calls
def isM (y : MulCall (V L)) : Prop := y.pf.masked.length ≤ 58
def preM (y : MulCall (V L)) : List (MulCall (V L)) :=
  if y.n = 0 then [] else callM y.s y.ds y.st y.j y.pf.hashes [] [] 0 :: if y.n = 1 then [] else
    callM y.s y.ds y.st y.j y.pf.hashes y.pf.ts [] 1 :: roundsM y.s y.ds y.st y.j y.pf.hashes y.pf.ts y.pf.masked
theorem preM_length {y : MulCall (V L)} (h : isM y) : (preM y ++ [y]).length ≤ 31 := by
  have : y.pf.masked.length ≤ 58 := h
  unfold preM roundsM
  split_ifs <;> simp
  omega

variable (p : Setup L) (c : Ctx Fq (V L) ℕ) (υ : Ub L)
def weightOf (a : V L) (q : ℕ) : V L := algebraMap L _ (textWeight 27 (thetaOf 28 a) q)

variable {p c υ} {e : ℕ}

variable [Fintype L]

omit [Fintype L] in
theorem weight_eq (a : V L) (u : ℕ) :
    diag (nth a 27) * Whole.bitProd 27 (fun b => diag (nth a b)) u = weightOf a u := by
  simp only [weightOf, textWeight, thetaOf, Whole.bitProd, diag, map_mul, map_prod, apply_ite (algebraMap L (V L)), map_one]
  exact congrArg _ (Fin.prod_univ_eq_prod_range (fun b => if u.testBit b then algebraMap L (V L) (nth a b) else 1) 27).symm

omit [Fintype L] in
theorem veiled_of_corrupt {s : Sid ℕ (V L)} {j : ℕ} (h : ¬ p.pair s j j) (hs : List (List (V L) × ℕ)) : p.veiled s j hs = hs := by
  refine List.ext_getElem (by simp [Setup.veiled]) fun i _ _ => ?_
  simp only [Setup.veiled, List.getElem_mapIdx]
  exact if_neg fun e => h fun x hx => e x (by simp at hx; simp [hx])

end Gyre.Async.Base.Luck
