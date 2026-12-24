import MoulinUnaided.Statement.Programs
/-! # Threshold ML-DSA: lines of opened rows after the final check

This module defines lines. A line is what one party holds of a row once the coefficients of the row are public. From
one party's shares, the module computes the party's messages in Reveal and in share conversion, and the party's check
shares. It also reads opened values back from the values that Reveal returns. It covers the rows of key generation or
resharing, the key rows, and the rows of a signing attempt. The module defines no ideal functionality: every value
here is a local computation of one party. -/
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games
open Shared.Gauss (Chal times conj)
variable {ι : Type} [Fintype ι]

/-- The public part y0 of an opened value, followed by the party's shares of three combinations. These are the combination
of the masks, the key, and the combination of the products. -/
structure Line where (base comb key prod : Moulin.F)
/-- The line of row `r` under the coefficients `co` and the constant `c0`. Its public part is `c0` plus the sum of `co k`
times the opened difference at position k. The party's shares are the same combination of the masks, the key share,
and the combination of the product shares. -/
def Row.line (r : Row ι Fp) (co : ι → Moulin.F) (c0 : Moulin.F) : Line :=
  ⟨c0 + ∑ k, r.tie k • co k, ∑ k, r.mask k • co k, elem r.key, ∑ k, co k * elem (r.prod · k)⟩
/-- The party's message in the first round of Reveal: its share of the opened value. This is the share of the combination
of the masks, plus the public part when `least` holds. -/
def Line.sent (x : Line) (least : Prop) : Moulin.F := x.comb + if least then x.base else 0
/-- The party's check share on a line, given the returned value `y`. It equals the product share less (`y` minus the
public part) times the key share. -/
def Line.sigma (x : Line) (y : Moulin.F) : Moulin.F := x.prod - (y - x.base) * x.key
/-- The coefficients 1, `Y` and `Y^2`, indexed by `a`. With them, a row opens three values as one element of F3. -/
def thirds (a : Fin 3) : Moulin.F := Y ^ a.val
/-- The embedding of values modulo P into F3. -/
abbrev inF3 : Fp →+* Moulin.F := algebraMap Fp Moulin.F

/-- The index set of the rows that Reveal opens. It lists four rows for the late seed, seven difference rows, one row of
bits, and 256 × 2 rows for Tz. -/
abbrev Ln := Fin 4 ⊕ Fin 7 ⊕ Unit ⊕ (Fin 256 × Fin 2)
/-- A line for each row in `Ln`. A row that a call does not open has no line. -/
abbrev Lines := Ln → Option Line
/-- The lines that open the late seed. Each of the four rows in `x` has coefficients `thirds` and constant zero, and every
other row has no line. -/
def omegaLines (x : Fin 4 → Row (Fin 3) Fp) : Lines := Sum.elim (fun i => some ((x i).line thirds 0)) fun _ => none
/-- Reads the late seed from the opened values `y`. Component i is value i mod 3 of late-seed row i / 3. -/
def omegaOf (y : Ln → Moulin.F) : Omega := fun i => coords (y (.inl (Fin.divNat (m := 4) (n := 3) i))) (Fin.modNat (m := 4) i)
/-- Value `l` of the weighted vector. It is the sum over i of (`g l i` − 128) times `x i`, in any commutative ring, so it
serves values modulo P and modulo q. -/
def weighed {F : Type} [CommRing F] (g : Weights) (x : Vec 5 F) (l : Fin 21) : F := ∑ i, (((g l i).val - 128 : ℤ) : F) * x i
/-- The index 3 `i` + `a`. -/
def third (i : Fin 7) (a : Fin 3) : Fin 21 := finProdFinEquiv (i, a)
/-- A difference row: a row with 5 · 256 positions and three further positions, with values modulo P. -/
abbrev TieRow := Row (Fin (5 * 256) ⊕ Fin 3) Fp
/-- The line of the difference row `x` as row `i`, which packs the values with index l = 3 `i` + a for a < 3. The first
part has the weights of `g`, and the last three positions have `thirds`. The constant is `weighed g d1 l` − `db l`. -/
def TieRow.opens (x : TieRow) (i : Fin 7) (g : Weights) (d1 : Vec 5 Fp) (db : Fin 21 → Fp) : Line :=
  x.line (Sum.elim (fun k => elem fun a => ((g (third i a) k).val - 128 : ℤ)) thirds)
    (elem fun a => weighed g d1 (third i a) - db (third i a))
/-- The lines of the seven difference rows in `x`. Every other row has no line. -/
def tieLines (x : Fin 7 → TieRow) (g : Weights) (d1 : Vec 5 Fp) (db : Fin 21 → Fp) : Lines
  | .inr (.inl i) => some ((x i).opens i g d1 db)
  | _ => none
/-- Reads the 21 opened differences from the opened values `y`. Value l is place l mod 3 of difference row l / 3. -/
def tieOf (y : Ln → Moulin.F) : Fin 21 → Fp := fun l => coords (y (.inr (.inl (Fin.divNat (m := 7) (n := 3) l)))) (Fin.modNat (m := 7) l)
/-- Position (`j`, `e`) of the matrix `A`, with each coefficient centred and read modulo P. -/
def entryP (A : Mat) (j : Fin 6) (e : Fin 5) : Fin 256 → Fp := fun k => ((A j e k).valMinAbs : ℤ)
/-- The coefficients of the Tz row for slot `x.1` and block `x.2`. On each of the five columns e, the row packs the NTT at
that slot of rows 3 `x.2` to 3 `x.2` + 2 of `A`. The three further positions have `thirds`. -/
def teeCo (A : Mat) (x : Fin 256 × Fin 2) : Fin 5 ⊕ Fin 3 → Moulin.F :=
  Sum.elim (fun e => elem fun a => ntt (entryP A (finProdFinEquiv (x.2, a)) e) x.1) thirds
/-- The lines that Reveal opens for Tz. The row of bits has coefficients 1 and Y, and each Tz row has coefficients `teeCo
A`. The difference rows are opened with `d1` set to zero. -/
def teeLines (x : Fin 7 → TieRow) (t : Image Fp) (A : Mat) (g : Weights) (db : Fin 21 → Fp) : Lines
  | .inr (.inr (.inl _)) => some (t.bits.line ![1, Y] 0)
  | .inr (.inr (.inr k)) => some ((t.tz k).line (teeCo A k) 0)
  | l => tieLines x g 0 db l
/-- Reads the vector Tz modulo P from the opened values `y`. It collects the opened values of the Tz rows slot by slot and
applies the inverse NTT. -/
def teeOf (y : Ln → Moulin.F) : Vec 6 Fp := intts fun c =>
  coords (y (.inr (.inr (.inr (c.modNat, Fin.divNat (m := 2) (n := 3) c.divNat))))) (Fin.modNat (m := 2) c.divNat)
/-- The party's check share over the rows of one call. It sums the check shares of the present lines, each at its returned
value in `y`. -/
def Lines.sigma (ls : Lines) (y : Ln → Moulin.F) : Moulin.F := ∑ x, (ls x).elim 0 (·.sigma (y x))
/-- The first message of share conversion. Its first part is the party's mask share of difference row 0 on the first
positions, plus the opened difference when `least` holds, less `w.1`. Its second part, at index l, is the party's mask
share of difference row l / 3 at further position l mod 3, less `w.2 l`. -/
def Conversion.sent (x : Conversion Fp) (least : Prop) (w : Mv ℤ) : Mv Fp :=
  (fun i => (x.tie 0).mask (.inl i) + (if least then (x.tie 0).tie (.inl i) else 0) - w.1 i,
    fun l => (x.tie (Fin.divNat (m := 7) (n := 3) l)).mask (.inr (Fin.modNat (m := 7) l)) - w.2 l)
/-- The 21 weighted values modulo q on the pair `x` that one party holds. Each is `weighed g x.1` plus `x.2`. -/
def listed (g : Weights) (x : Mv Fq) : Fin 21 → Fq := weighed g x.1 + x.2

/-- The value checked on key row `b` of `k`. It is the long-term MAC key chi of `k` times `k.v b`, less `k.tg b`, in F3. -/
def Auth.miss (k : Auth Fp) (b : Fin 982) : Moulin.F := elem k.tk * elem (k.v b) - elem (k.tg b)
/-- For each `b`, the three values of `x.tg b` divided by the long-term MAC key chi of `x`, computed in F3. -/
def Auth.ratio (x : Auth Fp) : KeyVec Fp := fun b => coords (elem (x.tg b) / elem x.tk)
/-- The 982 key rows. Each row has three groups of three positions, with values modulo P. -/
abbrev KeyRows := Fin 982 → Row ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) Fp
/-- The party's check share on the key rows, summed over b. Row b uses coefficients `thirds` times `d.v b`, `thirds`, and
`thirds` times the long-term MAC key chi of `d` on its three groups. Its constant is `d.miss b` and its returned value
is zero. -/
def KeyRows.sigma (x : KeyRows) (d : Auth Fp) : Moulin.F := ∑ b, ((x b).line
  (Sum.elim (Sum.elim (thirds · * elem (d.v b)) thirds) (thirds · * elem d.tk)) (d.miss b)).sigma 0

/-- Flattens values indexed by digit row and place. Index i reads place i mod 3 of digit row i / 3. -/
def flat {α : Type} (x : Fin 256 → Fin 3 → α) : Fin 768 → α := fun i => x (Fin.divNat (m := 256) (n := 3) i) (Fin.modNat (m := 256) i)
/-- The inverse NTT modulo P of the two nonce parts of `x`. -/
def nonce (x : TestMask → Fp) : Both Fp := (intts fun i => x (.inl (.inl i)), intts fun i => x (.inl (.inr i)))
/-- Encodes, with parameter 14, the image under `A` of the residue of row `r` at the nonce. The nonce is read from the
opened differences of the test row. -/
def shown (r : Proof.Row) (A : Mat) (tie : TestMask → Fp) : Digits := enc' 14 (Common.image A (residue r (nonce tie) 0))
/-- The line of digit row `g` for the row `x`. It has coefficients `thirds`, and its constant packs the three values of
`dw` at indices 3 `g` to 3 `g` + 2. -/
def digitLine (x : Row (Fin 3) Fp) (dw : Fin 768 → Fp) (g : Fin 256) : Line :=
  x.line thirds (elem fun a => dw (finProdFinEquiv (g, a)))
/-- The weight of slot `k` in the sum of c_i u_i. It is 1/256 times the NTT of the challenge `c` at slot 255 − `k`. -/
def along (c : Chal) (k : Fin 256) : Fp := (256 : Fp)⁻¹ * ntt (fun i => (c i : Fp)) k.rev
/-- The weight of Gram value `i` in the opened scalar v. It is −12 times coefficient `i` of the product of `c` and the
conjugate of `c`. It is doubled for `i` > 0. -/
def onGram (c : Chal) (i : Fin 128) : Fp :=
  -12 * (if i.val = 0 then 1 else 2) * (times c (conj c) (i.castLE (by decide)) : ℤ)
/-- The coefficients of the opened scalar v on the positions of the test row, for the parameter row `r`, the challenge `c` and the sums `d`.
The two nonce parts get −12 times `along c`, scaled by `r.sc1` or `r.sc2` and by the NTT of the conjugate of `d.s`. The next part gets
−12 times `along c`, the Gram part gets `onGram c i` times the square of `r.sc1`, and the last position gets 1. -/
def testCo (r : Proof.Row) (c : Chal) (d : KeyVec Fp) : TestMask → Fp :=
  Sum.elim (Sum.elim (fun p => -12 * along c p.modNat * r.sc1 * turned (ntts d.s.1) p)
    fun p => -12 * along c p.modNat * r.sc2 * turned (ntts d.s.2) p)
  (Sum.elim (fun k => -12 * along c k) (Sum.elim (fun i => onGram c i * (r.sc1 : Fp) ^ 2) fun _ => 1))
/-- The constant of the opened scalar v. It is the sum over i of `onGram c i` times the square of `r.sc1` times `d.gm i`. -/
def testAt (r : Proof.Row) (c : Chal) (d : KeyVec Fp) : Fp := ∑ i, onGram c i * (r.sc1 : Fp) ^ 2 * d.gm i
/-- The line of the test row `x` that opens the scalar v. Its coefficients are the weights of v on the positions of the
row, and its constant is the constant of v. Both are mapped into F3. -/
def testLine (x : Row TestMask Fp) (r : Proof.Row) (c : Chal) (d : KeyVec Fp) : Line :=
  x.line (inF3 ∘ testCo r c d) (inF3 (testAt r c d))
/-- The line of the cell row `x` for the opened scalar v. Each cell that `Admitted` accepts for v gets coefficient 1,
every other cell gets 0, and the constant is −1. -/
def cellLine (x : Row (Fin 120) Fp) (r : Proof.Row) (testVal : Fp) : Line := x.line (fun j => if Admitted r testVal j.val then 1 else 0) (-1)
/-- The party's share of the mask phi of the check value. It packs the masks of the first three rows of `x` as one element
of F3. -/
def phi (x : Fin 429 → Row Unit Fp) : Moulin.F := elem fun l => (x (l.castLE (by decide))).mask ()
/-- Component n is a sum over the 429 rows i. Each term is `spot i` to the power n mod 427, times value n / 427 of `x i`. -/
def lay (x : Fin 429 → Moulin.F) : Vec 5 Fp := fun n => ∑ i : Fin 429, spot i ^ (n.val % 427) * coords (x i) (.ofNat 3 (n / 427))
/-- The party's terms of the cover for the returned value `sm`. Row i contributes its check share at zero, on the line
with coefficient 1 and constant `ext` of `sm` at `spot i`. `lay` arranges these terms into a vector. -/
def coverOn (x : Fin 429 → Row Unit Fp) (sm : Moulin.F) : Vec 5 Fp :=
  lay fun i => ((x i).line 1 (inF3 (ext (coords sm) (spot i)))).sigma 0
end MoulinUnaided.Box
