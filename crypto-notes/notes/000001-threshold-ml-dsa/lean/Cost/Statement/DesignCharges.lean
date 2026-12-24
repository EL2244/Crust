import Cost.Statement.Charges
import Cost.Statement.Nilas
import Cost.Statement.RangeLists
import Cost.Statement.Flurry
/-! # Controls: what the counted claims on designs leave a program

Each control reads prices back from the clause `Costed` of a design, as `Cost.Statement.Charges` does for the ladder: the steps, the price of a
classical query of `H`, the units of such a query in superposition, and the number of requests to a signer or a decapsulation oracle. A program that
passes the query on with `u` units has `u` steps beside the bits of the call, and these bound its constant.
The premises on sizes hold in the ranges of the claims (`Cost.instancesFit` and the claims on codes). For commitments and draws the units alone are read back. -/
noncomputable section
set_option synthInstance.maxSize 8000
namespace Cost.Budgets
open Classical Common Val Cost.Ladder
open Data (code)

/-- Code that sends `n` requests on the empty message. -/
def requests : ℕ → Code | 0 => .id | n + 1 => .comp (.comp .ask (.pair (.num 1) (.num 1))) (requests n)
/-- A first step that begins with requests sends at most `n`. -/
def Few (M : Reduction) (n : ℕ) : Prop := ∀ f k, M.first = .comp f (requests k) → k ≤ n
/-- Each call below has a reply of at most `ρ` bits. -/
def Replied {Q' : Type} (R' : Q' → Type) [∀ x, Data (R' x)] (ρ : ℕ) : Prop := ∀ x, ∃ r : R' x, (code r).size ≤ ρ
/-- The library lends uniform numbers at the price of their bits, and no subroutine but those in `J`. -/
def Lends (E : Library) (J : List ℕ) : Prop := ∀ j u, (j ∉ J → E.box j u = pure (num 0)) ∧ (E.law j u = .pure (num 0) ∨ ∃ n : ℕ,
  (n = u.snd.nat ∨ n + 1 = 2 ^ u.snd.nat) ∧ E.law j u = (unif (Fin (n + 1))).map (fun x => num x.val) ∧ n.size ≤ E.fee j u)
/-- **The libraries lend coins,** and Gyre's also lends `H`. -/
def Libraries : Prop := ∀ g, (∀ H ζ, Lends (Gyre.library H g ζ) [2] ∧ ∀ x : Bytes, (Gyre.library H g ζ).box 2 (code x) = pure (code (H x))) ∧
  Lends (Nilas.prices g).library [] ∧ (∀ ζ, Lends (Nilas.charged g ζ) []) ∧ ∀ more, Lends (Range.library g more) []

open Cost.Nilas in
def OfNilas : Prop := ∀ P L F g (A : Player L P) x (i : Instance), (code i).size ≤ 2 ^ 18 → Replied (Signs L P.b) (2 ^ 16) →
  Replied (Plain L P.b) (2 ^ 16) → Replied (Private L P.b) (2 ^ 16) → Costed F g A x →
  let tight (M : Reduction) := Tight M inner (steps g P.cap L x) (122 * g + 2 ^ 16 + 48) (g + 276) ∧ Calling M inner (61 * g + 2 ^ 16 + 48) 276
  let passing (M : Reduction) := Tight M inner (steps g P.cap L x) 70 64
  (∀ p < x.n, passing (F.euf p) ∧ Few (F.euf p) x.qS) ∧ passing F.msis ∧ ∀ u < x.U, tight (F.key u) ∧ tight (F.sis u)
open Cost.Range in
def OfRange : Prop := ∀ F (S : Family F) g A x (i : Instance), (code i).size ≤ 2 ^ 18 → Replied (Signs F.G) (2 ^ 17) → Replied (Plain F.G) (2 ^ 17) →
  Costed S g A x → let tight (M : Reduction) := Tight M outer (steps F g x) (2 * g + 2 ^ 16 + 24) (g + 272) ∧ Calling M outer (2 ^ 16 + 24) 272
  let passing (M : Reduction) := Tight M outer (steps F g x) 22 16
  (∀ p, passing (S.euf p) ∧ Few (S.euf p) x.qS) ∧ passing S.msis ∧ ∀ τ, tight (S.key τ) ∧ tight (S.sis τ)
open Cost.Range.Seeds in
def OfSeeds : Prop := ∀ F k (S : Range.Family F) g (A : RangeKeys.Full.Adversary F.G (deals F k)) x (i : Instance), (code i).size ≤ 2 ^ 18 →
  Replied (Signs F.G) (2 ^ 21) → Replied (Plain F.G) (2 ^ 21) → Costed S g A x →
  let tight (M : Reduction) := Tight M inner (steps F g x) (2 * g + 2 ^ 16 + 52) (g + 288) ∧ Calling M inner (2 ^ 16 + 52) 288
  let passing (M : Reduction) := Tight M inner (steps F g x) 38 32
  (∀ p, passing (S.euf p) ∧ Few (S.euf p) x.qS) ∧ passing S.msis ∧ ∀ τ, tight (S.key τ) ∧ tight (S.sis τ)
open Cost.Range.Lists in
def OfLists : Prop := ∀ P (S : Family P) g A x (i : Instance), (code i).size ≤ 2 ^ 18 → Replied (Signs P) (2 ^ 21) → Replied (Plain P) (2 ^ 21) →
  Costed S g A x → let tight (M : Reduction) := Tight M outer (steps P g x) (2 * g + 2 ^ 16 + 96) (g + 304) ∧ Calling M outer (2 ^ 16 + 96) 304
  let passing (M : Reduction) (u : ℕ) := Tight M outer (steps P g x) (u + 6) u
  (∀ p, passing (S.euf p) 40 ∧ Few (S.euf p) x.qS) ∧ passing S.msis 48 ∧ ∀ j < P.most, tight (S.key j) ∧ tight (S.sis j)
open Cost.Flurry in
def OfFlurry : Prop := ∀ F w (S : Family F) g t (A : Rival F w) x (i : Instance) (j : Challenge), (code i).size ≤ 2 ^ 18 → (code j).size ≤ 2 ^ 18 →
  Replied (Beyond F.G Sig) (2 ^ 17) → Replied (Beyond F.G _root_.Flurry.PairKey) (2 ^ 17) → Replied (Plain F.G) (2 ^ 17) → Costed S g t A x →
  let tight (M : Reduction) := Tight M outer (steps F w g t x) (4 * g + 2 ^ 16 + 32) (g + 288) ∧ Calling M outer (2 * g + 2 ^ 16 + 32) 288
  let passing (M : Reduction) := Tight M outer (steps F w g t x) 38 32
  (∀ p, passing (S.euf p) ∧ Few (S.euf p) (x.qS + x.l * F.N ^ 2)) ∧ (∀ y, passing (S.kem y) ∧ Few (S.kem y) (F.N * (x.qS + x.l * F.N))) ∧
  passing S.msis ∧ ∀ τ < F.U, tight (S.key τ) ∧ tight (S.sis τ)
/-- A wait on the branch for queries of the kind `j` takes under `u` units. -/
def OnKind (M : Reduction) (tag : Code) (j u : ℕ) : Prop :=
  ∀ f f' k, M.ans = .ite (.comp (.op .eq) (.pair tag (.num j))) (.comp f (wait k)) f' → 2 * k < u
/-- **Commitments and draws, and the copies of the table of `H`,** in the lattice solvers. In Flurry a commitment has the tags 1 and 0. -/
def OtherKinds : Prop := ∀ (Q' : Type) (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] g E M s (C : Finset Val),
  (∀ L P x, Nilas.Reads L P R' g M x s → OnKind M inner 2 (2 * g + 2 ^ 16) ∧ OnKind M inner 5 (2 * g + 2 ^ 15) ∧
    (Differ C (num 0) s.fst.fst → C.card * 2059 < Nilas.room P.cap x)) ∧
  (∀ F x, Range.Reads F R' g E M x s → OnKind M outer 1 (2 * g + 2 ^ 15) ∧
    (Differ C (num 0) s.fst.fst → C.card * 2059 < (F.n + 1) * 2 ^ 15 + (F.U * F.N * F.Λ + 1) * 2 ^ 18)) ∧
  (∀ F k x, Range.Seeds.Reads F k R' g E M x s → OnKind M outer 1 (g + 125000)) ∧
  (∀ P x, Range.Lists.Reads P R' g E M x s → OnKind M outer 1 (3 * g + 2 ^ 15 + 27300) ∧ OnKind M outer 2 (2 * g + 152300)) ∧
  ∀ F x, Flurry.Reads F R' g E M x s → OnKind M (.ite outer inner (.num 9)) 0 (2 * g + 42000) ∧ (Differ C (num 0) s.fst.fst.fst → C.card * 2059 < (x.qS + 1) * 2 ^ 20)
end Cost.Budgets
