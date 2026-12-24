import Model.Types
import Model.Batch.PackedLess
import Model.Batch.PackedTrue
namespace E2E
open Lean.Grind MM Fields Classical
open MM.Index (Task rank)
open MM.Packed (Layout corrSet)
attribute [local instance] Semiring.natCast Ring.intCast

/-- specs/moulin-packed.md, section 2, Algorithm 1: in dealing ι the open set B_ι is the |G| − dg − 1 parties of G from position ι on, cyclically. -/
def openSet (G : List Id) (dg ι : Nat) : List Id := (Index.run G.length ι (G.length - dg - 1)).map fun j => G.getD j 0
/-- specs/moulin-packed.md, section 1: the slots sl_0 = 0 and sl_h = 128 + h. -/
def slP (h : Nat) : FP := nat (Index.sl h)

section Deal
variable {F : Type} [Field F] (pt : Id → F) (S G : List Id) (dg wd cnt : Nat) (st : Id → Id → Nat → F)
/-- specs/moulin-majority-bytes.md, section 7.2, step 3: its vector lists p_{i,ι}(j) − v_{ij,ι} by rising j, and for one j by rising ι. -/
def corrs (i : Id) : List F := G.flatMap fun j =>
  ((List.range (Index.cdiv cnt wd)).filter fun ι => j ∈ corrSet G (openSet G dg ι) i).map fun ι =>
    Packed.corr pt G (openSet G dg ι) (fun a b => st a b ι) i j
/-- Step 4: the values for which j gets a sum, rising. -/
def summed (j : Id) : List Nat := (List.range cnt).filter fun n => j ∈ openSet G dg (n / wd)
/-- Step 5: the share of j at place n = wd ⋅ ι + h, on the vector got of sums. -/
def pshare (got : List F) (j : Id) (n : Nat) : F :=
  Packed.share pt S G (openSet G dg (n / wd)) (fun a b => st a b (n / wd)) (got.getD ((summed G dg wd cnt j).idxOf n) 0) (n % wd) j
/-- Return (specs/moulin-majority-bytes.md, section 7.3): The place j gets the points of the polynomials with rank(j, ι) ≥ f, by rising ι, and takes 0 for the others. -/
def given (f : Nat) (j : Id) : List Nat := (List.range cnt).filter fun ι => f ≤ rank G.length (G.idxOf j) ι
def returned (f : Nat) (got : List F) (j : Id) : List F :=
  tab cnt fun ι => if f ≤ rank G.length (G.idxOf j) ι then got.getD ((given G cnt f j).idxOf ι) 0 else 0
end Deal

namespace Par
variable (R : Par)
/-- The task: m places, f, κ, K = 4k and w signers. -/
def task : Task :=
  if h : 1 ≤ R.f ∧ 1 ≤ R.kap ∧ 2 * (R.f + R.kap - 1) + 1 ≤ R.places.length ∧ 2 * R.f + 1 ≤ R.S.length ∧ R.K / 4 = 8 then
    ⟨R.places.length, R.f, R.kap, R.K / 4, R.S.length, h.1, h.2.1, h.2.2.1, h.2.2.2.1, by simp [places], h.2.2.2.2⟩
  else Index.ex

/-- The draw of the audit: K_a audited pairs below K_c, rising, and 40 rows of 2816 K_a bits. -/
def pDrawOk (aud : List Nat) (rows : List (List Bool)) : Prop :=
  aud.Pairwise (· < ·) ∧ aud.length = R.task.Ka ∧ (∀ c ∈ aud, c < R.task.Kc) ∧ rows.length = 40 ∧
    ∀ r ∈ rows, r.length = 2816 * R.task.Ka
noncomputable def pDraw (cs : List Common) : List Nat × List (List Bool) :=
  match (cs.getD 1 .nil).word with
  | .draw _ aud rows => if R.pDrawOk aud rows then (aud, rows) else ([], [])
  | _ => ([], [])
/-- live(a), the pair of attempt a. -/
noncomputable def live (cs : List Common) (a : Nat) : Nat := ((List.range R.task.Kc).filter (· ∉ (R.pDraw cs).1)).getD a 0
/-- The Word of round 11, with o_{j,h} at κj + h, and the Sum of round 7. -/
def opened (cs : List Common) (j h : Nat) : FP :=
  match (cs.getD 9 .nil).word with | .vals o => o.getD (R.kap * j + h) 0 | _ => 0
def uSum (cs : List Common) (t : Nat) : FP := (cs.getD 5 .nil).sum.p.getD t 0
/-- Element number e of the list from 𝒟 in common part r. -/
def pCoin (cs : List Common) (r e : Nat) : EP := eltAt XP (valAt ptP R.D fun i => ((cs.getD r .nil).ents i).p) (12 * e)
def pCoinQ (cs : List Common) : EQ := eltAt XQ (valAt ptQ R.D fun i => ((cs.getD 10 .nil).ents i).q) 0
/-- The batch on the common parts cs. The fields pb, pbW, CS and CW serve proofs only; no party reads them. -/
noncomputable def lay (cs : List Common) : Layout FP EP Id R.task where
  pt := ptP
  sl := slP
  S := R.places
  B a := match a with | .inl x => openSet R.places R.task.fb x | .inr x => openSet R.S R.f x
  c0 := ((2 : FP) ^ 8)⁻¹
  live := R.live cs
  att v := (List.range R.task.K).find? (R.live cs · = v)
  rm := Packed.Real.rm R.task
  msk i := Packed.Real.at' R.task (Packed.Real.rm R.task i) (Packed.Real.jOf R.task i)
  mxd := Packed.Real.at' R.task 5
  non := Packed.Real.at' R.task 6
  fin := Packed.Real.at' R.task 11
  usp := Packed.Less.uspReal R.task om
  pb _ _ := 0
  pbW _ _ := 0
  word := R.opened cs
  us := uSum cs
  Xe := XP
  Φ := Packed.Example.trueFold R.task.M2
  CS := []
  CW := []
  ς := R.pCoin cs 10 1
  γ := R.pCoin cs 10 0
  γ1 := R.pCoin cs 12 0
  γ2 := R.pCoin cs 14 0
  s1 j := eltAt XP ((cs.getD 11 .nil).sum.p.getD · 0) (12 * (j - 1))
  s2 j := eltAt XP ((cs.getD 13 .nil).sum.p.getD · 0) (12 * (j - 1))

/-- The streams of deals 0 and 1 (point; plain and kept) and of the masks (deal, plain), by dealing. -/
def strms (v : View) : Packed.Streams FP Id (Packed.Lay.A R.task) (Packed.Lay.D R.task) :=
  (fun a i j => match a with | .inl x => v.s.p (.point false) i j x | .inr x => v.s.p (.point true) i j x,
   fun d i j => v.s.p (.deal false) i j d)
/-- Round 2: the corrections of deals 0 and 1 and the vector of masks, and the corrections of deal 2. -/
noncomputable def pDeal (v : View) (i : Id) : Vec :=
  let T := R.task
  ⟨corrs ptP R.places T.fb T.wd T.n0 (v.s.p (.point false)) i ++ corrs ptP R.S R.f T.wd T.n1 (v.s.p (.point true)) i ++
    (List.finRange (Packed.Lay.nD T)).flatMap fun d => tab (R.kap - 1) fun g => (R.lay []).X.offs (R.strms v) d i (g + 1),
   corrs ptQ R.S R.f T.wd T.n2 (v.s.q (.point true)) i⟩
/-- The numbers of polynomials returned to S and to W in the reply to round n (specs/moulin-majority-bytes.md, section 7.3). -/
def toS (n : Nat) : Nat :=
  if n = 3 then 2 * R.task.R else if n = 6 then R.task.cnt 6 - R.task.b else if 4 ≤ n ∧ n ≤ 10 then R.task.cnt n else 0
def toW (n : Nat) : Nat := if n = 6 then R.kap * R.task.b else 0
/-- The values on S in the order of Comb: deal 0 without its blind, all shares returned in rounds 3 to 10, then the blind. -/
def onS (v : View) (i : Id) (tr : List Reply) (n : Nat) : FP :=
  let T := R.task
  match Layout.srcN T n with
  | some m => pshare ptP R.places R.places T.fb T.wd T.n0 (v.s.p (.point false)) (tr.headD .nil).prv.gS i m
  | none => ((List.range 8).flatMap fun r => returned R.places (R.toS (r + 3)) R.f (tr.getD (r + 1) .nil).prv.gS i).getD
      (n - Packed.Lay.base T) 0
/-- The values on W: deal 1 without its blind, the κb shares returned in round 6, then the blind. And deal 2. -/
def onW (v : View) (i : Id) (tr : List Reply) (n : Nat) : FP :=
  let T := R.task
  match Layout.srcWN T n with
  | some m => pshare ptP R.places R.S R.f T.wd T.n1 (v.s.p (.point true)) (tr.headD .nil).prv.gW.p i m
  | none => (returned R.S (R.toW 6) R.f (tr.getD 4 .nil).prv.gW.p i).getD (n - Packed.Lay.baseW T) 0
def onQ (v : View) (i : Id) (tr : List Reply) (n : Nat) : Fq :=
  pshare ptQ R.places R.S R.f R.task.wd R.task.n2 (v.s.q (.point true)) (tr.headD .nil).prv.gW.q i n
/-- Z(i) for the full-degree mask number n = wd ⋅ ι + h'. -/
noncomputable def zAt (v : View) (i : Id) (n : Nat) : FP :=
  (R.lay []).X.zsh (R.strms v) (Packed.Lay.D0 R.task (n / R.task.wd)) (n % R.task.wd) i
/-- The place in deal 1 of coefficient n mod 2816 of x̂ of pair ⌊n / 2816⌋. -/
def xAt (n : Nat) : Nat := R.task.un (R.task.crd (n / 2816) (n % 2816)).1 (R.task.crd (n / 2816) (n % 2816)).2
/-- The lengths of the private part of the Give in the reply to round n, for place i. -/
def gLen (i : Id) (n : Nat) : Nat × Nat × Nat :=
  let T := R.task
  if n = 2 then ((summed R.places T.fb T.wd T.n0 i).length, (summed R.S R.f T.wd T.n1 i).length, (summed R.S R.f T.wd T.n2 i).length)
  else ((given R.places (R.toS n) R.f i).length, if i ∈ R.S then (given R.S (R.toW n) R.f i).length else 0, 0)
end Par

end E2E
