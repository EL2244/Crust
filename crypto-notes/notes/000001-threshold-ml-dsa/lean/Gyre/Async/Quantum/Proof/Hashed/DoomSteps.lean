import Gyre.Async.Quantum.Proof.Hashed.DoomPlan
import Gyre.Async.Quantum.Proof.Hashed.KeepBase
import Gyre.Async.Quantum.Proof.Hashed.TurnBase
open Common
noncomputable section
namespace Gyre.Async.Hashed.Doom
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Classical
open Gyre.Async.Base.Luck (uY)
variable (L : Type) [Field L] [Algebra Fq L] [Fintype L]
def Rare : Prop := ∀ (B : Base L) (D : Db L) x, B.E.p.Ok → Apart D →
  (uY (V L)).toOuterMeasure {a | B.BadG D x a} ≤ (28 * B.E.p.eps : ℕ) / sixQ ∧
  (uY (V L)).toOuterMeasure {a | B.BadK D x a} ≤ (4 * B.E.p.eps : ℕ) / sixQ ∧
  (uY (V L)).toOuterMeasure {a | B.BadM D x a} ≤ (6 * B.E.p.eps : ℕ) / sixQ
variable {L}
def DealsFine (S : Scene L) : Prop := ∀ s b sts, (S.N S.last).Had (.echoed (.deal s b sts)) →
  ∀ d ∈ counted .none s b sts, ¬ S.cN.Lucky s d.1 d.2
variable (L)
def Grounded : Prop := ∀ (S : Scene L) (h : S.Ok), let B := S.base h.ok.dims; let O := B.O S.D
  Coupling.Luck.Ins (S.env h.ok.dims) S.H S.τN (S.N S.last) ∧ Kin B.c S.cN ∧ Function.Injective O.G ∧ Lies (·.s) S.υN ∧
  (∀ X, S.cN.dealTag (O.sts X) = S.p.tag X) ∧
  (∀ s i n Hd, S.τN (.deal s i n (O.hd Hd)) = inField sidOf (calls S.h S.τ) (.deal s i n Hd)) ∧
  (∀ dg, S.τN (.kings (O.dg dg)) = inField sidOf (calls S.h S.τ) (.kings dg)) ∧
  (∀ s st j b pf, S.τN (.check s st j b (O.pf s st 1 j pf)) = inField sidOf (calls S.h S.τ) (.check s st j b pf)) ∧
  (∀ s ds st j n pf, ¬ S.p.pair s j j → S.υN ⟨s, ds.map O.sts, st, j, n, O.pf s st 2 j pf⟩ =
    inField (·.s) (muls S.h) ⟨s, ds, st, j, n, pf⟩) ∧
  (∀ s i Hd key item, (S.N S.last).Had (.good s i Hd key item) → ∃ Hd' key', S.last.Had (.good s i Hd' key' item) ∧ Hd = O.hd Hd') ∧
  (∀ dg, (S.N S.last).Had (.tookSums dg) → ∃ dg', S.last.Had (.tookSums dg') ∧ dg = O.dg dg') ∧
  (∀ s st j pf, (S.N S.last).Had (.tookCheck s st j pf) → ∃ pf', S.last.Had (.tookCheck s st j pf') ∧ pf = O.pf s st 1 j pf') ∧
  ∀ s st j k ds pf xs, (S.N S.last).Had (.took s st j k ds pf xs) →
    ∃ ds' pf', S.last.Had (.took s st j k ds' pf' xs) ∧ ds = ds'.map O.sts ∧ pf = O.pf s st 2 j pf'
def Held : Prop := ∀ (S : Scene L) (h : S.Ok), DealsFine S → let B := S.base h.ok.dims; let O := B.O S.D
  ∀ s (Ds : List (Stmts ℕ (V L))) w, Ds.length ≤ 3 →
    (∀ b X, Ds[b]? = some X → (S.N S.last).Had (.held (.deal s (b + 1) (O.sts X)))) → (S.N S.last).Joined s →
    B.Opened S.D s Ds ∧ Twin S.cN (B.at' S.D s Ds w) s (Ds.map O.sts) (synAll B.c S.p.tag s Ds)
def Later : Prop := ∀ (S : Scene L) (h : S.Ok), DealsFine S → let B := S.base h.ok.dims; let σ := S.N S.last
  (∀ dg, σ.Had (.tookSums dg) → S.cN.LuckySums dg → ∃ x, (x, S.h x) ∈ S.D ∧ B.BadG S.D x (S.h x).2) ∧
  (∀ s st j pf, σ.Had (.tookCheck s st j pf) → S.cN.LuckyCheck s st j pf → ∃ x, (x, S.h x) ∈ S.D ∧ B.BadK S.D x (S.h x).2) ∧
  ∀ s st j k ds pf xs, σ.Had (.took s st j k ds pf xs) → S.cN.honest s j = false → S.cN.LuckyVec s st j k ds pf xs →
    ∃ x, (x, S.h x) ∈ S.D ∧ B.BadM S.D x (S.h x).2
end Gyre.Async.Hashed.Doom
