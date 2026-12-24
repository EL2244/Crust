import Model.Game
import Model.PE.FactsMain
import Model.PP.Defs
import Model.PR.Peers
namespace E2E
open Lean.Grind MM Fields Classical Skel
attribute [local instance] Semiring.natCast Ring.intCast

/-- The setting with place i corrupt as well. -/
def Par.addC (R : Par) (i : Id) : Par := { R with C := upd R.C i true }

namespace AD
/-- The stream value x belongs to a pair of i with a place that is not corrupt. (Streams toward a corrupt place are known.) -/
def touches (C : Id → Bool) (i : Id) (x : Ix) : Bool :=
  (x.2.2.1 == i && !C x.2.2.2.1) || (x.2.2.2.1 == i && !C x.2.2.1)
/-- What the keys and seeds of place i open. -/
def slice (C : Id → Bool) (i : Id) (ω : Om) : Om :=
  (fun x => if touches C i x then ω.1 x else 0, fun x => if touches C i x then ω.2.1 x else 0,
   fun b => if b.1 = i then ω.2.2 b else 0)
def Om.zero : Om := (fun _ => 0, fun _ => 0, fun _ => 0)
/-- Party j goes on with the streams toward i that it has read so far. -/
def freeze (C : Id → Bool) (ω : Om) (i j : Id) (J : Join) : Join :=
  { J with known :=
      ⟨fun l a b n => if a = i ∨ b = i then (view C ω j J).s.p l a b n else J.known.p l a b n,
       fun l a b n => if a = i ∨ b = i then (view C ω j J).s.q l a b n else J.known.q l a b n⟩ }
/-- The state of the honest parties once i has left them. -/
def release (C : Id → Bool) (ω : Om) (t : RunSt) (i : Id) : RunSt where
  join j := if j = i then none else (t.join j).map (freeze C ω i j)
  tr := upd t.tr i []
  dead := upd t.dead i false
  tags := t.tags.filter (·.i ≠ i)
/-- i is an honest place of the committee, or of the new committee of a resharing. -/
def Open (R : Par) (i : Id) : Prop := R.C i = false ∧ (i.val < 128 ∨ R.kind = .reshare)

/-- The values that no honest party reads are set to 0. -/
def wipe (C : Id → Bool) (ω : Om) : Om :=
  (fun x => if C x.2.2.1 || C x.2.2.2.1 then 0 else ω.1 x, fun x => if C x.2.2.1 || C x.2.2.2.1 then 0 else ω.2.1 x,
   fun b => if C b.1 then 0 else ω.2.2 b)
/-- The dealt shares that an explanation moves or multiplies are consistent among the honest places. -/
def ConsAll (R : Par) (ω : Om) (t : RunSt) : Prop :=
  if R.kind = .reshare then
    (∀ n, n < 3968 → Cons ptP R.f' (R.hon R.N) fun j => PE.shAtP R ω t j (.inr n)) ∧
      ∀ n, n < 1792 → Cons ptQ R.f' (R.hon R.N) fun j => PE.shAtQ R ω t j (.inr n)
  else if R.pk then
    (∀ n, n < MM.Packed.Lay.nW R.task + 12 → Cons ptP R.f (R.hon R.S) fun j => PP.atW R ω t j n) ∧
      ∀ n, n < 3840 * R.task.Kc + 32 → Cons ptQ R.f (R.hon R.S) fun j => PP.atQ R ω t j n
  else
    (∀ v, PE.InP R v → Cons ptP R.f (PE.rcvH R v) fun j => PE.shAtP R ω t j v) ∧
      ∀ v, PE.InQ R v → Cons ptQ R.f (PE.rcvH R v) fun j => PE.shAtQ R ω t j v

/-- Δ times the value at j of ℓ − ℓ'. -/
def mAt (Δ : Sec) (R : Par) (i j : Id) : Sec := (Δ.at R.cOld j).sub (Δ.at (R.addC i).cOld j)
/-- The places of the outputs that hold a value. -/
def Supp (R : Par) (cs : List Common) (Δ : Sec) : Prop :=
  if R.kind = .keygen then (∀ n, (3968 ≤ n ∧ n < 5504) ∨ 5604 ≤ n → Δ.p n = 0) ∧ ∀ n, 3926 ≤ n → Δ.q n = 0
  else (∀ n, 3840 ≤ n → (if xb ≤ n then ¬ R.inX n else if (n - 3840) % 4734 < 4488 then ¬ (n - 3840) / 4734 < R.K
    else R.cand cs ((n - 3840) / 4734) = none) → Δ.p n = 0) ∧ ∀ n, ¬ n / 3840 < R.K → Δ.q n = 0

section
variable (R : Par) (ω : Om) (t : RunSt)
/-- Par.xkn and Par.ykn for the rounders H, cut to the K attempts. -/
noncomputable def xkOf (H : List Id) (cs : List Common) (a : Sec) (n : Nat) : FP :=
  if R.kind = .batch ∧ n < 3840 * R.K then a.p (base (n / 3840) + n % 3840) - MM.lsum H fun j =>
    R.addShare (R.viewAt ω t j) j (R.xsh ω t j) (3840 * R.prs cs (n / 3840) + n % 3840) else 0
noncomputable def ykOf (H : List Id) (cs : List Common) (a : Sec) (n : Nat) : Fq :=
  if R.kind = .batch ∧ n < 3840 * R.K then a.q n - MM.lsum H fun j =>
    R.rounded (R.viewAt ω t j) j (R.xsh ω t j) (3840 * R.prs cs (n / 3840) + n % 3840) else 0
/-- The entry of round 24 of j, when i0 adds the term of x. -/
noncomputable def firstOf (i0 : Id) (x : Fix) (j : Id) : Vec :=
  let f := R.conv (R.viewAt ω t j) j (R.outAt ω t x.cs j)
  if j = i0 then ⟨f.p.zipIdx.map fun y => y.1 + x.lead y.2, f.q⟩ else f
end

def StructKB (R : Par) (t : RunSt) (c0 : List Common) : Prop := if R.pk then PP.Struct R t c0 else PE.Struct R t c0
structure Back (R : Par) (i : Id) (t : RunSt) (x : Fix) (h : Sec) (ω' ω : Om) : Prop where
  wiped : wipe R.C ω' = ω' → wipe R.C ω = ω
  send : ∀ j ∈ R.hon R.places, ∀ r, r ≤ R.k + 6 →
    R.send (R.viewAt ω t j) .nil j ((t.tr j).take r) = R.send (R.viewAt ω' t j) .nil j ((t.tr j).take r)
  out : ∀ j ∈ R.hon R.S, R.outAt ω' t x.cs j = (R.outAt ω t x.cs j).add (mAt (x.mv.add h) R i j)
  first : ∀ j ∈ R.hon R.S, firstOf R ω t R.i0 x j = firstOf R ω' t (R.addC i).i0 x j
  wide : R.kind = .keygen → Par.wide (R.viewAt ω t R.i0) = Par.wide (R.viewAt ω' t (R.addC i).i0)
  xk : ∀ a, xkOf R ω t R.H0 x.cs a = xkOf R ω' t (R.addC i).H0 x.cs a
  yk : ∀ a, ykOf R ω t R.H0 x.cs a = ykOf R ω' t (R.addC i).H0 x.cs a
  peek : ∀ j ∈ R.hon R.places, ∀ J, R.send (view R.C ω j J) .nil j [] = R.send (view R.C ω' j J) .nil j []
  late : R.kind = .batch → ∀ y : Ix, y.2.1 = .late → ω.1 y = ω'.1 y
def SpecKB (P : Par → Prop) (X : Par → RunSt → Fix → Id → Sec → Om → Om) : Prop :=
  ∀ (R : Par) i t x h ω', R.Ok → (R.addC i).Ok → Open R i → P R → StructKB R t x.cs → ConsAll R ω' t → Supp R x.cs (x.mv.add h) →
    ∃ ω, X R t x i h ω = ω' ∧ Back R i t x h ω' ω

end AD
end E2E
