import MoulinUnaided.Statement.AdaptiveReduction
import MoulinUnaided.Proof.Linear
import MoulinUnaided.Proof.Sharing
import Adaptive.Proof.Lead
import Common.Tools.Coupled
/-! # How a real batch and the reduction's batch correspond, once the later corruptions are known -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin Finset Classical Function
open _root_.Adaptive.Lead (Match left)

theorem lead_eq : lead = _root_.Adaptive.Lead.lead := rfl
theorem donor_eq : donor = _root_.Adaptive.Lead.donor := rfl

/-- The values that move between parties: padded shares and dithers. -/
abbrev Elem := Pads × (Fin 8 → Fin 4 → Pair)
def Session.elem (x : Session) (ps : Finset ℕ) (pt : ℕ → Point) (j : ℕ) : Elem := (x.padded ps (pt j) j, (x.part j).dithers)
/-- The stored shares differ by a sharing of `K` that is 0 at all parties of `l`. -/
def Points (c : Committee τ) (l : List ℕ) (K : Point) (pt pt' : ℕ → Point) : Prop :=
  ∀ j, pt j = pt' j + if j ∈ c.parties then (vanish Fp c (· ∈ l) j • K.1, vanish Fq c (· ∈ l) j • K.2) else 0
/-- The real batch `x` with the totals `tot` and the reduction's batch `x'`, for the honest parties `H` and the later
corruptions `rem`. The survivor holds the element `top`. -/
structure Link (ps : Finset ℕ) (pt pt' : ℕ → Point) (x x' : Session) (H : Finset ℕ) (rem : List ℕ) (tot : BatchShare)
    (top : Elem) : Prop where
  old : x'.old = x.old
  S : x'.S = x.S
  k : x'.k = x.k
  A : x'.A = x.A
  pub : x'.pub = x.pub
  share : ∀ j ∈ H, (x.part j).share = (x'.part j).share
  rest : x.rest = x'.rest + tot
  elems : Match rem H (x.elem ps pt) (x'.elem ps pt')
  shown : ∀ j ∉ H, x.part j = x'.part j
  top : x.elem ps pt (lead (left H rem)) = top
/-- The committee is small enough, and the parties of `l` stay below its threshold. -/
def Few (c : Committee τ) (l : List ℕ) : Prop := #c.parties ≤ 128 ∧ #(c.parties.filter (· ∈ l)) < c.T
/-- `H` is the honest part of a signer set `S` while the parties of `rem` are still to fall, and `l` lists all that ever fall. -/
structure Set' (c : Committee τ) (l rem : List ℕ) (S H : Finset ℕ) : Prop where
  sub : S ⊆ c.parties
  big : c.T ≤ #S
  inside : H ⊆ S
  last : left H rem = S.filter (· ∉ l)
/-- The real key session `x` with the totals `tot` and the reduction's `x'`. The survivor holds the wide masks `w`. -/
structure KLink (x x' : Keyed) (H : Finset ℕ) (rem : List ℕ) (tot : KeyingShare) (w : Wide ℤ) : Prop where
  old : x'.old = x.old
  S : x'.S = x.S
  c : x'.c = x.c
  share : ∀ j ∈ H, x.share j = x'.share j
  rest : x.rest = x'.rest + tot
  elems : Match rem H x.wide x'.wide
  shown : ∀ j ∉ H, x.share j = x'.share j ∧ x.wide j = x'.wide j
  top : x.wide (lead (left H rem)) = w
/-- The difference in the masks of the lists at party `j`. `plan` names the weights and the corrupt receivers at the time when
the lists open, if they do, and `done` says that they have opened. -/
def listShift (c : Committee τ) (l : List ℕ) (plan : Option (Weights × Finset ℕ)) (done : Bool) (w : Wide Fq) (j : ℕ) : Fin 21 → Fq :=
  match plan with
  | none => vanish Fq c (· ∈ l) j • w.2
  | some (g, C) => (if done then 0 else vanish Fq c (· ∈ C) j • listing g w) - vanish Fq c (· ∈ l) j • listing g (w.1, 0)
def Dealts (c : Committee τ) (l : List ℕ) (plan : Option (Weights × Finset ℕ)) (done : Bool) (M : Auth) (w : Wide Fq)
    (d d' : ℕ → Dealt) : Prop :=
  ∀ j, d j = d' j + if j ∈ c.parties then
    (vanish Fp c (· ∈ l) j • M, vanish Fq c (· ∈ l) j • w.1, listShift c l plan done w j) else 0
/-- The plan for the lists can still come true. -/
def Plan (c : Committee τ) (l : List ℕ) (bad : ℕ → Prop) (plan : Option (Weights × Finset ℕ)) : Prop :=
  ∀ y ∈ plan, c.parties.filter bad ⊆ y.2 ∧ y.2 ⊆ c.parties.filter (· ∈ l)
end MoulinUnaided.Adaptive
