import Frm.GatAlg
import Frm.SumSim
namespace Frm.Sum
open Skel Comp Classical Lean.Grind
variable {Pt K Pb L X M U O A C : Type} [CommRing K] [Mod K O]

/-- Sums alone, for any maps that Q' admits. -/
noncomputable def qbox (cor : Pt → Bool) (x0 : X) (Q' : GReq Pt L X O → Prop) :
    Proto (BH Pt L X O ⊕ (Pt × GReq Pt L X O)) (BB Pb O) (BN Pt L X O ⊕ GN Pt L X O) (BD Pt L X O ⊕ GD Pt L X O)
      (Pt × Nat) (Option (Pb × X)) := gbox ⟨cor, fun _ => False, fun _ _ => True, x0⟩ Q'
def errs (K : Type) [CommRing K] [Mod K O] (x : GReq Pt L X O) (v : Nat → X) : List O := x.chk.map fun c => c.1 v + neg K c.2
/-- Record g carries a mask u g. The product of a mask and a list of errors is 0 if all errors are 0. Otherwise, when the errors fit the record, a shift of this
mask, which keeps the distribution D and the other masks, adds any value to it. -/
structure Cover (K : Type) [CommRing K] [Mod K O] (U M : Type) (D : Dist U) (d : Dist O) where
  cov : U → Nat → M
  mul : M → List O → O
  m0 : M
  zero : ∀ a e, (∀ y ∈ e, y = 0) → mul a e = 0
  /-- the records with a mask, and the lists of errors that it hides -/
  fit : Nat → List O → Prop
  sh : Nat → List O → O → U → U
  pres : ∀ g e δ (G : U → Rat), D.E (fun u => G (sh g e δ u)) = D.E G
  own : ∀ g e δ u, fit g e → (∃ y ∈ e, y ≠ 0) → mul (cov (sh g e δ u) g) e = mul (cov u g) e + δ
  keep : ∀ g e δ u g', g' ≠ g → cov (sh g e δ u) g' = cov u g'
variable {D : Dist U} {d : Dist O} (V : Cover K U M D d) (γ : GReq Pt L X O → Nat)
abbrev LReq (Pt L X M O : Type) := GReq Pt (GReq Pt L X O × Bool) (X × M) O
/-- The request below. With live = false it only loads the records. -/
def tr (x : GReq Pt L X O) (live : Bool) : LReq Pt L X M O :=
  ⟨⟨(x, live), x.r.W, x.r.G, fun v => if live then
    (if x.gate then x.r.fn (fun g => (v g).1) + V.mul (v (γ x)).2 (errs K x fun g => (v g).1) else x.r.fn fun g => (v g).1)
    else 0⟩, [], false⟩
/-- A party uses a mask for one request. -/
def Live (used : Nat → Option (GReq Pt L X O)) (x : GReq Pt L X O) : Prop := x.gate = true → ∀ y, used (γ x) = some y → y = x
noncomputable def gater (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) :
    Proto (GH Pt L X O) (BB Pb O) Empty Empty (GH Pt (GReq Pt L X O × Bool) (X × M) O) (BB Pb O) where
  τ := Pt → Nat → Option (GReq Pt L X O)
  t0 := fun _ _ => none
  hon s q := match q with
    | .inl (.info i g) => (call (.inl (.info i g))).map fun a => (a, s)
    | .inl (.opn _ _) => .ret (.bit false, s)
    | .inl (.get _ _) => .ret (.val none, s)
    | .inr (i, x) => if B.cor i = false ∧ i ∈ x.r.W ∧ Q' x ∧ x.Ok B then
        (call (.inr (i, tr V γ x (decide (Live γ (s i) x))))).map fun a => (a, match a with
          | .bit true => if x.gate = true ∧ s i (γ x) = none then put s i (put (s i) (γ x) (some x)) else s
          | _ => s)
      else .ret (.bit false, s)
  net _ q := q.elim
/-- The first conditional request of i on the mask g in the log (newest first). -/
noncomputable def firstUse : List (Pt × GReq Pt L X O) → Pt → Nat → Option (GReq Pt L X O)
  | [], _, _ => none
  | e :: l, i, g => (firstUse l i g).or (if e.1 = i ∧ e.2.gate = true ∧ γ e.2 = g then some e.2 else none)
noncomputable def trLog : List (Pt × GReq Pt L X O) → List (Pt × LReq Pt L X M O)
  | [] => []
  | e :: l => (e.1, tr V γ e.2 (decide (Live γ (firstUse γ l e.1) e.2))) :: trLog l
abbrev CA (Pt L X M O A : Type) := Empty ⊕ JA Pt (GReq Pt L X O × Bool) (X × M) O A
abbrev CC (Pt L X M O C : Type) := Empty ⊕ JC Pt (GReq Pt L X O × Bool) (X × M) O C
def gLog : Prog (JA Pt L X O A) (JC Pt L X O C) (List (Pt × GReq Pt L X O)) :=
  .ask (.inl (.inr .log)) fun a => match a with | .inl (.inr (.log l)) => .ret l | _ => Prog.fail
noncomputable def covSim (cor : Pt → Bool) (A C : Type) : Simu (CA Pt L X M O A) (CC Pt L X M O C) (JA Pt L X O A) (JC Pt L X O C) where
  τ := Nat → Option O
  t0 := fun _ => none
  step s q := match q with
    | .inl e => e.elim
    | .inr (.inl (.inl .log)) => .ret (.inr (.inl (.inl (.log []))), s)
    | .inr (.inl (.inl (.allow _ _))) => .ret (.inr (.inl (.inl (.bit false))), s)
    | .inr (.inl (.inr .log)) => gLog.map fun l => (.inr (.inl (.inr (.log (trLog V γ l)))), s)
    | .inr (.inl (.inr (.look y))) => gLog.bind fun l =>
      if AllAsked cor (trLog V γ l) y then
        (if y.r.lab.2 then .ask (.inl (.inr (.look y.r.lab.1))) fun b => match b, s (γ y.r.lab.1) with
          | .inl (.inr (.val (some v))), _ => .ret (.inr (.inl (.inr (.val (some v)))), s)
          | _, some w => .ret (.inr (.inl (.inr (.val (some w)))), s)
          | _, none => .coin d fun w => .ret (.inr (.inl (.inr (.val (some w)))), put s (γ y.r.lab.1) (some w))
        else .ret (.inr (.inl (.inr (.val (some 0)))), s))
      else .ret (.inr (.inl (.inr (.val none))), s)
    | .inr (.inr a) => (inR (call a)).map fun c => (.inr (.inr c), s)
/-- A conditional request reads the record of its mask, its errors fit, and the requests on one mask name one set. -/
def Covered (Q' : GReq Pt L X O → Prop) : Prop := ∀ x, Q' x → x.gate = true →
  γ x ∈ x.r.G ∧ (∀ v, V.fit (γ x) (errs K x v)) ∧ ∀ y, Q' y → y.gate = true → γ y = γ x → y.r.W = x.r.W
/-- The source with a mask beside each record. -/
noncomputable def covered (S : Src Pt Pb X A C) : Src Pt Pb (X × M) A C := withMask S D fun u g x => (x, V.cov u g)

end Frm.Sum
