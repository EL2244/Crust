import Frm.PreDef
namespace Frm
open Skel Comp Classical
variable {Pt Pb In HX HY K Out Q Y A C α : Type}

/-- A game that hides a bit b. chal k b q is the challenge on the request q under the key k, and bad q y m holds for the inputs m
whose evaluation voids the challenge y. -/
structure Sec (K In Q Y HX HY : Type) : Type 1 where
  chal : K → Bool → Q → Prog HX HY Y
  bad : Q → Y → In → Prop
/-- The challenge c is void if a bad input has the property p (accepted, or evaluated). -/
def Sec.Void (G : Sec K In Q Y HX HY) (c : Option (Q × Y)) (p : In → Prop) : Prop := ∃ q y m, c = some (q, y) ∧ G.bad q y m ∧ p m
/-- The first request fixes the challenge. Later requests get the same answer. -/
def Sec.once (G : Sec K In Q Y HX HY) (k : K) (b : Bool) (q : Q) : Option (Q × Y) → Prog HX HY (Q × Y)
  | some c => .ret c
  | none => (G.chal k b q).map (q, ·)

def hashH : Prog HX HY α → Prog (SH Pt In HX) (SB Pb HY) α
  | .ret x => .ret x
  | .ask x k => .ask (.hash x) fun a => match a with | .y y => hashH (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => hashH (k b)
def keep (l : List (Appr Pt In)) : SH Pt In HX → List (Appr Pt In) | .approve x => x :: l | _ => l
/-- Request the challenge, or ask whether it is void. -/
inductive CN (Q : Type) | chal (q : Q) | void
/-- **The challenger** knows the key. It passes the honest calls, notes the approvals, and calls H for the challenge. -/
noncomputable def Sec.challenger (G : Sec K In Q Y HX HY) (P : Pol Pt) (once : Bool) (k : K) (b : Bool) :
    Proto (SH Pt In HX) (SB Pb HY) (CN Q) (Y ⊕ Bool) (SH Pt In HX) (SB Pb HY) where
  τ := List (Appr Pt In) × Option (Q × Y)
  t0 := ([], none)
  hon t h := (call h).map fun r => (r, (keep t.1 h, t.2))
  net t n := match n with
    | .chal q => (hashH (G.once k b q t.2)).map fun c => (.inl c.2, (t.1, some c))
    | .void => .ret (.inr (decide (G.Void t.2 (P.Signed once t.1))), t)

abbrev Guess (Pt Pb In HX HY Q Y A C : Type) := Prog (SH Pt In HX ⊕ (CN Q ⊕ A)) (SB Pb HY ⊕ ((Y ⊕ Bool) ⊕ C)) Bool
/-- The guess of T, replaced by false if a bad input is accepted at the end. -/
def Guess.fair (T : Guess Pt Pb In HX HY Q Y A C) : Guess Pt Pb In HX HY Q Y A C :=
  T.bind fun g => .ask (.inr (.inl .void)) fun a => match a with | .inr (.inl (.inr v)) => .ret (g && !v) | _ => Prog.fail
/-- **The game against a system** R k for a key k from gen: the probability that T outputs true when the bit is b. -/
noncomputable def Sec.real (G : Sec K In Q Y HX HY) (P : Pol Pt) (once : Bool) (gen : Dist K)
    (R : K → Res (SH Pt In HX) (SB Pb HY) A C) (T : Guess Pt Pb In HX HY Q Y A C) (b : Bool) : Rat :=
  gen.E fun k => (T.fair.out ((G.challenger P once k b).on (R k)).sys).Pr id

/-- The oracles of the single-party game: H, the algorithm and the challenge. -/
def Sec.oracles (G : Sec K In Q Y HX HY) (F : Alg K Pb In Out HX HY) (k : K) (b : Bool) (s : List In × Option (Q × Y)) :
    HX ⊕ In ⊕ Q → Prog HX HY ((HY ⊕ Out ⊕ Y) × (List In × Option (Q × Y)))
  | .inl x => (call x).map fun y => (.inl y, s)
  | .inr (.inl m) => (F.eval k m).map fun o => (.inr (.inl o), (m :: s.1, s.2))
  | .inr (.inr q) => (G.once k b q s.2).map fun c => (.inr (.inr c.2), (s.1, some c))
/-- **The single-party game**: the probability that B outputs true and called the algorithm on no bad input. -/
noncomputable def Sec.single (G : Sec K In Q Y HX HY) (F : Alg K Pb In Out HX HY) (uY : List HY)
    (B : Pb → Prog (HX ⊕ In ⊕ Q) (HY ⊕ Out ⊕ Y) Bool) (b : Bool) : Rat :=
  F.gen.E fun k => ((((B (F.pub k)).via (G.oracles F k b) ([], none)).map fun r =>
    r.1 && !decide (G.Void r.2.2 (· ∈ r.2.1))).out ⟨Table HX HY, .pure [], lazy uY⟩).Pr id

structure Sec.St (Pt In Q Y : Type) where
  appr : List (Appr Pt In) := []
  given : List Pt := []
  c : Option (Q × Y) := none
/-- One call of T, answered with the oracles of the game. A call of the algorithm on an input that is not accepted ends the run. -/
noncomputable def Sec.answer (G : Sec K In Q Y HX HY) (P : Pol Pt) (once : Bool) (p : Pb) (t : Sec.St Pt In Q Y) :
    SH Pt In HX ⊕ (CN Q ⊕ FA Pt In HX) →
      Prog (HX ⊕ In ⊕ Q) (HY ⊕ Out ⊕ Y) ((SB Pb HY ⊕ ((Y ⊕ Bool) ⊕ FC Pt Pb In Out HY)) × Sec.St Pt In Q Y)
  | .inl (.hash x) => (inL (call x)).map fun y => (.inl (.y y), t)
  | .inl (.approve a) => .ret (.inl .unit, { t with appr := a :: t.appr })
  | .inl (.key i) => .ret (.inl (.key (if i ∈ t.given then some p else none)), t)
  | .inr (.inl (.chal q)) => (inR (inR (call q))).map fun y => (.inr (.inl (.inl y)), { t with c := some ((t.c.map (·.1)).getD q, y) })
  | .inr (.inl .void) => .ret (.inr (.inl (.inr (decide (G.Void t.c (P.Signed once t.appr))))), t)
  | .inr (.inr (.hash x)) => (inL (call x)).map fun y => (.inr (.inr (.y y)), t)
  | .inr (.inr .appr) => .ret (.inr (.inr (.appr t.appr)), t)
  | .inr (.inr .pub) => .ret (.inr (.inr (.pub p)), t)
  | .inr (.inr (.give i)) => .ret (.inr (.inr .unit), { t with given := i :: t.given })
  | .inr (.inr (.eval m)) => if P.Signed once t.appr m then (inR (inL (call m))).map fun o => (.inr (.inr (.out o)), t) else Prog.fail
/-- **The adversary of the single-party game**: it runs T once, without the key, and outputs its guess unless a bad input is accepted. -/
noncomputable def Sec.toSingle (G : Sec K In Q Y HX HY) (P : Pol Pt) (once : Bool)
    (T : Guess Pt Pb In HX HY Q Y (FA Pt In HX) (FC Pt Pb In Out HY)) (p : Pb) : Prog (HX ⊕ In ⊕ Q) (HY ⊕ Out ⊕ Y) Bool :=
  (T.via (G.answer P once p) {}).map fun r => r.1 && !decide (G.Void r.2.c (P.Signed once r.2.appr))

end Frm
