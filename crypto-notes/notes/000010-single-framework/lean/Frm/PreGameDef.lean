import Frm.PreDef
namespace Frm.Pre
open Skel Classical
variable {Pt Pb Pp In Out Sg HX HY : Type}

abbrev TQ (Pt In HX : Type) := SH Pt In HX ⊕ QA Pt In HX
abbrev TA (Pt Pb Pp In Out HY : Type) := SB Pb HY ⊕ QC Pt Pb Pp In Out HY
/-- One call of T, with the approvals and the parties that have the key. -/
noncomputable def toImpl (p : Pb) (t : List (Appr Pt In) × List Pt) :
    TQ Pt In HX → Prog (GQ In HX) (GA Pp Out HY) (TA Pt Pb Pp In Out HY × (List (Appr Pt In) × List Pt))
  | .inl (.hash x) => .ask (.inl x) fun a => match a with | .inl y => .ret (.inl (.y y), t) | _ => Prog.fail
  | .inl (.approve a) => .ret (.inl .unit, (a :: t.1, t.2))
  | .inl (.key i) => .ret (.inl (.key (if i ∈ t.2 then some p else none)), t)
  | .inr (.hash x) => .ask (.inl x) fun a => match a with | .inl y => .ret (.inr (.y y), t) | _ => Prog.fail
  | .inr .appr => .ret (.inr (.appr t.1), t)
  | .inr .pub => .ret (.inr (.pub p), t)
  | .inr (.give i) => .ret (.inr .unit, (t.1, i :: t.2))
  | .inr (.pre j) => .ask (.inr (.inl j)) fun a => match a with | .inr (.inl (some z)) => .ret (.inr (.part z), t) | _ => Prog.fail
  | .inr (.fin j m) => .ask (.inr (.inr (j, m))) fun a => match a with
    | .inr (.inr (some o)) => .ret (.inr (.out o), t) | _ => Prog.fail
/-- **The adversary of the game**: it runs T once and passes the calls of H, pre and fin on. -/
noncomputable def toPre (T : Prog (TQ Pt In HX) (TA Pt Pb Pp In Out HY) (Pt × In × Sg)) (p : Pb) :
    Prog (GQ In HX) (GA Pp Out HY) (In × Sg) := (T.via (toImpl p) ([], [])).map fun r => r.1.2

/-- Counts of the calls of H and of fin, by T and in the game. -/
def tH : TQ Pt In HX → Nat | .inl (.hash _) => 1 | .inr (.hash _) => 1 | _ => 0
def tF : TQ Pt In HX → Nat | .inr (.fin _ _) => 1 | _ => 0
def gH : GQ In HX → Nat | .inl _ => 1 | _ => 0
def gF : GQ In HX → Nat | .inr (.inr _) => 1 | _ => 0

end Frm.Pre
