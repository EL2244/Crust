import Frm.ArrFair
namespace Frm.Arr.Echo
open Skel Comp
variable {Pt Pb In Sl X O HX HY A C : Type}

abbrev NA (Pt In Sl X O HX A : Type) := (Pt × Act Sl In) ⊕ (((Req Pt (Lab Sl In) X O × List Pt) ⊕ A) ⊕ HX)
abbrev NC (O HY C : Type) := Unit ⊕ ((O ⊕ C) ⊕ HY)
abbrev NP (Pt In Sl X O HX HY A C α : Type) := Prog (NA Pt In Sl X O HX A) (NC O HY C) α
/-- Activate each party of the list. -/
def each (x : Act Sl In) : List Pt → NP Pt In Sl X O HX HY A C Unit
  | [] => .ret ()
  | i :: l => .ask (.inl (i, x)) fun _ => each x l
def deliver (r : Req Pt (Lab Sl In) X O) : NP Pt In Sl X O HX HY A C O := inR (inL (inL (call (r, r.W))))
variable (Γ : Prg Pt Pb In Sl X O HX HY) (cor : Pt → Bool) (q : Call Pt Pb In Sl O)
/-- In each step: compute the next map, activate the honest members with x, deliver the value. -/
def steps : Nat → Act Sl In → List O → NP Pt In Sl X O HX HY A C (List O)
  | 0, _, vs => .ret vs
  | j + 1, x, vs => (inR (inR (Γ.next q.a q.p q.m vs).prog)).bind fun o => (each x (honest cor q.W)).bind fun _ => match o with
    | some φ => (deliver ⟨(q.a, q.m, vs.length + 1), q.W, Γ.G q.a, φ⟩).bind fun v => steps j (.next q.a q.m) (vs ++ [v])
    | none => .ret vs
def session : NP Pt In Sl X O HX HY A C (List O) :=
  if Γ.once then (each (.begin q.a q.m) (honest cor q.W)).bind fun _ =>
    (deliver ⟨(q.a, q.m, 0), q.W, [], fun _ => Γ.o0⟩).bind fun _ => steps Γ cor q q.d (.next q.a q.m) []
  else steps Γ cor q q.d (.begin q.a q.m) []
/-- **The network that runs sessions of the parties' protocol.** -/
def net (A C : Type) : Simu (Call Pt Pb In Sl O ⊕ (A ⊕ HX)) (List O ⊕ (C ⊕ HY)) (NA Pt In Sl X O HX A) (NC O HY C) where
  τ := Unit
  t0 := ()
  step _ q := match q with
    | .inl q => (session Γ cor q).map fun vs => (.inl vs, ())
    | .inr (.inl a) => (inR (inL (inR (call a)))).map fun c => (.inr (.inl c), ())
    | .inr (.inr x) => (inR (inR (call x))).map fun y => (.inr (.inr y), ())
/-- The slot names the set W, which is allowed, all of W takes part, and its honest members have approved the input. -/
structure May (P : Pol Pt) (Q : List Pt → Prop) (q : Call Pt Pb In Sl O) (l : List (Appr Pt In)) : Prop where
  all : q.V = q.W
  set : Γ.W q.a q.p = some q.W
  nodup : q.W.Nodup
  ok : P.ok q.W
  opens : Q q.W
  appr : ∀ i ∈ q.W, P.cor i = false → Approved l i q.W q.m
  pos : Γ.once = true ∨ 0 < q.d

end Frm.Arr.Echo
