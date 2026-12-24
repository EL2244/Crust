import Frm.ArrFair
import Frm.LateCor
namespace Frm.Late
open Skel Comp
open Frm.Arr (Call)
variable {Pt Pb In Sl X O HX HY A C : Type}

abbrev NA (Pt In Sl X O HX A : Type) :=
  Ev Pt Sl In ⊕ ((Dl Pt (Lab Sl In) X O ⊕ ((Req Pt (Lab Sl In) X O × List Pt) ⊕ A)) ⊕ HX)
abbrev NC (O HY C : Type) := Unit ⊕ ((Unit ⊕ (O ⊕ C)) ⊕ HY)
abbrev NP (Pt In Sl X O HX HY A C α : Type) := Prog (NA Pt In Sl X O HX A) (NC O HY C) α
variable (Γ : Prg Pt Pb In Sl X O HX HY) (cor : Pt → Bool) (q : Call Pt Pb In Sl O)
/-- Each honest member of the quorum takes the step x. -/
def turn (x : Act Pt Sl In) : NP Pt In Sl X O HX HY A C Unit := askAll (fun i => .inl (.act i 0 x)) (honest cor q.V)
/-- The value of r goes to the honest members of the quorum. -/
def deliver (r : Req Pt (Lab Sl In) X O) : NP Pt In Sl X O HX HY A C O :=
  .ask (.inr (.inl (.inr (.inl (r, q.V))))) fun b => match b with
    | .inr (.inl (.inr (.inl v))) => .ask (.inr (.inl (.inl ((honest cor q.V).map (·, 0, r))))) fun _ => .ret v
    | _ => Prog.fail
/-- Rounds after the values vs: the members take their step, and the value of the next map is delivered. -/
def rounds : Nat → Act Pt Sl In → List O → NP Pt In Sl X O HX HY A C (List O)
  | 0, _, vs => .ret vs
  | n + 1, x, vs => (inR (inR (Γ.next q.a q.p q.m vs).prog)).bind fun o => (turn cor q x).bind fun _ => match o with
    | some φ => (deliver cor q ⟨(q.a, q.m, vs.length + 1), q.W, Γ.G q.a, φ⟩).bind fun v => rounds n (.next q.a q.m) (vs ++ [v])
    | none => .ret vs
/-- A session: one round for the echo on a one-time slot, then d rounds. -/
def session : NP Pt In Sl X O HX HY A C (List O) :=
  if Γ.once then (turn cor q (.begin q.a q.W q.m)).bind fun _ => (deliver cor q (echo Γ q.a q.W q.m)).bind fun _ =>
    rounds Γ cor q q.d (.next q.a q.m) []
  else rounds Γ cor q q.d (.begin q.a q.W q.m) []
/-- **A network that delivers.** It activates only the honest members of the quorum that the session names. -/
def net (A C : Type) : Simu (Call Pt Pb In Sl O ⊕ (A ⊕ HX)) (List O ⊕ (C ⊕ HY)) (NA Pt In Sl X O HX A) (NC O HY C) where
  τ := Unit
  t0 := ()
  step _ z := match z with
    | .inl q => (session Γ cor q).map fun vs => (.inl vs, ())
    | .inr (.inl a) => (inR (inL (inR (inR (call a))))).map fun c => (.inr (.inl c), ())
    | .inr (.inr x) => (inR (inR (call x))).map fun y => (.inr (.inr y), ())

/-- The session names an allowed set among the holders and a quorum of it, whose honest members approved the input. -/
structure Fits (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) (l : List (Appr Pt In)) : Prop where
  use : ∃ H, Γ.W q.a q.p = some H ∧ Z.use H q.W
  ok : P.ok q.W
  opens : B.Q q.W
  sub : q.V ⊆ q.W
  quo : Z.quo q.W q.V
  nodup : q.V.Nodup
  appr : ∀ i ∈ q.V, P.cor i = false → Z.Approved l i q.W q.m
  pos : 0 < q.d
/-- The echo and the maps of the program may open. -/
structure Admits (B : BoxPar Pt X O) : Prop where
  echo : Γ.once = true → B.adm [] fun _ => Γ.o0
  maps : ∀ a p m vs, Std.All (fun o => ∀ φ, o = some φ → B.adm (Γ.G a) φ) (Γ.next a p m vs)

end Frm.Late
