import Frm.Game
namespace Frm
open Skel Comp Classical
variable {Pt Pb In Sl X O HX HY A C : Type}

abbrev IA (Pt In Sl HX A : Type) := EA Pt In Sl ⊕ (A ⊕ HX)
abbrev IC (Pt Pb In O HY C : Type) := EC Pt Pb In O ⊕ (C ⊕ HY)
abbrev IP (Pt Pb In Sl O HX HY A C α : Type) := Prog (IA Pt In Sl HX A) (IC Pt Pb In O HY C) α
/-- Log and deliveries of F_open, and the values opened so far in each session. -/
structure SBox (Pt In Sl X O : Type) where
  log : List (Pt × Req Pt (Lab Sl In) X O × O) := []
  allowed : List (Pt × Req Pt (Lab Sl In) X O) := []
  vals : Sl × Option In → List O := fun _ => []
def SBox.Asked (t : SBox Pt In Sl X O) (i : Pt) (r : Req Pt (Lab Sl In) X O) : Prop := ∃ v, (i, r, v) ∈ t.log

def hold (i : Pt) (g : Nat) : IP Pt Pb In Sl O HX HY A C (Option Pb) :=
  .ask (.inl (.hold i g)) fun a => match a with | .inl (.pub o) => .ret o | _ => Prog.fail
def holdAll (i : Pt) : List Nat → IP Pt Pb In Sl O HX HY A C Bool
  | [] => .ret true
  | g :: l => (hold i g).bind fun o => if o.isSome then holdAll i l else .ret false
/-- The value of the request r: an echo, a value opened before, or the next value of the ideal execution. -/
noncomputable def value (Γ : Prg Pt Pb In Sl X O HX HY) (t : SBox Pt In Sl X O) (r : Req Pt (Lab Sl In) X O) :
    IP Pt Pb In Sl O HX HY A C (O × SBox Pt In Sl X O) :=
  match r.lab.2.2 with
  | 0 => .ret (Γ.o0, t)
  | n + 1 => match (t.vals (Γ.name r.lab.1 r.lab.2.1))[n]? with
    | some v => .ret (v, t)
    | none => .ask (.inl (.bind r.lab.1 r.lab.2.1)) fun _ => .ask (.inl (.opn r.lab.1 r.lab.2.1)) fun a => match a with
      | .inl (.val (some v)) =>
        .ret (v, { t with vals := put t.vals (Γ.name r.lab.1 r.lab.2.1) (t.vals (Γ.name r.lab.1 r.lab.2.1) ++ [v]) })
      | _ => Prog.fail
noncomputable def logged (t : SBox Pt In Sl X O) (i : Pt) (r : Req Pt (Lab Sl In) X O) : Option O :=
  (t.log.find? fun x => x.1 = i ∧ x.2.1 = r).map (·.2.2)
/-- The calls of a party, answered over the ideal execution. -/
noncomputable def impl (Γ : Prg Pt Pb In Sl X O HX HY) (B : BoxPar Pt X O) (t : SBox Pt In Sl X O) :
    RH Pt In Sl X O HX → IP Pt Pb In Sl O HX HY A C ((BB Pb O ⊕ HY) × SBox Pt In Sl X O)
  | .inl (.info i g) => (hold i g).map fun o => (.inl (.pub o), t)
  | .inl (.opn i r) =>
    if B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn then (holdAll i r.G).bind fun b =>
      if b then (value Γ t r).map fun x => (.inl (.bit true), { x.2 with log := (i, r, x.1) :: x.2.log })
      else .ret (.inl (.bit false), t)
    else .ret (.inl (.bit false), t)
  | .inl (.get i r) => .ret (.inl (.val (if (i, r) ∈ t.allowed then logged t i r else none)), t)
  | .inr x => (inR (inR (call x))).map fun y => (.inr y, t)

abbrev Phases (Pt Pb In Sl X O : Type) := Pt → Sl × Option In → Phase Pt Pb In Sl X O
noncomputable def simRun (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (A C : Type) :
    Simu ((Pt × Act Sl In) ⊕ ((BN Pt (Lab Sl In) X O ⊕ A) ⊕ HX)) (Unit ⊕ ((BD Pt (Lab Sl In) X O ⊕ C) ⊕ HY))
      (IA Pt In Sl HX A) (IC Pt Pb In O HY C) where
  τ := Phases Pt Pb In Sl X O × SBox Pt In Sl X O
  t0 := (fun _ _ => .idle, {})
  step s q := match q with
    | .inl (i, x) => if P.cor i then .ret (.inl (), s) else .ask (.inl .appr) fun a => match a with
      | .inl (.appr l) => ((party Γ P.ok i ⟨l, s.1 i⟩ x).via (impl Γ B) s.2).map fun r => (.inl (), (put s.1 i r.1.ph, r.2))
      | _ => Prog.fail
    | .inr (.inl (.inl .log)) => .ret (.inr (.inl (.inl (.log s.2.log))), s)
    | .inr (.inl (.inl (.allow i r))) =>
      if s.2.Asked i r ∧ ∀ j ∈ r.W, B.cor j = false → s.2.Asked j r then
        .ret (.inr (.inl (.inl (.bit true))), (s.1, { s.2 with allowed := (i, r) :: s.2.allowed }))
      else .ret (.inr (.inl (.inl (.bit false))), s)
    | .inr (.inl (.inr a)) => (inR (inL (call a))).map fun c => (.inr (.inl (.inr c)), s)
    | .inr (.inr x) => (inR (inR (call x))).map fun y => (.inr (.inr y), s)

end Frm
