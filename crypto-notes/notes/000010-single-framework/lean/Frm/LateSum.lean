import Frm.AdWMix
namespace Frm.Late.Sum
open Skel Comp Classical
open Frm.Ad (VN VD All)
open Frm.Ad.W (Shown)
variable {Pt Pb In Sl X O HX HY A C : Type}

/-- As Late.party, with no echo. A one-time slot is still spent once. -/
noncomputable def party (Γ : Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) (Z : Par Pt) (i : Pt) (n : Nat)
    (l : List (Appr Pt In)) (s : Phs Pt Pb In Sl X O) : Act Pt Sl In → LP Pt Pb In Sl X O HX HY (Phs Pt Pb In Sl X O)
  | .begin a W m => match s (Γ.name a m) with
    | .idle => (infos i (Γ.G a)).bind fun o => match o with
      | some p =>
        if (∃ H, Γ.W a p = some H ∧ Z.use H W) ∧ ok W ∧ i ∈ W ∧ Z.Approved l i W m then
          (advance Γ i a p W m []).map (put s (Γ.name a m))
        else .ret s
      | none => .ret s
    | _ => .ret s
  | .next a m => match s (Γ.name a m) with
    | .wait p m' vs r => .ask (.inl (.get i n r)) fun b => match b with
      | .inl (.val (some v)) => (advance Γ i a p r.W m' (vs ++ [v])).map (put s (Γ.name a m))
      | _ => .ret s
    | _ => .ret s
noncomputable def run (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) :
    Proto (SH Pt In HX) (SB Pb HY) (Ev Pt Sl In) Unit (LH Pt In Sl X O HX) (BB Pb O ⊕ HY) where
  τ := (Pt → List (Appr Pt In)) × Procs Pt Pb In Sl X O
  t0 := (fun _ => [], fun _ _ => .idle)
  hon := (Late.run Γ P Z).hon
  net s q := match q with
    | .act i n x => if Runs P.cor Z.res i n then (party Γ P.ok Z i n (s.1 i) (s.2 (i, n)) x).map fun t =>
        ((), (s.1, put s.2 (i, n) t)) else .ret ((), s)
    | .copy i n n' => .ret ((), (s.1, copied Z.res s.2 i n n'))
/-- **Late signer sets and copies of processes with no echo**, on an MPC layer R. -/
noncomputable def scheme (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (uY : List HY)
    (R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C) := (run Γ P Z).on ((proc.on R).par (oracle uY))

/-- The copy of the resource logs no value. -/
noncomputable def impl (Γ : Prg Pt Pb In Sl X O HX HY) (B : BoxPar Pt X O) (t : SB' Pt In Sl X O) :
    LH Pt In Sl X O HX → IP Pt Pb In Sl O HX HY A C ((BB Pb O ⊕ HY) × SB' Pt In Sl X O)
  | .inl (.opn i r) =>
    if B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn then (holdAll i r.G).map fun b =>
      (.inl (.bit b), { t with log := if b then (i, r, Γ.o0) :: t.log else t.log })
    else .ret (.inl (.bit false), t)
  | .inl (.get i n r) => .ret (.inl (.val (if (i, n, r) ∈ t.dl ∧ (i, r) ∈ t.allowed then
      (t.vs (Γ.name r.lab.1 r.lab.2.1))[r.lab.2.2 - 1]? else none)), t)
  | q => Late.impl Γ B t q
abbrev OutA (Pt In Sl X O HX A : Type) := Ev Pt Sl In ⊕ ((Dl Pt (Lab Sl In) X O ⊕ (VN Pt (Lab Sl In) X O ⊕ A)) ⊕ HX)
abbrev OutC (Pt In Sl X O HY C : Type) := Unit ⊕ ((Unit ⊕ (VD Pt (Lab Sl In) X O ⊕ C)) ⊕ HY)
/-- It runs the code of the processes on public values, and opens the ideal execution when a value is revealed or delivered. -/
noncomputable def sim (sum : Lab Sl In → Bool) (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) (A C : Type) :
    Simu (OutA Pt In Sl X O HX A) (OutC Pt In Sl X O HY C) (EA Pt In Sl ⊕ (A ⊕ HX)) (EC Pt Pb In O ⊕ (C ⊕ HY)) where
  τ := Procs Pt Pb In Sl X O × SB' Pt In Sl X O
  t0 := (fun _ _ => .idle, {})
  step s q := match q with
    | .inl (.act i n x) => if Runs P.cor Z.res i n then .ask (.inl .appr) fun a => match a with
        | .inl (.appr l) => ((party Γ P.ok Z i n (l.filter (·.1 = i)) (s.1 (i, n)) x).via (impl Γ B) s.2).map fun r =>
            (.inl (), (put s.1 (i, n) r.1, r.2))
        | _ => Prog.fail
      else .ret (.inl (), s)
    | .inl (.copy i n n') => .ret (.inl (), (copied Z.res s.1 i n n', s.2))
    | .inr (.inl (.inl l)) => .ret (.inr (.inl (.inl ())), (s.1, { s.2 with dl := l }))
    | .inr (.inl (.inr (.inl .log))) => .ret (.inr (.inl (.inr (.inl (.log (s.2.log.map fun x => (x.1, x.2.1)))))), s)
    | .inr (.inl (.inr (.inl (.allow i r)))) =>
      if (∃ v, (i, r, v) ∈ s.2.log) ∧ All B.cor s.2.log r then (value Γ s.2.vs r.lab).map fun x =>
        (.inr (.inl (.inr (.inl (.bit true)))), (s.1, { s.2 with vs := x.2, allowed := (i, r) :: s.2.allowed }))
      else .ret (.inr (.inl (.inr (.inl (.bit false)))), s)
    | .inr (.inl (.inr (.inl (.look r)))) =>
      if Shown sum B.cor s.2.log r then (value Γ s.2.vs r.lab).map fun x =>
        (.inr (.inl (.inr (.inl (.val (some x.1))))), (s.1, { s.2 with vs := x.2 }))
      else .ret (.inr (.inl (.inr (.inl (.val none)))), s)
    | .inr (.inl (.inr (.inr a))) => .ask (.inr (.inl a)) fun c => match c with
        | .inr (.inl c) => .ret (.inr (.inl (.inr (.inr c))), s) | _ => Prog.fail
    | .inr (.inr x) => .ask (.inr (.inr x)) fun c => match c with | .inr (.inr y) => .ret (.inr (.inr y), s) | _ => Prog.fail

end Frm.Late.Sum
