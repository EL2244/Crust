import Frm.AdV
import Frm.RunRel
namespace Frm.Ad.W
open Skel Comp Classical
open Frm.Run (nmOf nameR)
variable {Pt Pb In Sl L X O HX HY A C : Type}
abbrev BN := VN
abbrev BD := VD
noncomputable abbrev box := @vbox
noncomputable abbrev boxA := @vboxA

noncomputable def pstep (Γ : Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) (i : Pt) (ap : List Pt → In → Prop)
    (x : Phase Pt Pb In Sl X O) : Act Sl In → RP Pt Pb In Sl X O HX HY (Phase Pt Pb In Sl X O)
  | .begin a m => match x with
    | .idle => (infos i (Γ.G a)).bind fun o => match o.bind fun p => (Γ.W a p).map (p, ·) with
      | some (p, W) => if ok W ∧ i ∈ W ∧ ap W m then advance Γ i a p W m [] else .ret .idle
      | none => .ret .idle
    | x => .ret x
  | .next a _ => match x with
    | .wait p m' vs r => .ask (.inl (.get i r)) fun b => match b with
      | .inl (.val (some v)) => advance Γ i a p r.W m' (vs ++ [v])
      | _ => .ret (.wait p m' vs r)
    | x => .ret x
/-- As party of Prog.lean, with no echo. A one-time slot is still spent once. -/
noncomputable def party (Γ : Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) (i : Pt) (s : PSt Pt Pb In Sl X O) (q : Act Sl In) :
    RP Pt Pb In Sl X O HX HY (PSt Pt Pb In Sl X O) :=
  (pstep Γ ok i (Approved s.appr i) (s.ph (nmOf Γ q)) q).map fun x => { s with ph := put s.ph (nmOf Γ q) x }
noncomputable def run (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) :
    Proto (SH Pt In HX) (SB Pb HY) (Pt × Act Sl In) Unit (RH Pt In Sl X O HX) (BB Pb O ⊕ HY) where
  τ := Pt → PSt Pt Pb In Sl X O
  t0 := fun _ => {}
  hon := (Frm.run Γ P).hon
  net s q := if P.cor q.1 then .ret ((), s) else (party Γ P.ok q.1 (s q.1) q.2).map fun t => ((), put s q.1 t)
noncomputable def scheme (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (uY : List HY)
    (R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C) := (run Γ P).on (R.par (oracle uY))
noncomputable def runA (Γ : Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) :
    Proto (SH Pt In HX ⊕ Pt) (SB Pb HY ⊕ Unit) ((Pt × Act Sl In) ⊕ Pt) (Unit ⊕ Option (Late.Phs Pt Pb In Sl X O))
      ((BH Pt (Lab Sl In) X O ⊕ Pt) ⊕ HX) ((BB Pb O ⊕ Unit) ⊕ HY) where
  τ := PS Pt Pb In Sl X O
  t0 := (fun _ => {}, [])
  hon s q := match q with
    | .inl q => (up ((run Γ (pol ok s.2)).hon s.1 q)).map fun r => (.inl r.1, (r.2, s.2))
    | .inr i => .ask (.inl (.inr i)) fun _ => .ret (.inr (), (s.1, i :: s.2))
  net s q := match q with
    | .inl x => (up ((run Γ (pol ok s.2)).net s.1 x)).map fun r => (.inl r.1, (r.2, s.2))
    | .inr i => .ret (.inr (if i ∈ s.2 then some (s.1 i).ph else none), s)
/-- **The scheme with no echo**, on an MPC layer with adaptive corruptions. -/
noncomputable def schemeA (Γ : Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) (uY : List HY)
    (R : Res (BH Pt (Lab Sl In) X O ⊕ Pt) (BB Pb O ⊕ Unit) A C) := (runA Γ ok).on (R.par (oracle uY))

/-- The copy of F_open logs no value. -/
noncomputable def impl (Γ : Prg Pt Pb In Sl X O HX HY) (B : BoxPar Pt X O) (t : SBox Pt In Sl X O) :
    RH Pt In Sl X O HX → IP Pt Pb In Sl O HX HY A C ((BB Pb O ⊕ HY) × SBox Pt In Sl X O)
  | .inl (.info i g) => (hold i g).map fun o => (.inl (.pub o), t)
  | .inl (.opn i r) =>
    if B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn then (holdAll i r.G).map fun b =>
      (.inl (.bit b), { t with log := if b then (i, r, Γ.o0) :: t.log else t.log })
    else .ret (.inl (.bit false), t)
  | .inl (.get i r) => .ret (.inl (.val (if (i, r) ∈ t.allowed then (t.vals (nameR Γ r))[r.lab.2.2 - 1]? else none)), t)
  | .inr x => (inR (inR (call x))).map fun y => (.inr y, t)
noncomputable def simRun (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (A C : Type) :
    Simu ((Pt × Act Sl In) ⊕ ((BN Pt (Lab Sl In) X O ⊕ A) ⊕ HX)) (Unit ⊕ ((BD Pt (Lab Sl In) X O ⊕ C) ⊕ HY))
      (IA Pt In Sl HX A) (IC Pt Pb In O HY C) where
  τ := Phases Pt Pb In Sl X O × SBox Pt In Sl X O
  t0 := (fun _ _ => .idle, {})
  step s q := match q with
    | .inl (i, x) => if P.cor i then .ret (.inl (), s) else .ask (.inl .appr) fun a => match a with
      | .inl (.appr l) => ((party Γ P.ok i ⟨l, s.1 i⟩ x).via (impl Γ B) s.2).map fun r => (.inl (), (put s.1 i r.1.ph, r.2))
      | _ => Prog.fail
    | .inr (.inl (.inl .log)) => .ret (.inr (.inl (.inl (.log (s.2.log.map fun x => (x.1, x.2.1))))), s)
    | .inr (.inl (.inl (.allow i r))) =>
      if s.2.Asked i r ∧ All B.cor s.2.log r then (value Γ s.2 r).map fun x =>
        (.inr (.inl (.inl (.bit true))), (s.1, { x.2 with allowed := (i, r) :: x.2.allowed }))
      else .ret (.inr (.inl (.inl (.bit false))), s)
    | .inr (.inl (.inl (.look r))) =>
      if All B.cor s.2.log r then (value Γ s.2 r).map fun x => (.inr (.inl (.inl (.val (some x.1)))), (s.1, x.2))
      else .ret (.inr (.inl (.inl (.val none))), s)
    | .inr (.inl (.inr a)) => (inR (inL (call a))).map fun c => (.inr (.inl (.inr c)), s)
    | .inr (.inr x) => (inR (inR (call x))).map fun y => (.inr (.inr y), s)

abbrev SQ (Pt In Sl X O HX A : Type) := ((Pt × Act Sl In) ⊕ Pt) ⊕ (((BN Pt (Lab Sl In) X O ⊕ A) ⊕ Unit) ⊕ HX)
abbrev SD (Pt Pb In Sl X O HY C : Type) :=
  (Unit ⊕ Option (Late.Phs Pt Pb In Sl X O)) ⊕ (((BD Pt (Lab Sl In) X O ⊕ C) ⊕ List Pt) ⊕ HY)
def ans : Unit ⊕ ((BD Pt (Lab Sl In) X O ⊕ C) ⊕ HY) → SD Pt Pb In Sl X O HY C
  | .inl u => .inl (.inl u)
  | .inr (.inl c) => .inr (.inl (.inl c))
  | .inr (.inr y) => .inr (.inr y)
noncomputable def simAt (Γ : Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) (B : BoxPar Pt X O) (c : List Pt)
    (t : ST Pt Pb In Sl X O) : SQ Pt In Sl X O HX A → IP Pt Pb In Sl O HX HY A C (SD Pt Pb In Sl X O HY C × ST Pt Pb In Sl X O)
  | .inl (.inl x) => ((simRun Γ (pol ok c) (par B c) A C).step t (.inl x)).map fun r => (ans r.1, r.2)
  | .inl (.inr i) => .ret (.inl (.inr (if i ∈ c then some (t.1 i) else none)), t)
  | .inr (.inl (.inl a)) => ((simRun Γ (pol ok c) (par B c) A C).step t (.inr (.inl a))).map fun r => (ans r.1, r.2)
  | .inr (.inl (.inr _)) => .ret (.inr (.inl (.inr c)), t)
  | .inr (.inr x) => ((simRun Γ (pol ok c) (par B c) A C).step t (.inr (.inr x))).map fun r => (ans r.1, r.2)
noncomputable def simA (Γ : Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) (B : BoxPar Pt X O) (A C : Type) :
    Simu (SQ Pt In Sl X O HX A) (SD Pt Pb In Sl X O HY C) (IA Pt In Sl HX A ⊕ Unit) (IC Pt Pb In O HY C ⊕ List Pt) :=
  ⟨ST Pt Pb In Sl X O, (fun _ _ => .idle, {}), fun t q =>
    .ask (.inr ()) fun a => match a with | .inr c => inL (simAt Γ ok B c t q) | _ => Prog.fail⟩

end Frm.Ad.W
