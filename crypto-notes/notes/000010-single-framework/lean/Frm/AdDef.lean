import Frm.Late
import Frm.RunSim
namespace Frm.Ad
open Skel Comp Classical
variable {Pt Pb In Sl L X O HX HY Out H B A C α : Type}

/-- Resources on one state, one for each corrupt set. -/
structure Fam (Pt H B A C : Type) : Type 1 where
  σ : Type
  init : Dist σ
  hon : List Pt → Step σ H B
  adv : List Pt → Step σ A C
@[reducible] noncomputable def Fam.dyn (F : Fam Pt H B A C) (fit : List Pt → Prop) :
    Res (H ⊕ Pt) (B ⊕ Unit) (A ⊕ Unit) (C ⊕ List Pt) where
  σ := List Pt × F.σ
  init := F.init.map fun s => ([], s)
  hon s q := match q with
    | .inl h => (F.hon s.1 s.2 h).map fun r => (.inl r.1, (s.1, r.2))
    | .inr i => if fit (i :: s.1) then .pure (.inr (), (i :: s.1, s.2)) else .zero
  adv s q := match q with
    | .inl a => (F.adv s.1 s.2 a).map fun r => (.inl r.1, (s.1, r.2))
    | .inr _ => .pure (.inr s.1, s)
noncomputable def mem (c : List Pt) : Pt → Bool := fun i => decide (i ∈ c)
noncomputable def pol (ok : List Pt → Prop) (c : List Pt) : Pol Pt := ⟨mem c, ok⟩
noncomputable def par (B : BoxPar Pt X O) (c : List Pt) : BoxPar Pt X O := { B with cor := mem c }

/-- **F_open with adaptive corruptions.** An adaptive corruption reveals nothing. The field cor of B is not read. -/
noncomputable def boxA (fit : List Pt → Prop) (B : BoxPar Pt X O) (S : Src Pt Pb X A C) :
    Res (BH Pt L X O ⊕ Pt) (BB Pb O ⊕ Unit) ((BN Pt L X O ⊕ A) ⊕ Unit) ((BD Pt L X O ⊕ C) ⊕ List Pt) :=
  Fam.dyn ⟨BSt Pt Pb L X O × S.σ, ((box (par B [])).on S).init, fun c => ((box (par B c)).on S).hon,
    fun c => ((box (par B c)).on S).adv⟩ fit
/-- **The ideal execution with adaptive corruptions.** bind reads the corrupt set of the moment. -/
noncomputable def idealA (Γ : Prg Pt Pb In Sl X O HX HY) (ok fit : List Pt → Prop) (x0 : X) (uY : List HY) (S : Src Pt Pb X A C) :
    Res (SH Pt In HX ⊕ Pt) (SB Pb HY ⊕ Unit) ((EA Pt In Sl ⊕ (A ⊕ HX)) ⊕ Unit) ((EC Pt Pb In O ⊕ (C ⊕ HY)) ⊕ List Pt) :=
  Fam.dyn ⟨ESt Pt Pb In Sl X O × (S.σ × Table HX HY), (ideal Γ (pol ok []) x0 uY S).init,
    fun c => (ideal Γ (pol ok c) x0 uY S).hon, fun c => (ideal Γ (pol ok c) x0 uY S).adv⟩ fit

/-- A program over (Q ⊕ HX), run over ((Q ⊕ Pt) ⊕ HX). -/
def up {Q D : Type} : Prog (Q ⊕ HX) (D ⊕ HY) α → Prog ((Q ⊕ Pt) ⊕ HX) ((D ⊕ Unit) ⊕ HY) α
  | .ret x => .ret x
  | .ask (.inl q) k => .ask (.inl (.inl q)) fun a => match a with | .inl (.inl b) => up (k (.inl b)) | _ => Prog.fail
  | .ask (.inr x) k => .ask (.inr x) fun a => match a with | .inr y => up (k (.inr y)) | _ => Prog.fail
  | .coin d k => .coin d fun b => up (k b)
abbrev PS (Pt Pb In Sl X O : Type) := (Pt → PSt Pt Pb In Sl X O) × List Pt
/-- The code of Prog.lean. A corrupted party runs no more code, and the adversary reads its sessions (its approvals are inputs of the
distinguisher). -/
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
noncomputable def schemeA (Γ : Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) (uY : List HY)
    (R : Res (BH Pt (Lab Sl In) X O ⊕ Pt) (BB Pb O ⊕ Unit) A C) := (runA Γ ok).on (R.par (oracle uY))

abbrev GP (Pt Pb In HX HY A C α : Type) := Prog ((SH Pt In HX ⊕ Pt) ⊕ A) ((SB Pb HY ⊕ Unit) ⊕ C) α
/-- Approvals, each given before its party was corrupted, and adaptive corruptions. -/
noncomputable def nxt (l : List (Appr Pt In) × List Pt) : (SH Pt In HX ⊕ Pt) ⊕ A → List (Appr Pt In) × List Pt
  | .inl (.inl (.approve x)) => (if x.1 ∈ l.2 then l.1 else x :: l.1, l.2)
  | .inl (.inr i) => (l.1, i :: l.2)
  | _ => l
noncomputable def noteA (l : List (Appr Pt In) × List Pt) (q : (SH Pt In HX ⊕ Pt) ⊕ A) :
    GP Pt Pb In HX HY A C (((SB Pb HY ⊕ Unit) ⊕ C) × (List (Appr Pt In) × List Pt)) := .ask q fun a => .ret (a, nxt l q)
def hashA : Prog HX HY α → GP Pt Pb In HX HY A C α
  | .ret x => .ret x
  | .ask x k => .ask (.inl (.inl (.hash x))) fun a => match a with | .inl (.inl (.y y)) => hashA (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => hashA (k b)
/-- The message is counted as signed if it was signed at some time: for one-time slots all parties of an allowed set that are not corrupted by
the end approved it, for reusable ones some party of an allowed set did before it was corrupted. -/
def Excused (ok : List Pt → Prop) (once : Bool) (l : List (Appr Pt In) × List Pt) (m : In) : Prop :=
  (pol ok (if once then l.2 else [])).Signed once l.1 m
/-- **The probability of a forgery under adaptive corruptions.** -/
noncomputable def forgeA (ok : List Pt → Prop) (once : Bool) (vf : Pb → In → Out → Prog HX HY Bool)
    (R : Res (SH Pt In HX ⊕ Pt) (SB Pb HY ⊕ Unit) A C) (T : GP Pt Pb In HX HY A C (Pt × In × Out)) : Rat :=
  (((T.via noteA ([], [])).bind fun r => .ask (.inl (.inl (.key r.1.1))) fun a => match a with
    | .inl (.inl (.key (some k))) => if Excused ok once r.2 r.1.2.1 then .ret false else hashA (vf k r.1.2.1 r.1.2.2)
    | _ => .ret false).out R.sys).Pr id

abbrev SQ (Pt In Sl X O HX A : Type) := ((Pt × Act Sl In) ⊕ Pt) ⊕ (((BN Pt (Lab Sl In) X O ⊕ A) ⊕ Unit) ⊕ HX)
abbrev SD (Pt Pb In Sl X O HY C : Type) :=
  (Unit ⊕ Option (Late.Phs Pt Pb In Sl X O)) ⊕ (((BD Pt (Lab Sl In) X O ⊕ C) ⊕ List Pt) ⊕ HY)
def ans : Unit ⊕ ((BD Pt (Lab Sl In) X O ⊕ C) ⊕ HY) → SD Pt Pb In Sl X O HY C
  | .inl u => .inl (.inl u)
  | .inr (.inl c) => .inr (.inl (.inl c))
  | .inr (.inr y) => .inr (.inr y)
abbrev ST (Pt Pb In Sl X O : Type) := Phases Pt Pb In Sl X O × SBox Pt In Sl X O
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

/-- The values of all records are fixed at the start: no call changes val, and a read returns it. -/
structure Fixed (S : Src Pt Pb X A C) (val : S.σ → Nat → X) : Prop where
  hon : ∀ s q r, (S.hon s q).Supp r → val r.2 = val s ∧ ∀ z, r.1 = some z → z.2 = val s q.2
  adv : ∀ s a r, (S.adv s a).Supp r → val r.2 = val s

end Frm.Ad
