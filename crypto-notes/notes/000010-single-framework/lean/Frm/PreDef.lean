import Frm.StdDef
namespace Frm.Pre
open Skel Comp Classical Frm.Std
variable {Pt Pb Pp In X O Out Sg HX HY α : Type}

/-- A scheme in two sessions: pre draws a public part and a state from the key, and fin finishes a state on an input. -/
structure Two (X Pb Pp In Out HX HY : Type) where
  gen : Dist X
  pub : X → Pb
  pre : X → Dist (Pp × X)
  fin : X → Pp → X → In → Prog HX HY Out
  /-- what presignature number j reads of the key (numbered leaves) -/
  leaf : Nat → X → X := fun _ k => k

inductive QA (Pt In HX : Type) | hash (x : HX) | appr | pub | give (i : Pt) | pre (j : Nat) | fin (j : Nat) (m : In)
inductive QC (Pt Pb Pp In Out HY : Type)
  | y (y : HY) | appr (l : List (Appr Pt In)) | pub (p : Pb) | unit | part (p : Pp) | out (o : Out)
structure GSt (Pt Pp In X HX HY : Type) where
  k : X
  τ : Table HX HY := []
  appr : List (Appr Pt In) := []
  given : List Pt := []
  slot : Nat → Option (Pp × X) := fun _ => none
  used : List Nat := []
/-- **The single-party scheme with presignatures**: pre j once for each name j, and fin j m once for each presignature, on an
input that all honest parties of an allowed set approved. Other calls stop the system. -/
noncomputable def preRes (F : Two X Pb Pp In Out HX HY) (P : Pol Pt) (uY : List HY) :
    Res (SH Pt In HX) (SB Pb HY) (QA Pt In HX) (QC Pt Pb Pp In Out HY) where
  σ := GSt Pt Pp In X HX HY
  init := F.gen.map fun k => { k := k }
  hon s q := match q with
    | .hash x => (lazy uY s.τ x).map fun r => (.y r.1, { s with τ := r.2 })
    | .approve a => .pure (.unit, { s with appr := a :: s.appr })
    | .key i => .pure (.key (if i ∈ s.given then some (F.pub s.k) else none), s)
  adv s q := match q with
    | .hash x => (lazy uY s.τ x).map fun r => (.y r.1, { s with τ := r.2 })
    | .appr => .pure (.appr s.appr, s)
    | .pub => .pure (.pub (F.pub s.k), s)
    | .give i => .pure (.unit, { s with given := i :: s.given })
    | .pre j => if s.slot j = none then (F.pre (F.leaf j s.k)).map fun z => (.part z.1, { s with slot := put s.slot j (some z) }) else .zero
    | .fin j m => match s.slot j with
      | some z => if j ∉ s.used ∧ P.Signed true s.appr m then
          ((F.fin s.k z.1 z.2 m).run (lazy uY) s.τ).map fun r => (.out r.1, { s with τ := r.2, used := j :: s.used }) else .zero
      | none => .zero

/-- The oracles of the game: H, Pre (by a name j) and Fin. A repeated call gets no answer. -/
abbrev GQ (In HX : Type) := HX ⊕ Nat ⊕ (Nat × In)
abbrev GA (Pp Out HY : Type) := HY ⊕ Option Pp ⊕ Option Out
noncomputable def oracles (F : Two X Pb Pp In Out HX HY) (k : X) (s : (Nat → Option (Pp × X)) × List Nat × List In) :
    GQ In HX → Prog HX HY (GA Pp Out HY × ((Nat → Option (Pp × X)) × List Nat × List In))
  | .inl x => (call x).map fun y => (.inl y, s)
  | .inr (.inl j) => if s.1 j = none then .coin (F.pre (F.leaf j k)) fun z => .ret (.inr (.inl (some z.1)), (put s.1 j (some z), s.2))
      else .ret (.inr (.inl none), s)
  | .inr (.inr (j, m)) => match s.1 j with
    | some z => if j ∉ s.2.1 then (F.fin k z.1 z.2 m).map fun o => (.inr (.inr (some o)), (s.1, j :: s.2.1, m :: s.2.2))
        else .ret (.inr (.inr none), s)
    | none => .ret (.inr (.inr none), s)
/-- **Unforgeability with presignatures**: B wins with a valid signature on a message that it gave to no call of Fin. -/
noncomputable def preEuf (F : Two X Pb Pp In Out HX HY) (vf : Pb → In → Sg → Prog HX HY Bool) (uY : List HY)
    (B : Pb → Prog (GQ In HX) (GA Pp Out HY) (In × Sg)) : Rat :=
  F.gen.E fun k => ((((B (F.pub k)).via (oracles F k) (fun _ => none, [], [])).bind fun r =>
    if r.1.1 ∈ r.2.2.2 then .ret false else vf (F.pub k) r.1.1 r.1.2).out ⟨Table HX HY, .pure [], lazy uY⟩).Pr id

inductive SC (Pb Pp : Type) | pub (p : Pb) | part (o : Option Pp) | bit (b : Bool)
structure PSt (Pt Pp X : Type) where
  k : X
  given : List Pt := []
  slot : Nat → Option (List Pt × Pp × X) := fun _ => none
  handed : List (Nat × Pt) := []
/-- Record 0 is the key. Record g + 1, for g < n, holds the state of a presignature; its public data hold the set W and the
public part, which the adversary sees at once. -/
noncomputable def preSrc (F : Two X Pb Pp In Out HX HY) (mk : List Pt → Pp → Pb) (n : Nat) : Src Pt Pb X (SA Pt) (SC Pb Pp) where
  σ := PSt Pt Pp X
  init := F.gen.map fun k => { k := k }
  hon s q := .pure (match q.2 with
    | 0 => if q.1 ∈ s.given then some (F.pub s.k, s.k) else none
    | g + 1 => if (g, q.1) ∈ s.handed then (s.slot g).map fun z => (mk z.1 z.2.1, z.2.2) else none, s)
  adv s q := match q with
    | .pub => .pure (.pub (F.pub s.k), s)
    | .give i => .pure (.bit true, { s with given := i :: s.given })
    | .new g W => if g < n ∧ s.slot g = none then
        (F.pre (F.leaf g s.k)).map fun z => (.part (some z.1), { s with slot := put s.slot g (some (W, z)) }) else .pure (.part none, s)
    | .hand g i => if ∃ z, s.slot g = some z ∧ i ∈ z.1 then .pure (.bit true, { s with handed := (g, i) :: s.handed })
        else .pure (.bit false, s)

/-- Slot g is one-time and reads the key and record g + 1. The program ends after d steps. -/
structure Shape (Γ : Prg Pt Pb In Nat X O HX HY) (d : Nat) : Prop where
  once : Γ.once = true
  groups : ∀ g, Γ.G g = [0, g + 1]
  depth : ∀ a p m vs, d ≤ vs.length → Γ.next a p m vs = .ret none
  reads : ∀ a p m vs, All (fun o => ∀ φ, o = some φ → ∀ v v', (∀ g ∈ Γ.G a, v g = v' g) → φ v = φ v') (Γ.next a p m vs)
/-- For each presignature, the opened values follow from the public data and the output of fin, up to ε. -/
def FinSim (Γ : Prg Pt Pb In Nat X O HX HY) (F : Two X Pb Pp In Out HX HY) (mk : List Pt → Pp → Pb) (d : Nat) (uY : List HY)
    (sim : Nat → List Pb → In → Out → Prog HX HY (List O)) (ε : Rat) : Prop :=
  ∀ k z g W m τ, F.gen.Supp k → (F.pre (F.leaf g k)).Supp z →
    Close ε ((trace Γ g [F.pub k, mk W z.1] m (two k z.2) d []).prog.run (lazy uY) τ)
      (((F.fin k z.1 z.2 m).bind (sim g [F.pub k, mk W z.1] m)).run (lazy uY) τ)

abbrev FP (Pt Pb Pp In Out HX HY α : Type) := Prog (QA Pt In HX) (QC Pt Pb Pp In Out HY) α
def liftH : Prog HX HY α → FP Pt Pb Pp In Out HX HY α
  | .ret x => .ret x
  | .ask x k => .ask (.hash x) fun a => match a with | .y y => liftH (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => liftH (k b)
def getPub (k : Pb → FP Pt Pb Pp In Out HX HY α) : FP Pt Pb Pp In Out HX HY α :=
  .ask .pub fun a => match a with | .pub p => k p | _ => Prog.fail
def getAppr (k : List (Appr Pt In) → FP Pt Pb Pp In Out HX HY α) : FP Pt Pb Pp In Out HX HY α :=
  .ask .appr fun a => match a with | .appr l => k l | _ => Prog.fail
structure MSt (Pt Pb In O : Type) where
  given : List Pt := []
  /-- the set and the public data of each slot -/
  ws : Nat → Option (List Pt × Pb) := fun _ => none
  handed : List (Nat × Pt) := []
  held : List (Pt × Nat) := []
  ph : Nat → Option (In × List O) := fun _ => none
  tr : Nat → Option (List O) := fun _ => none
noncomputable def replay (s : MSt Pt Pb In O) (g : Nat) (m : In) (vs l : List O) : EC Pt Pb In O × MSt Pt Pb In O :=
  match l[vs.length]? with
  | some v => (.val (some v), { s with ph := put s.ph g (some (m, vs ++ [v])), tr := put s.tr g (some l) })
  | none => (.val none, { s with tr := put s.tr g (some l) })
noncomputable def simE (Γ : Prg Pt Pb In Nat X O HX HY) (P : Pol Pt) (sim : Nat → List Pb → In → Out → Prog HX HY (List O))
    (s : MSt Pt Pb In O) : EA Pt In Nat → FP Pt Pb Pp In Out HX HY (EC Pt Pb In O × MSt Pt Pb In O)
  | .appr => getAppr fun l => .ret (.appr l, s)
  | .hold i 0 => if i ∈ s.given then getPub fun p => .ret (.pub (some p), { s with held := (i, 0) :: s.held }) else .ret (.pub none, s)
  | .hold i (g + 1) => match (if (g, i) ∈ s.handed then s.ws g else none) with
    | some w => .ret (.pub (some w.2), { s with held := (i, g + 1) :: s.held })
    | none => .ret (.pub none, s)
  | .bind g m => getPub fun p => getAppr fun l =>
      if s.ph g = none ∧ (∃ w W, s.ws g = some w ∧ Γ.W g [p, w.2] = some W) ∧ P.Signed true l m ∧
          ∃ i, P.cor i = false ∧ (i, 0) ∈ s.held ∧ (i, g + 1) ∈ s.held then
        .ret (.bit true, { s with ph := put s.ph g (some (m, [])) }) else .ret (.bit false, s)
  | .opn g _ => match s.ph g, s.tr g, s.ws g with
    | some (m, vs), some l, _ => .ret (replay s g m vs l)
    | some (m, vs), none, some w => getPub fun p => .ask (.fin g m) fun x => match x with
      | .out o => (liftH (sim g [p, w.2] m o)).map fun l => replay s g m vs l
      | _ => Prog.fail
    | _, _, _ => .ret (.val none, s)
noncomputable def simS (mk : List Pt → Pp → Pb) (n : Nat) (s : MSt Pt Pb In O) :
    SA Pt → FP Pt Pb Pp In Out HX HY (SC Pb Pp × MSt Pt Pb In O)
  | .pub => getPub fun p => .ret (.pub p, s)
  | .give i => .ask (.give i) fun _ => .ret (.bit true, { s with given := i :: s.given })
  | .new g W => if g < n ∧ s.ws g = none then .ask (.pre g) fun a => match a with
      | .part p => .ret (.part (some p), { s with ws := put s.ws g (some (W, mk W p)) })
      | _ => Prog.fail
    else .ret (.part none, s)
  | .hand g i => if ∃ w, s.ws g = some w ∧ i ∈ w.1 then .ret (.bit true, { s with handed := (g, i) :: s.handed })
      else .ret (.bit false, s)
/-- It calls pre at a new slot and fin at the first opening, and replays the simulated values. -/
noncomputable def simPre (Γ : Prg Pt Pb In Nat X O HX HY) (P : Pol Pt) (mk : List Pt → Pp → Pb) (n : Nat)
    (sim : Nat → List Pb → In → Out → Prog HX HY (List O)) :
    Simu (EA Pt In Nat ⊕ (SA Pt ⊕ HX)) (EC Pt Pb In O ⊕ (SC Pb Pp ⊕ HY)) (QA Pt In HX) (QC Pt Pb Pp In Out HY) where
  τ := MSt Pt Pb In O
  t0 := {}
  step s q := match q with
    | .inl q => (simE Γ P sim s q).map fun r => (.inl r.1, r.2)
    | .inr (.inl q) => (simS mk n s q).map fun r => (.inr (.inl r.1), r.2)
    | .inr (.inr x) => (liftH (call x)).map fun y => (.inr (.inr y), s)

end Frm.Pre

namespace Frm
open Skel Comp
variable {K X Pb Pp In Out HX HY H B A C : Type}

/-- The scheme with the fixed key k. -/
def Alg.at (F : Alg K Pb In Out HX HY) (k : K) : Alg K Pb In Out HX HY := { F with gen := .pure k }
def Pre.Two.at (F : Pre.Two X Pb Pp In Out HX HY) (k : X) : Pre.Two X Pb Pp In Out HX HY := { F with gen := .pure k }

/-- R draws k from d and then behaves as Rk k. -/
def Mix (d : Dist K) (R : Res H B A C) (Rk : K → Res H B A C) : Prop :=
  ∀ (α : Type) (T : Prog (H ⊕ A) (B ⊕ C) α) (g : α → Rat), (T.out R.sys).E g = d.E fun k => (T.out (Rk k).sys).E g

end Frm
