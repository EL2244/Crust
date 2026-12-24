import Frm.Prog
namespace Frm.Late
open Skel Comp Classical
variable {Pt Pb L In Sl X O HX HY A C : Type}

/-- use H W: a session on a slot with holders H may name W. quo W V: V is a quorum of W. res: the resettable parties.
named: approvals that name W count. -/
structure Par (Pt : Type) where
  use : List Pt → List Pt → Prop
  quo : List Pt → List Pt → Prop
  res : Pt → Bool
  named : Bool

inductive QN (Pt L X O : Type) | log | allow (i : Pt) (r : Req Pt L X O) (V : List Pt)
def Arrives (cor : Pt → Bool) (quo : List Pt → List Pt → Prop) (b : BSt Pt Pb L X O) (i : Pt) (r : Req Pt L X O) (V : List Pt) : Prop :=
  b.Asked i r ∧ i ∈ V ∧ V ⊆ r.W ∧ quo r.W V ∧ ∀ j ∈ V, cor j = false → b.Asked j r
noncomputable def qbox (B : BoxPar Pt X O) (quo : List Pt → List Pt → Prop) :
    Proto (BH Pt L X O) (BB Pb O) (QN Pt L X O) (BD Pt L X O) (Pt × Nat) (Option (Pb × X)) where
  τ := BSt Pt Pb L X O
  t0 := ⟨fun _ => none, [], []⟩
  hon := (box B).hon
  net s q := match q with
    | .log => .ret (.log s.log, s)
    | .allow i r V => if Arrives B.cor quo s i r V then .ret (.bit true, { s with allowed := (i, r) :: s.allowed })
        else .ret (.bit false, s)

inductive PH (Pt L X O : Type) | info (i : Pt) (g : Nat) | opn (i : Pt) (r : Req Pt L X O) | get (i : Pt) (p : Nat) (r : Req Pt L X O)
abbrev Dl (Pt L X O : Type) := List (Pt × Nat × Req Pt L X O)
/-- On any MPC layer. A request of a process counts for its party. The adversary says which processes hold which values. -/
noncomputable def proc : Proto (PH Pt L X O) (BB Pb O) (Dl Pt L X O) Unit (BH Pt L X O) (BB Pb O) where
  τ := Dl Pt L X O
  t0 := []
  hon s q := match q with
    | .info i g => (call (.info i g)).map fun a => (a, s)
    | .opn i r => (call (.opn i r)).map fun a => (a, s)
    | .get i p r => if (i, p, r) ∈ s then (call (.get i r)).map fun a => (a, s) else .ret (.val none, s)
  net _ l := .ret ((), l)

abbrev LH (Pt In Sl X O HX : Type) := PH Pt (Lab Sl In) X O ⊕ HX
abbrev LP (Pt Pb In Sl X O HX HY α : Type) := Prog (LH Pt In Sl X O HX) (BB Pb O ⊕ HY) α
abbrev Phs (Pt Pb In Sl X O : Type) := Sl × Option In → Phase Pt Pb In Sl X O
inductive Act (Pt Sl In : Type) | begin (a : Sl) (W : List Pt) (m : In) | next (a : Sl) (m : In)
def Par.Approved (Z : Par Pt) (l : List (Appr Pt In)) (i : Pt) (W : List Pt) (m : In) : Prop :=
  (i, m, none) ∈ l ∨ (Z.named = true ∧ (i, m, some W) ∈ l)

def infos (i : Pt) : List Nat → LP Pt Pb In Sl X O HX HY (Option (List Pb))
  | [] => .ret (some [])
  | g :: l => .ask (.inl (.info i g)) fun a => match a with
    | .inl (.pub (some p)) => (infos i l).map fun o => o.map (p :: ·)
    | _ => .ret none
def echo (Γ : Prg Pt Pb In Sl X O HX HY) (a : Sl) (W : List Pt) (m : In) : Req Pt (Lab Sl In) X O := ⟨(a, m, 0), W, [], fun _ => Γ.o0⟩
/-- Make the request r and wait for its value. -/
def request (i : Pt) (p : List Pb) (m : In) (vs : List O) (r : Req Pt (Lab Sl In) X O) :
    LP Pt Pb In Sl X O HX HY (Phase Pt Pb In Sl X O) := .ask (.inl (.opn i r)) fun _ => .ret (.wait p m vs r)
def advance (Γ : Prg Pt Pb In Sl X O HX HY) (i : Pt) (a : Sl) (p : List Pb) (W : List Pt) (m : In) (vs : List O) :
    LP Pt Pb In Sl X O HX HY (Phase Pt Pb In Sl X O) :=
  (inR (Γ.next a p m vs).prog).bind fun o => match o with
    | some φ => request i p m vs ⟨(a, m, vs.length + 1), W, Γ.G a, φ⟩
    | none => .ret .done
/-- One step of process n of the honest party i, with the approvals l of its party. -/
noncomputable def party (Γ : Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) (Z : Par Pt) (i : Pt) (n : Nat)
    (l : List (Appr Pt In)) (s : Phs Pt Pb In Sl X O) : Act Pt Sl In → LP Pt Pb In Sl X O HX HY (Phs Pt Pb In Sl X O)
  | .begin a W m => match s (Γ.name a m) with
    | .idle => (infos i (Γ.G a)).bind fun o => match o with
      | some p =>
        if (∃ H, Γ.W a p = some H ∧ Z.use H W) ∧ ok W ∧ i ∈ W ∧ Z.Approved l i W m then
          (if Γ.once then request i p m [] (echo Γ a W m) else advance Γ i a p W m []).map (put s (Γ.name a m))
        else .ret s
      | none => .ret s
    | _ => .ret s
  | .next a m => match s (Γ.name a m) with
    | .wait p m' vs r => .ask (.inl (.get i n r)) fun b => match b with
      | .inl (.val (some v)) => (advance Γ i a p r.W m' (if r.lab.2.2 = 0 then [] else vs ++ [v])).map (put s (Γ.name a m))
      | _ => .ret s
    | _ => .ret s

/-- A step of process n of party i, or a copy of its state to the process n'. -/
inductive Ev (Pt Sl In : Type) | act (i : Pt) (n : Nat) (x : Act Pt Sl In) | copy (i : Pt) (n n' : Nat)
abbrev Procs (Pt Pb In Sl X O : Type) := Pt × Nat → Phs Pt Pb In Sl X O
/-- A party that cannot be reset has the one process 0. -/
def Runs (cor res : Pt → Bool) (i : Pt) (n : Nat) : Prop := cor i = false ∧ (res i = true ∨ n = 0)
noncomputable def copied (res : Pt → Bool) (ps : Procs Pt Pb In Sl X O) (i : Pt) (n n' : Nat) : Procs Pt Pb In Sl X O :=
  if res i = true then put ps (i, n') (ps (i, n)) else ps

noncomputable def run (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) :
    Proto (SH Pt In HX) (SB Pb HY) (Ev Pt Sl In) Unit (LH Pt In Sl X O HX) (BB Pb O ⊕ HY) where
  τ := (Pt → List (Appr Pt In)) × Procs Pt Pb In Sl X O
  t0 := (fun _ => [], fun _ _ => .idle)
  hon s q := match q with
    | .hash x => (inR (call x)).map fun y => (.y y, s)
    | .approve a => .ret (.unit, (put s.1 a.1 (a :: s.1 a.1), s.2))
    | .key i => .ask (.inl (.info i 0)) fun b => .ret (.key (match b with | .inl (.pub o) => o | _ => none), s)
  net s q := match q with
    | .act i n x => if Runs P.cor Z.res i n then (party Γ P.ok Z i n (s.1 i) (s.2 (i, n)) x).map fun t =>
        ((), (s.1, put s.2 (i, n) t)) else .ret ((), s)
    | .copy i n n' => .ret ((), (s.1, copied Z.res s.2 i n n'))

/-- **The scheme on an MPC layer R**, with late signer sets, copies of processes and values that arrive process by process. -/
noncomputable def scheme (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (uY : List HY)
    (R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C) := (run Γ P Z).on ((proc.on R).par (oracle uY))

/-- V is a quorum, with an honest member, of an allowed set that a session may name on a slot with the holders H. -/
def Usable (P : Pol Pt) (Z : Par Pt) (H V : List Pt) : Prop :=
  ∃ W, P.ok W ∧ Z.use H W ∧ Z.quo W V ∧ V ⊆ W ∧ ∃ i ∈ V, P.cor i = false
/-- **The premise for one-time slots.** Two such quorums share an honest party that cannot be reset. -/
def Meets (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) : Prop :=
  Γ.once = true → ∀ a p H V V', Γ.W a p = some H → Usable P Z H V → Usable P Z H V' →
    ∃ j ∈ V, j ∈ V' ∧ P.cor j = false ∧ Z.res j = false
/-- The policy P' of the ideal execution counts an input as accepted once a quorum with an honest member (once) or one honest member approved it. -/
def Counts (once : Bool) (In : Type) (P P' : Pol Pt) (Z : Par Pt) : Prop :=
  P'.cor = P.cor ∧ ∀ (l : List (Appr Pt In)) W m, P.ok W →
    (once = true → ∀ V, Z.quo W V → V ⊆ W → (∃ i ∈ V, P.cor i = false) → (∀ i ∈ V, P.cor i = false → Z.Approved l i W m) → P'.Signed true l m) ∧
    (once = false → ∀ i ∈ W, P.cor i = false → Z.Approved l i W m → P'.Signed false l m)

abbrev IP (Pt Pb In Sl O HX HY A C α : Type) := Prog (EA Pt In Sl ⊕ (A ⊕ HX)) (EC Pt Pb In O ⊕ (C ⊕ HY)) α
/-- Deliveries to processes, log and allowed values of F_open, and the values opened so far in each session. -/
structure SB' (Pt In Sl X O : Type) where
  dl : Dl Pt (Lab Sl In) X O := []
  log : List (Pt × Req Pt (Lab Sl In) X O × O) := []
  allowed : List (Pt × Req Pt (Lab Sl In) X O) := []
  vs : Sl × Option In → List O := fun _ => []
def hold (i : Pt) (g : Nat) : IP Pt Pb In Sl O HX HY A C (Option Pb) :=
  .ask (.inl (.hold i g)) fun a => .ret (match a with | .inl (.pub o) => o | _ => none)
def holdAll (i : Pt) : List Nat → IP Pt Pb In Sl O HX HY A C Bool
  | [] => .ret true
  | g :: l => (hold i g).bind fun o => if o.isSome then holdAll i l else .ret false
/-- The value of a request: that of an echo, one that has opened, or the next one of the ideal execution. -/
noncomputable def value (Γ : Prg Pt Pb In Sl X O HX HY) (vs : Sl × Option In → List O) : Lab Sl In →
    IP Pt Pb In Sl O HX HY A C (O × (Sl × Option In → List O))
  | (_, _, 0) => .ret (Γ.o0, vs)
  | (a, m, k + 1) => match (vs (Γ.name a m))[k]? with
    | some v => .ret (v, vs)
    | none => .ask (.inl (.bind a m)) fun _ => .ask (.inl (.opn a m)) fun c => match c with
      | .inl (.val (some v)) => .ret (v, put vs (Γ.name a m) (vs (Γ.name a m) ++ [v]))
      | _ => Prog.fail
noncomputable def impl (Γ : Prg Pt Pb In Sl X O HX HY) (B : BoxPar Pt X O) (t : SB' Pt In Sl X O) :
    LH Pt In Sl X O HX → IP Pt Pb In Sl O HX HY A C ((BB Pb O ⊕ HY) × SB' Pt In Sl X O)
  | .inr x => .ask (.inr (.inr x)) fun a => match a with | .inr (.inr y) => .ret (.inr y, t) | _ => Prog.fail
  | .inl (.info i g) => (hold i g).map fun o => (.inl (.pub o), t)
  | .inl (.opn i r) =>
    if B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn then (holdAll i r.G).bind fun b =>
      if b then (value Γ t.vs r.lab).map fun x => (.inl (.bit true), { t with log := (i, r, x.1) :: t.log, vs := x.2 })
      else .ret (.inl (.bit false), t)
    else .ret (.inl (.bit false), t)
  | .inl (.get i n r) => .ret (.inl (.val (if (i, n, r) ∈ t.dl ∧ (i, r) ∈ t.allowed then
      (t.log.find? fun e => e.1 = i ∧ e.2.1 = r).map (·.2.2) else none)), t)
def SB'.box (t : SB' Pt In Sl X O) (c : Cache Pb X) : BSt Pt Pb (Lab Sl In) X O := ⟨c, t.log, t.allowed⟩

abbrev OutA (Pt In Sl X O HX A : Type) := Ev Pt Sl In ⊕ ((Dl Pt (Lab Sl In) X O ⊕ (QN Pt (Lab Sl In) X O ⊕ A)) ⊕ HX)
abbrev OutC (Pt In Sl X O HY C : Type) := Unit ⊕ ((Unit ⊕ (BD Pt (Lab Sl In) X O ⊕ C)) ⊕ HY)
/-- It runs the code of the processes on public values and plays F_open. -/
noncomputable def sim (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) (A C : Type) :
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
    | .inr (.inl (.inr (.inl .log))) => .ret (.inr (.inl (.inr (.inl (.log s.2.log)))), s)
    | .inr (.inl (.inr (.inl (.allow i r V)))) =>
      if Arrives (Pb := Pb) B.cor Z.quo (s.2.box fun _ => none) i r V then
        .ret (.inr (.inl (.inr (.inl (.bit true)))), (s.1, { s.2 with allowed := (i, r) :: s.2.allowed }))
      else .ret (.inr (.inl (.inr (.inl (.bit false)))), s)
    | .inr (.inl (.inr (.inr a))) => .ask (.inr (.inl a)) fun c => match c with
        | .inr (.inl c) => .ret (.inr (.inl (.inr (.inr c))), s) | _ => Prog.fail
    | .inr (.inr x) => .ask (.inr (.inr x)) fun c => match c with | .inr (.inr y) => .ret (.inr (.inr y), s) | _ => Prog.fail

end Frm.Late
