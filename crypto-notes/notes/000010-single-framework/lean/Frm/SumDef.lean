import Frm.Prog
namespace Frm.Sum
open Skel Comp Classical
variable {Pt Pb L In Sl X O HX HY A C : Type}

abbrev Claim (X O : Type) := ((Nat → X) → O) × O
/-- A request with its claims (a map has a value). A conditional value is revealed only if all claims are true. -/
structure GReq (Pt L X O : Type) where
  r : Req Pt L X O
  chk : List (Claim X O)
  gate : Bool
def Holds (l : List (Claim X O)) (v : Nat → X) : Prop := ∀ c ∈ l, c.1 v = c.2
def GReq.Ok (B : BoxPar Pt X O) (x : GReq Pt L X O) : Prop := B.adm x.r.G x.r.fn ∧ ∀ c ∈ x.chk, B.adm x.r.G c.1
inductive GN (Pt L X O : Type) | log | look (x : GReq Pt L X O)
inductive GD (Pt L X O : Type) | log (l : List (Pt × GReq Pt L X O)) | val (o : Option O)
/-- Some party and all honest parties of the set have asked for x. -/
def AllAsked (cor : Pt → Bool) (l : List (Pt × GReq Pt L X O)) (x : GReq Pt L X O) : Prop :=
  (∃ j, (j, x) ∈ l) ∧ ∀ j ∈ x.r.W, cor j = false → (j, x) ∈ l
abbrev GH (Pt L X O : Type) := BH Pt L X O ⊕ (Pt × GReq Pt L X O)

/-- **F_sum.** Verified openings as in F_open (box); sums among the sets Q', which may read the request. No party gets a sum. -/
noncomputable def gbox (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) :
    Proto (GH Pt L X O) (BB Pb O) (BN Pt L X O ⊕ GN Pt L X O) (BD Pt L X O ⊕ GD Pt L X O) (Pt × Nat) (Option (Pb × X)) where
  τ := BSt Pt Pb L X O × List (Pt × GReq Pt L X O)
  t0 := (⟨fun _ => none, [], []⟩, [])
  hon s q := match q with
    | .inl q => ((box B).hon s.1 q).map fun r => (r.1, (r.2, s.2))
    | .inr (i, x) =>
      if B.cor i = false ∧ i ∈ x.r.W ∧ Q' x ∧ x.Ok B then (readAll i x.r.G s.1.c).map fun y =>
        (.bit y.1, ({ s.1 with c := y.2 }, if y.1 then (i, x) :: s.2 else s.2))
      else .ret (.bit false, s)
  net s q := match q with
    | .inl q => ((box (Pb := Pb) B).net s.1 q).map fun r => (.inl r.1, (r.2, s.2))
    | .inr .log => .ret (.inr (.log s.2), s)
    | .inr (.look x) => .ret (.inr (.val (if AllAsked B.cor s.2 x ∧ (x.gate = true → Holds x.chk (s.1.c.val B.x0)) then
        some (x.r.fn (s.1.c.val B.x0)) else none)), s)

/-- A step opens as a sum, is only claimed, or opens under the claims that all earlier reports are true. -/
inductive Kind | sum | silent | gated
  deriving DecidableEq
abbrev SH' (Pt In Sl X O HX : Type) := GH Pt (Lab Sl In) X O ⊕ HX
abbrev SP' (Pt Pb In Sl X O HX HY α : Type) := Prog (SH' Pt In Sl X O HX) (BB Pb O ⊕ HY) α
inductive Ph (Pt Pb In X O : Type)
  | idle | at (p : List Pb) (W : List Pt) (m : In) (cl : List (Claim X O)) (φ : (Nat → X) → O) | done
structure PS (Pt Pb In Sl X O : Type) where
  appr : List (Appr Pt In) := []
  ph : Sl → Ph Pt Pb In X O := fun _ => .idle
inductive Act (Sl In O : Type) | begin (a : Sl) (m : In) | report (a : Sl) (v : O)
def vals (cl : List (Claim X O)) : List O := cl.map (·.2)
def req (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (a : Sl) (W : List Pt) (m : In) (cl : List (Claim X O))
    (φ : (Nat → X) → O) : GReq Pt (Lab Sl In) X O :=
  ⟨⟨(a, m, cl.length + 1), W, Γ.G a, φ⟩, cl, decide (kind (cl.length + 1) = .gated)⟩
def infos (i : Pt) : List Nat → SP' Pt Pb In Sl X O HX HY (Option (List Pb))
  | [] => .ret (some [])
  | g :: l => .ask (.inl (.inl (.info i g))) fun a => match a with
    | .inl (.pub (some p)) => (infos i l).map fun o => o.map (p :: ·)
    | _ => .ret none
def advance (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (i : Pt) (a : Sl) (p : List Pb) (W : List Pt) (m : In)
    (cl : List (Claim X O)) : SP' Pt Pb In Sl X O HX HY (Ph Pt Pb In X O) :=
  (inR (Γ.next a p m (vals cl)).prog).bind fun o => match o with
    | some φ => if kind (cl.length + 1) = .silent then .ret (.at p W m cl φ)
        else .ask (.inl (.inr (i, req Γ kind a W m cl φ))) fun _ => .ret (.at p W m cl φ)
    | none => .ret .done
/-- One step of the honest party i. It spends a slot on one input, with no echo, and goes on with the reported values. -/
noncomputable def party (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (ok : List Pt → Prop) (i : Pt) (s : PS Pt Pb In Sl X O) :
    Act Sl In O → SP' Pt Pb In Sl X O HX HY (PS Pt Pb In Sl X O)
  | .begin a m => match s.ph a with
    | .idle => (infos i (Γ.G a)).bind fun o => match o.bind fun p => (Γ.W a p).map (p, ·) with
      | some (p, W) =>
        if ok W ∧ i ∈ W ∧ Approved s.appr i W m then (advance Γ kind i a p W m []).map fun x => { s with ph := put s.ph a x }
        else .ret s
      | none => .ret s
    | _ => .ret s
  | .report a v => match s.ph a with
    | .at p W m cl φ => (advance Γ kind i a p W m (cl ++ [(φ, v)])).map fun x => { s with ph := put s.ph a x }
    | _ => .ret s
noncomputable def runS (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (P : Pol Pt) :
    Proto (SH Pt In HX) (SB Pb HY) (Pt × Act Sl In O) Unit (SH' Pt In Sl X O HX) (BB Pb O ⊕ HY) where
  τ := Pt → PS Pt Pb In Sl X O
  t0 := fun _ => {}
  hon s q := match q with
    | .hash x => (inR (call x)).map fun y => (.y y, s)
    | .approve a => .ret (.unit, put s a.1 { s a.1 with appr := a :: (s a.1).appr })
    | .key i => .ask (.inl (.inl (.info i 0))) fun b => .ret (.key (match b with | .inl (.pub o) => o | _ => none), s)
  net s q := if P.cor q.1 then .ret ((), s) else (party Γ kind P.ok q.1 (s q.1) q.2).map fun t => ((), put s q.1 t)
/-- **The scheme with sums** on an MPC layer R. -/
noncomputable def schemeS (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (P : Pol Pt) (uY : List HY)
    (R : Res (GH Pt (Lab Sl In) X O) (BB Pb O) A C) := (runS Γ kind P).on (R.par (oracle uY))

inductive TA (Pt In Sl O : Type) | appr | hold (i : Pt) (g : Nat) | bind (a : Sl) (m : In) | opn (a : Sl) | ext (a : Sl) (v : O)
/-- Input, reports so far, whether all are true, the map of the present step, and the value revealed for it. -/
structure Line (In X O : Type) where
  m : In
  cl : List (Claim X O)
  ok : Bool
  cur : Option ((Nat → X) → O)
  seen : Option O
structure TSt (Pt Pb In Sl X O : Type) where
  e : ESt Pt Pb In Sl X O := {}
  ln : Sl → Option (Line In X O) := fun _ => none
/-- y0 is the value of the present map. fresh = none is the execution with reports. With fresh = some d, a sum after a false report reveals a value drawn from d. -/
noncomputable def shown (kind : Nat → Kind) (fresh : Option (Dist O)) (l : Line In X O) (y0 : O) :
    Dist (Option O) := match kind (l.cl.length + 1) with
  | .silent => .pure none
  | .gated => .pure (if l.ok then some y0 else none)
  | .sum => match l.seen, fresh with
    | some y, _ => .pure (some y)
    | none, some d => if l.ok then .pure (some y0) else d.map some
    | none, none => .pure (some y0)
noncomputable def texec (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (fresh : Option (Dist O)) (P : Pol Pt) (x0 : X) :
    Proto (SH Pt In HX) (SB Pb HY) (TA Pt In Sl O) (EC Pt Pb In O) ((Pt × Nat) ⊕ HX) (Option (Pb × X) ⊕ HY) where
  τ := TSt Pt Pb In Sl X O
  t0 := {}
  hon s q := ((exec Γ P x0).hon s.e q).map fun r => (r.1, { s with e := r.2 })
  net s q := match q with
    | .appr => .ret (.appr s.e.appr, s)
    | .hold i g => ((exec Γ P x0).net s.e (.hold i g)).map fun r => (r.1, { s with e := r.2 })
    | .bind a m => match pubs s.e.c (Γ.G a) with
      | some p => if s.ln a = none ∧ s.e.Ready Γ P a m then (inR (Γ.next a p m []).prog).map fun o =>
          (.bit true, { s with ln := put s.ln a (some ⟨m, [], true, o, none⟩) }) else .ret (.bit false, s)
      | none => .ret (.bit false, s)
    | .opn a => match s.ln a with
      | some l => match l.cur with
        | some φ => .coin (shown kind fresh l (φ (s.e.c.val x0))) fun o =>
            .ret (.val o, { s with ln := put s.ln a (some { l with seen := o }) })
        | none => .ret (.val none, s)
      | none => .ret (.val none, s)
    | .ext a v => match s.ln a, pubs s.e.c (Γ.G a) with
      | some l, some p => match l.cur with
        | some φ => (inR (Γ.next a p l.m (vals l.cl ++ [v])).prog).map fun o => (.bit true,
            { s with ln := put s.ln a (some ⟨l.m, l.cl ++ [(φ, v)], l.ok && decide (φ (s.e.c.val x0) = v), o, none⟩) })
        | none => .ret (.bit false, s)
      | _, _ => .ret (.bit false, s)
/-- **The ideal execution with reports**: the adversary reports the opened values, true or not. -/
noncomputable def steered (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (fresh : Option (Dist O)) (P : Pol Pt) (x0 : X)
    (uY : List HY) (S : Src Pt Pb X A C) := (texec Γ kind fresh P x0).on (S.par (oracle uY))

end Frm.Sum
