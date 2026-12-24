import Frm.RunMain
namespace Frm.Mut
open Comp Classical Unif Arith
variable {Pt Pb In Sl X O HX HY A C K : Type}

/-- The echo on one-time slots, the part of the input that its label names, the test of the approval, and the test that the
session is new. -/
structure Switch (In : Type) where
  echo : Bool := true
  tag : In → In := id
  approved : Bool := true
  fresh : Bool := true
/-- The party of π_Γ, with these switches. -/
noncomputable def party' (z : Switch In) (Γ : Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) (i : Pt) (s : PSt Pt Pb In Sl X O) :
    Act Sl In → RP Pt Pb In Sl X O HX HY (PSt Pt Pb In Sl X O)
  | .begin a m => match (if z.fresh then s.ph (Γ.name a m) else .idle) with
    | .idle => (infos i (Γ.G a)).bind fun o => match o.bind fun p => (Γ.W a p).map (p, ·) with
      | some (p, W) =>
        if ok W ∧ i ∈ W ∧ (z.approved = true → Approved s.appr i W m) then
          (if Γ.once && z.echo then
            (opn i ⟨(a, z.tag m, 0), W, [], fun _ => Γ.o0⟩).map fun _ => .wait p m [] ⟨(a, z.tag m, 0), W, [], fun _ => Γ.o0⟩
           else advance Γ i a p W m []).map fun x => { s with ph := put s.ph (Γ.name a m) x }
        else .ret s
      | none => .ret s
    | _ => .ret s
  | .next a m => party Γ ok i s (.next a m)
noncomputable def run' (z : Switch In) (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) :
    Proto (SH Pt In HX) (SB Pb HY) (Pt × Act Sl In) Unit (RH Pt In Sl X O HX) (BB Pb O ⊕ HY) :=
  { run Γ P with
    net := fun s q => if P.cor q.1 then .ret ((), s) else (party' z Γ P.ok q.1 (s q.1) q.2).map fun t => ((), put s q.1 t) }
noncomputable def scheme' (z : Switch In) (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (uY : List HY)
    (R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C) := (run' z Γ P).on (R.par (oracle uY))
/-- With all switches on, this is the protocol itself. -/
theorem scheme'_on (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (uY : List HY) (R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C) :
    scheme' {} Γ P uY R = scheme Γ P uY R := by
  have : ∀ ok i s x, party' {} Γ ok i s x = party Γ ok i s x := fun ok i s x => by
    cases x with
    | begin a m => simp only [party', party, Bool.and_true, forall_const, if_true, id]; rfl
    | next a m => rfl
  simp only [scheme', run', this]; rfl

/-- F_open without agreement: a member may receive the value of its request although others have not made it. -/
noncomputable def hasty {L : Type} (B : BoxPar Pt X O) :
    Proto (BH Pt L X O) (BB Pb O) (BN Pt L X O) (BD Pt L X O) (Pt × Nat) (Option (Pb × X)) :=
  { box B with
    net := fun s q => match q with
      | .log => .ret (.log s.log, s)
      | .allow i r => if s.Asked i r then .ret (.bit true, { s with allowed := (i, r) :: s.allowed }) else .ret (.bit false, s) }
/-- F_open without the check of values: the adversary may add an error e of its choice to the values that are delivered. -/
noncomputable def unchecked {L : Type} [Add O] [Zero O] (B : BoxPar Pt X O) :
    Proto (BH Pt L X O) (BB Pb O) (BN Pt L X O ⊕ O) (BD Pt L X O) (Pt × Nat) (Option (Pb × X)) where
  τ := BSt Pt Pb L X O × O
  t0 := ((box B).t0, 0)
  hon s q := ((box B).hon s.1 q).map fun r => (match r.1 with | .val o => .val (o.map (· + s.2)) | b => b, (r.2, s.2))
  net s q := match q with
    | .inl q => ((box B).net s.1 q).map fun r => (r.1, (r.2, s.2))
    | .inr e => .ret (.bit true, (s.1, e))

variable [Lean.Grind.CommRing K]
def peek (s : K × K × Bool) : Nat → Option (K × K) × (K × K × Bool)
  | 0 => (if s.2.2 then none else some (s.1, 0), (s.1, s.2.1, true))
  | 1 => (some (0, s.1), s)
  | _ => (some (0, s.2.1), s)
/-- Record 1 holds a uniform x and record 2 a uniform k. Record 0 shows x as its public data, at its first read only, so a
distinguisher can test a guess of x and sees whether a simulator has looked. -/
noncomputable def probe (Pt K : Type) [Lean.Grind.CommRing K] [FinT K] : Src Pt K K Empty Empty where
  σ := K × K × Bool
  init := (unifT K).bind fun x => (unifT K).map fun k => (x, k, false)
  hon s q := .pure (peek s q.2)
  adv _ q := q.elim
/-- One slot on the records x and k, for the set W. The next map is nx m vs. -/
def prog (once : Bool) (W : List Pt) (nx : K → List K → Option (K → K → K)) : Prg Pt K K Unit K K Empty Empty where
  once := once
  G _ := [1, 2]
  W _ _ := some W
  next _ _ m vs := .ret ((nx m vs).map fun φ v => φ (v 1) (v 2))
  o0 := 0
/-- The response k + m·x of a Schnorr signature, with the input as the challenge. -/
def response (m : K) : List K → Option (K → K → K) | [] => some fun x k => k + m * x | _ => none
/-- Open x. -/
def plain (_ : K) : List K → Option (K → K → K) | [] => some fun x _ => x | _ => none
/-- Open 0, and then v·x for the value v received. -/
def scaled (_ : K) : List K → Option (K → K → K) | [] => some fun _ _ => 0 | [v] => some fun x _ => v * x | _ => none

end Frm.Mut
