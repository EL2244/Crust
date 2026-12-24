import Model.AM.EngS
import Model.AW.Fun
/-! The ideal engine in two parts: what a simulator holds, and the secrets. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel E2E.AD E2E.AD.UB

/-- t holds no key. cs is set at the first pass, md when a
resharing first reads keys. A: the family that the table v explains. -/
structure LR where
  R : Par
  v : Om
  t : RunSt := .init
  cs : Option (List Common) := none
  md : Option Bool := none
  A : Id → Sec := fun _ => .zero
  lead : Nat → FP := fun _ => 0
  F : Id → Vec := fun _ => .nil
/-- Loaded shares, their family and secret, the outputs, their private values and the late table. -/
structure HR where
  key : Id → Vec := fun _ => .nil
  K : Id → Sec := fun _ => .zero
  κ : Sec := .zero
  O : Id → Sec := fun _ => .zero
  W : Id → Sec := fun _ => .zero
  lt : Ix → FP := fun _ => 0
/-- The least polynomial through 0 and the values of K on C. -/
def least (C : List Id) (K : Id → Sec) (j : Id) : Sec := (extS C K j).sub ((secOf C K).at C j)
namespace LR
variable (b : LR)
/-- A step on the keys z. -/
noncomputable def go (z : Id → Vec) (x : RunIn) : RunOut × LR :=
  let r := b.R.step b.v (Par.rekey b.t z) (blankIn x); (r.1, { b with t := blankT r.2 })
def All : Prop := ∀ j ∈ b.R.hon b.R.places, (b.t.join j).isSome
def Turn (x : RunIn) : Prop := b.R.kind = .reshare ∧ b.md = none ∧ ∃ j, 2 ≤ ((b.go (fun _ => .nil) x).2.t.tr j).length
def arm (K : Id → Sec) : LR := { b with md := some true, A := least b.R.cOld K }
def side : List Id := b.R.hon (if b.R.kind = .reshare then b.R.N else b.R.S)
noncomputable def ext (cs : List Common) : Id → Sec := extS b.side (b.R.outAt b.v b.t cs)
noncomputable def a0 (cs : List Common) : Sec := secOf b.side (b.R.outAt b.v b.t cs)
noncomputable def fixK (cs : List Common) (lead : Nat → FP) : LR :=
  { b with cs := some cs, A := b.ext cs, lead := lead, F := firstOf b.R b.v b.t b.R.i0 ⟨cs, .zero, lead, fun _ => 0⟩ }
noncomputable def fixR : LR := { b with cs := some [], A := fun j => if j.val < 128 then b.A j else b.ext [] j }
/-- The family with the secret y, and the private values that come from corrupt places. -/
noncomputable def vis (cs : List Common) (y : Sec) (j : Id) : Sec := (b.ext cs j).add ((y.sub (b.a0 cs)).at b.R.cOld j)
def own (j : Id) : Sec := b.R.priv (b.R.viewAt (fun _ => 0, b.v.2) b.t j) j
/-- A corruption of place i moves the table. -/
def Moves (i : Id) : Prop := if b.R.kind = .reshare then b.md = some true ∧ (i.val < 128 ∨ b.cs.isSome) else b.cs.isSome
/-- Place i is corrupted; T is its true share and lt its late values. -/
noncomputable def corruption (X : Explain) (i : Id) (T : Sec) (lt : Ix → FP) : Om × LR :=
  if b.R.kind ≠ .reshare ∧ 128 ≤ i.val then (Om.zero, { b with R := b.R.addC i, t := release b.R.C b.v b.t i }) else
  let Δ := overR (T.sub (b.A i)) b.R i
  let v := if ¬ b.Moves i then b.v else if b.R.kind = .reshare then plus (amtF b.R b.t i Δ) b.v
    else X b.R b.t (some ⟨b.cs.getD [], Δ, b.lead, fun _ => 0⟩) i .zero b.v
  let w := if b.Moves i then shown b.R v lt else v
  (slice b.R.C i w, { b with
    R := b.R.addC i, v := v, t := release b.R.C w b.t i
    A := if b.Moves i then fun j => (b.A j).add ((Δ.at (AD.side b.R j) j).sub (Δ.at (AD.side (b.R.addC i) j) j)) else b.A })
end LR
abbrev VS := LR × HR
/-- The loaded share of a place that joins; the mode of a resharing. -/
noncomputable def load (s : VS) : RunIn → VS
  | .join i J => if (s.1.t.join i).isSome then s else (s.1, { s.2 with key := E2E.upd s.2.key i J.key })
  | _ => s
noncomputable def mode (s : VS) (x : RunIn) : VS :=
  let H := s.1.R.hon s.1.R.S; let K := extS H fun j => (s.2.key j).sec; let a := secOf H fun j => (s.2.key j).sec
  if ¬ s.1.Turn x then s else if FitS s.1.R.f olds K a then (s.1.arm K, { s.2 with K := K, κ := a.vec.sec }) else ({ s.1 with md := some false }, s.2)
def keys (s : VS) (j : Id) : Vec := match s.1.md with | none => .nil | some true => (s.1.A j).vec | some false => s.2.key j
/-- What the first pass of a key generation or batch fixes on the draws d and u. -/
noncomputable def fixed (s : VS) (cs : List Common) (d : New) (u : Raw) : VS := (s.1.fixK cs d.2.1, { s.2 with
  O := fun j => (s.1.vis cs d.1 j).add (zeroS s.1.R cs u j), lt := d.2.2
  W := fun j => if s.1.R.kind = .batch then (s.1.own j).add ⟨privAt (rdS d.2.2 (.inl ())) s.1.side j, fun _ => 0⟩ else .zero })
noncomputable def fixedR (s : VS) (u : Raw) : VS :=
  (s.1.fixR, { s.2 with O := fun j => ((s.1.ext [] j).add (s.2.κ.at s.1.R.cNew j)).add (zeroN s.1.R u j) })
/-- The pass of i on cs, with the outputs o and the entry f of the plain step. -/
noncomputable def passV (law : LR → List Common → Dist New) (s : VS) (i : Id) (o : Sec) (cs : List Common) (f : Vec) : Dist (RunOut × VS) :=
  let c0 := cs.take (s.1.R.k + 6)
  if ¬ (s.1.All ∧ i ∈ s.1.side) then .zero
  else if s.1.R.kind = .reshare then
    if s.1.md = some false then .pure (.pass o cs f, s) else if s.1.md = none then .zero else
    (if s.1.cs.isSome then .pure s else (unifT Raw).map (fixedR s)).bind fun s' =>
      if FitS s.1.R.f' news' (fun j => (stored .reshare (s'.2.O j) (cs.getD 2 .nil).sum).sec) s.2.κ then .pure (.pass (s'.2.O i) cs f, s') else .zero
  else Dist.map (fun s' : VS => (.pass ((s'.2.O i).add (s'.2.W i)) cs (s'.1.F i), s')) (match s.1.cs with
    | some c => if c0 = c then .pure s else .zero
    | none => if FitS s.1.R.f olds (s.1.ext c0) (s.1.a0 c0) then (law s.1 c0).bind fun d => (unifT Raw).map (fixed s c0 d) else .zero)
noncomputable def actV (law : LR → List Common → Dist New) (s : VS) (x : RunIn) : Dist (RunOut × VS) :=
  if s.1.Turn x ∧ ¬ s.1.All then .zero else
  let s := mode (load s x) x; let r := s.1.go (keys s) x
  match r.1 with
  | .pass o cs f => passV law (r.2, s.2) (Par.actor x) o cs f
  | o => .pure (o, r.2, s.2)
def tgt (s : VS) (i : Id) : Sec := if s.1.R.kind = .reshare ∧ i.val < 128 then s.2.K i else s.2.O i
def CanV (b : LR) (i : Id) : Prop := b.R.C i = false ∧ (b.R.addC i).Ok
noncomputable def corruptionV (X : Explain) (s : VS) (i : Id) : Om × VS := let r := s.1.corruption X i (tgt s i) (AW.slice i s.2.lt); (r.1, r.2, s.2)
noncomputable def lawV (b : LR) (cs : List Common) : Dist New := b.R.fresh b.v b.t cs (b.a0 cs)
noncomputable def startV (R : Par) : Dist VS := (unifT Om).map fun v => ({ R := R, v := v }, {})
noncomputable def stV (X : Explain) : Step (Option VS) NQ EA := fun s q => match s, q with
  | none, .init R _ => (startV R).map fun s => (.out .quiet, some s)
  | some s, .act x => (actV lawV s x).map fun r => (.out r.1, some r.2)
  | some s, .corruption i => if CanV s.1 i then .pure (.opened (corruptionV X s i).1, some (corruptionV X s i).2) else .zero
  | _, _ => .zero
noncomputable def engV (X : Explain) : Sys NQ EA := ⟨Option VS, .pure none, stV X⟩
noncomputable def theX : Explain := AD.moves

end E2E.AB
