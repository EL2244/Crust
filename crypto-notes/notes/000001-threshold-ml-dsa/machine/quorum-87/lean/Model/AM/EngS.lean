import Model.AM.Step
import Model.AM.UCount
import Model.AM.Moves
/-! The ideal engine with adaptive corruption. -/
namespace E2E.AD
open Lean.Grind MM Fields Classical Skel E2E.AD.UB E2E.AD.MR

abbrev Raw := Fin 63 → (Fin 673664 → FP) × (Fin 122880 → Fq)
def rawOf (u : Raw) (r : Nat) : Sec := if h : r < 63 then ⟨ofFin (u ⟨r, h⟩).1 0, ofFin (u ⟨r, h⟩).2 0⟩ else .zero
/-- Degree f, 0 at 0 and on C. -/
def zero1 {F : Type} [Field F] (pt : Id → F) (f : Nat) (C : List Id) (c : Nat → F) (x : F) : F :=
  x * ell pt C x * MM.lsum (List.range (f - C.length)) fun r => c r * x ^ r
def offP (R : Par) (cs : List Common) (n : Nat) : Prop :=
  if R.kind = .keygen then (3968 ≤ n ∧ n < 5504) ∨ 5604 ≤ n else 3840 ≤ n ∧ (if xb ≤ n then ¬ R.inX n
    else if (n - 3840) % 4734 < 4488 then ¬ (n - 3840) / 4734 < R.K else R.cand cs ((n - 3840) / 4734) = none)
def offQ (R : Par) (n : Nat) : Prop := if R.kind = .keygen then 3926 ≤ n else ¬ n / 3840 < R.K
/-- A sharing of 0 at the places of outputs. -/
noncomputable def zeroS (R : Par) (cs : List Common) (u : Raw) (j : Id) : Sec :=
  ⟨fun n => if offP R cs n then 0 else zero1 ptP R.f R.cOld (fun r => (rawOf u r).p n) (ptP j),
   fun n => if offQ R n then 0 else zero1 ptQ R.f R.cOld (fun r => (rawOf u r).q n) (ptQ j)⟩
/-- D is the output less outAt. -/
structure FixS where
  cs : List Common
  D : Id → Sec
  lead : Nat → FP
  lt : Ix → FP
noncomputable def fixS (R : Par) (c0 : List Common) (a : Sec) (d : New) (u : Raw) : FixS :=
  ⟨c0, fun j => ((d.1.sub a).at R.cOld j).add (zeroS R c0 u j), d.2.1, d.2.2⟩
def over (a : Sec) (R : Par) (i : Id) : Sec := ⟨fun n => a.p n / ell ptP R.cOld (ptP i), fun n => a.q n / ell ptQ R.cOld (ptQ i)⟩
def FixS.at (x : FixS) (R : Par) (i : Id) : Fix := ⟨x.cs, over (x.D i) R i, x.lead, fun _ => 0⟩
def FixS.corruption (x : FixS) (R : Par) (i : Id) : FixS := { x with D := fun j => (x.D j).sub (mAt (over (x.D i) R i) R i j) }
/-- The table that a corruption reveals: in a batch the late values among places below 128 are those of lt. -/
def shown (R : Par) (v : Om) (lt : Ix → FP) : Om :=
  if R.kind = .batch then PE.setL v fun x => if x.2.2.1.val < 128 ∧ x.2.2.2.1.val < 128 then lt x else v.1 x else v
/-- The values at j of the polynomials through the shares of H. -/
def extS (H : List Id) (o : Id → Sec) (j : Id) : Sec :=
  ⟨fun n => interp ptP H (fun k => (o k).p n) (ptP j), fun n => interp ptQ H (fun k => (o k).q n) (ptQ j)⟩
/-- Shares, private values and entries of round 24, fixed at the first pass for ever. -/
structure Kept where
  O : Id → Sec
  W : Id → Sec
  F : Id → Vec
noncomputable def kept (R : Par) (v : Om) (t : RunSt) (x : FixS) : Kept :=
  ⟨fun j => (extS (R.hon R.S) (R.outAt v t x.cs) j).add (x.D j), fun j => if R.kind = .batch then
      (R.priv (R.viewAt (fun _ => 0, v.2) t j) j).add ⟨privAt (rdS x.lt (.inl ())) (R.hon R.S) j, fun _ => 0⟩ else .zero,
   firstOf R v t R.i0 ⟨x.cs, .zero, x.lead, x.lt⟩⟩
def Kept.pass (g : Kept) (i : Id) (cs : List Common) : RunOut := .pass ((g.O i).add (g.W i)) cs (g.F i)
def Joined (R : Par) (t : RunSt) : Prop := ∀ j ∈ R.hon R.places, (t.join j).isSome
abbrev SS := Par × Om × RunSt × Option (FixS × Kept)
/-- A step; new gives what is fixed at the first pass. -/
noncomputable def actS (s : SS) (x : RunIn) (new : RunSt → List Common → Sec → FixS) : Option (RunOut × SS) :=
  let R := s.1; let v := s.2.1; let r := R.step v s.2.2.1 x
  match r.1, s.2.2.2 with
  | .pass _ cs _, none =>
    let c0 := cs.take (R.k + 6); let a := secOf (R.hon R.S) (R.outAt v r.2 c0); let g := kept R v r.2 (new r.2 c0 a)
    if (Joined R r.2 ∧ Par.actor x ∈ R.hon R.S) ∧ FitS R.f (R.hon R.S) (R.outAt v r.2 c0) a then
      some (g.pass (Par.actor x) cs, R, v, r.2, some (new r.2 c0 a, g)) else none
  | .pass _ cs _, some y => if (Joined R r.2 ∧ Par.actor x ∈ R.hon R.S) ∧ cs.take (R.k + 6) = y.1.cs then
      some (y.2.pass (Par.actor x) cs, R, v, r.2, some y) else none
  | o, fx => some (o, R, v, r.2, fx)
/-- The table to reveal, and the state after the corruption of i. -/
noncomputable def corruptionS (X : Explain) (s : SS) (i : Id) : Om × SS :=
  match s with
  | (R, v, t, none) => (v, R.addC i, v, release R.C v t i, none)
  | (R, v, t, some (x, g)) => let v' := if i.val < 128 then X R (blankT t) (some (x.at R i)) i .zero v else v; let w := shown R v' x.lt
    (w, R.addC i, v', release R.C w t i, some (x.corruption R i, g))
/-- What the first pass would fix on the draw d and the raw values u. -/
noncomputable def drawS (s : SS) (x : RunIn) : Dist (New × Raw) :=
  match (s.1.step s.2.1 s.2.2.1 x), s.2.2.2 with
  | (.pass _ cs _, t), none => let c0 := cs.take (s.1.k + 6)
    (s.1.fresh s.2.1 t c0 (secOf (s.1.hon s.1.S) (s.1.outAt s.2.1 t c0))).bind fun d => (unifT Raw).map fun u => (d, u)
  | _, _ => .pure ((.zero, fun _ => 0, fun _ => 0), fun _ => (fun _ => 0, fun _ => 0))

/-! Resharings. -/
/-- The translation under which old shares move by κ o and masks by κ n. -/
noncomputable def amtR (R : Par) (T : RunSt) (κ : Sec) (oP nP : FP → FP) (oQ nQ : Fq → Fq) : (Ix → FP) × (Ix → Fq) :=
  (amtZ R ptP XP' 3968 16 κ.p (R.coinP' (coinC T)) oP nP, amtZ R ptQ XQ' 1792 32 κ.q (R.coinQ' (coinC T)) oQ nQ)
def plus (a : (Ix → FP) × (Ix → Fq)) (ω : Om) : Om := PR.tr a.1 a.2 ω
def side (R : Par) (i : Id) : List Id := if i.val < 128 then R.cOld else R.cNew
def overR (a : Sec) (R : Par) (i : Id) : Sec := ⟨fun n => a.p n / ell ptP (side R i) (ptP i), fun n => a.q n / ell ptQ (side R i) (ptQ i)⟩
noncomputable def amtF (R : Par) (T : RunSt) (i : Id) (Δ : Sec) := amtR R T Δ (mOld ptP R i) (mNew ptP R i) (mOld ptQ R i) (mNew ptQ R i)
/-- H j is what the run hides at j: of the old share if j < 128, of the mask else. -/
def corruptionH (H : Id → Sec) (R : Par) (i j : Id) : Sec :=
  (H j).sub (((overR (H i) R i).at (side R j) j).sub ((overR (H i) R i).at (side (R.addC i) j) j))
/-- The old sharing less the least polynomial through 0 and its values on cOld. -/
def hidK (R : Par) (t : RunSt) (j : Id) : Sec :=
  let K := extS (R.hon R.S) (Par.keyAt t)
  if j.val < 128 then (K j).sub ((extS R.cOld K j).sub ((secOf R.cOld K).at R.cOld j)) else .zero
noncomputable def zeroN (R : Par) (u : Raw) (j : Id) : Sec :=
  ⟨fun n => if n < 3968 then zero1 ptP R.f' R.cNew (fun r => (rawOf u r).p n) (ptP j) else 0,
   fun n => if n < 1792 then zero1 ptQ R.f' R.cNew (fun r => (rawOf u r).q n) (ptQ j) else 0⟩
noncomputable def hidN (R : Par) (t : RunSt) (u : Raw) (H : Id → Sec) (j : Id) : Sec :=
  if j.val < 128 then H j else ((R.kappa t).at R.cNew j).add (zeroN R u j)
/-- md: not yet set, real for good, or the hidden parts; O: the outputs, from the first pass on. -/
structure ZS where
  R : Par
  v : Om
  t : RunSt
  md : Option (Option (Id → Sec))
  O : Option (Id → Sec)
noncomputable def ZS.mode (s : ZS) (y : RunIn) : Option (Option (Id → Sec)) :=
  s.md.orElse fun _ => if ∃ j, 2 ≤ ((s.R.step s.v (blankT s.t) y).2.tr j).length then
    some (if KeysCons s.R s.t then some (hidK s.R s.t) else none) else none
/-- The answer of the step on the old shares less H. -/
noncomputable def ZS.ans (s : ZS) (H : Id → Sec) (y : RunIn) : RunOut :=
  (s.R.step s.v (Par.rekey s.t fun j => ((Par.keyAt s.t j).sub (H j)).vec) y).1
noncomputable def actZ (s : ZS) (y : RunIn) (u : Raw) : Option (RunOut × ZS) :=
  if s.md = none ∧ (s.mode y).isSome ∧ ¬ Joined s.R s.t then none else
  match s.mode y with
  | some (some H) =>
    let o := s.ans H y; let t := adv s.R s.t y o
    (match o with
    | .pass _ cs f =>
      let H' := if s.O.isSome then H else hidN s.R s.t u H
      let O := s.O.getD fun j => (extS (s.R.hon s.R.N) (s.R.outAt s.v t cs) j).add (H' j)
      if (Joined s.R t ∧ Par.actor y ∈ s.R.hon s.R.N) ∧
          FitS s.R.f' (s.R.hon s.R.N) (fun j => (stored .reshare (O j) (cs.getD 2 .nil).sum).sec) (s.R.kappa s.t) then
        some (.pass (O (Par.actor y)) cs f, ⟨s.R, s.v, t, some (some H'), some O⟩) else none
    | o => some (o, { s with t := t, md := some (some H) }))
  | some none => let r := s.R.step s.v s.t y
    if PE.IsPass r.1 ∧ ¬ (Joined s.R r.2 ∧ Par.actor y ∈ s.R.hon s.R.N) then none else some (r.1, { s with t := r.2, md := some none })
  | none => let o := (s.R.step s.v (blankT s.t) y).1
    if PE.IsPass o then none else some (o, { s with t := adv s.R s.t y o })
noncomputable def corruptionZ (s : ZS) (i : Id) : Om × ZS :=
  match s.md with
  | some (some H) =>
    if i.val < 128 ∨ s.O.isSome then let v := plus (amtF s.R (blankT s.t) i (overR (H i) s.R i)) s.v
      (v, ⟨s.R.addC i, v, release s.R.C v s.t i, some (some (corruptionH H s.R i)), s.O⟩)
    else (s.v, ⟨s.R.addC i, s.v, release s.R.C s.v s.t i, some (some H), s.O⟩)
  | md => (s.v, ⟨s.R.addC i, s.v, release s.R.C s.v s.t i, md, s.O⟩)
/-- The step is the first pass with hidden parts. -/
def ZS.First (s : ZS) (y : RunIn) : Prop := s.O = none ∧ ∃ H, s.mode y = some (some H) ∧ PE.IsPass (s.ans H y)
noncomputable def drawZ (s : ZS) (y : RunIn) : Dist Raw := if s.First y then unifT Raw else .pure fun _ => (fun _ => 0, fun _ => 0)

abbrev TS := Option (SS ⊕ ZS)
noncomputable def stT (X : Explain) : Step TS NQ EA := fun s q => match s, q with
  | none, .init R _ => if R.Ok then (unifT Om).map fun ω => (.out .quiet,
      some (if R.kind = .reshare then .inr ⟨R, ω, .init, none, none⟩ else .inl (R, ω, .init, none))) else .zero
  | some (.inl s), .act x => (drawS s x).bind fun y => match actS s x fun _ c0 a => fixS s.1 c0 a y.1 y.2 with
      | some r => .pure (.out r.1, some (.inl r.2)) | none => .zero
  | some (.inr s), .act x => (drawZ s x).bind fun u => match actZ s x u with
      | some r => .pure (.out r.1, some (.inr r.2)) | none => .zero
  | some (.inl s), .corruption i => if Corruptible s.1 i then .pure (.opened (shows s.1 i (corruptionS X s i).1), some (.inl (corruptionS X s i).2)) else .zero
  | some (.inr s), .corruption i => if Corruptible s.R i then .pure (.opened (shows s.R i (corruptionZ s i).1), some (.inr (corruptionZ s i).2)) else .zero
  | _, _ => .zero
/-- **The ideal engine.** -/
noncomputable def engS : Sys NQ EA := ⟨TS, .pure none, stT moves⟩

end E2E.AD
