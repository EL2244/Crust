import Model.AM.EngS
import Model.AM.Now
import Model.AM.Up
set_option synthInstance.maxSize 512
namespace E2E.AD
open Lean.Grind MM Fields Classical Skel E2E.AD.UB
open E2E.PE (PMach)

abbrev RQ := RunIn ⊕ Id
noncomputable def engSAt (X : Explain) (R : Par) : Sys RQ EA where
  σ := SS
  init := (unifT Om).map fun ω => (R, ω, .init, none)
  step s q := match q with
    | .inl x => (drawS s x).bind fun y => match actS s x fun _ c0 a => fixS s.1 c0 a y.1 y.2 with
      | some r => .pure (.out r.1, r.2) | none => .zero
    | .inr i => if Corruptible s.1 i then .pure (.opened (slice s.1.C i (corruptionS X s i).1), (corruptionS X s i).2) else .zero

/-! The two machines on eager coins. -/
noncomputable def realM (R : Par) : PMach Om (Par × RunSt) RQ EA where
  s0 := (R, .init)
  step ω s q := match q with
    | .inl x => if BadNow (s.1, ω, s.2) x then none else some (.out (s.1.step ω s.2 x).1, s.1, (s.1.step ω s.2 x).2)
    | .inr i => if Corruptible s.1 i then some (.opened (slice s.1.C i ω), s.1.addC i, release s.1.C ω s.2 i) else none
/-- nw C is the draw at the set C; the late table is the last part of the coins. -/
abbrev NwS (Φ : Type) := (Id → Bool) → PE.Nw (Φ × (Ix → FP))
noncomputable def idealM (X : Explain) (R : Par) {Φ : Type} (nw : NwS Φ) : PMach ((Om × Φ × (Ix → FP)) × Raw) (Option SS) RQ EA where
  s0 := none
  step w s q := let s := s.getD (R, w.1.1, .init, none); match q with
    | .inl x => (actS s x fun t c0 a => fixS s.1 c0 a (nw s.1.C s.2.1 t c0 a w.1.2) w.2).map fun r => (.out r.1, some r.2)
    | .inr i => if Corruptible s.1 i then some (.opened (slice s.1.C i (corruptionS X s i).1), some (corruptionS X s i).2) else none

/-- The table v of the ideal run gives, with x, what the table ω gives in the real run. -/
structure Link (R : Par) (t : RunSt) (ω v : Om) (x : FixS) (i0 : Id) : Prop where
  send : ∀ j ∈ R.hon R.places, ∀ r, r ≤ R.k + 6 →
    R.send (R.viewAt v t j) .nil j ((t.tr j).take r) = R.send (R.viewAt ω t j) .nil j ((t.tr j).take r)
  peek : ∀ j ∈ R.hon R.places, ∀ J, R.send (view R.C v j J) .nil j [] = R.send (view R.C ω j J) .nil j []
  out : ∀ j ∈ R.hon R.S, (R.outAt v t x.cs j).add (x.D j) = R.outAt ω t x.cs j
  priv : ∀ j ∈ R.hon R.S, R.priv (R.viewAt (x.lt, v.2) t j) j = R.priv (R.viewAt ω t j) j
  first : ∀ j ∈ R.hon R.S, firstOf R v t i0 ⟨x.cs, .zero, x.lead, x.lt⟩ j = R.conv (R.viewAt ω t j) j (R.outAt ω t x.cs j)
def Holds (R : Par) (t : RunSt) (ω : Om) (cs : List Common) (g : Kept) : Prop := ∀ j ∈ R.hon R.S,
  g.O j = R.outAt ω t cs j ∧ g.W j = R.priv (R.viewAt ω t j) j ∧ g.F j = R.conv (R.viewAt ω t j) j (R.outAt ω t cs j)
/-- What the draw reads. -/
structure Data (R : Par) (v : Om) (t : RunSt) (cs : List Common) (a : Sec) (xk : Nat → FP) (yk : Nat → Fq) (w : Nat → Int) : Prop where
  fit : FitS R.f (R.hon R.S) (R.outAt v t cs) a
  xk : xkOf R v t R.H0 cs a = xk
  yk : ykOf R v t R.H0 cs a = yk
  wide : R.kind = .keygen → Par.wide (R.viewAt v t R.i0) = w
/-- D has degree f, the values mv at 0 and 0 on C, and stands at places of outputs. -/
structure Shape (R : Par) (x : FixS) (mv : Sec) : Prop where
  fit : FitS R.f olds x.D mv
  zero : ∀ c ∈ R.cOld, x.D c = .zero
  supp : ∀ j, Supp R x.cs (x.D j)
/-- The explanation leaves all coordinates of the corrupted parties alone. -/
def Quiet (X : Explain) : Prop := ∀ R t x i h v, R.Ok → Corruptible R i → i.val < 128 → R.kind ≠ .reshare → StructKB R t x.cs →
  Agree R.C (X R t (some x) i h v) v

def StShape : Prop := ∀ R x mv, R.Ok → R.kind ≠ .reshare → Shape R x mv →
  (∀ i, Corruptible R i → Shape (R.addC i) (x.corruption R i) mv) ∧ (R.cOld.length = R.f → ∀ j ∈ olds, x.D j = mv.at R.cOld j)
def StFix : Prop := ∀ R c0 a d u, R.Ok → Supp R c0 (d.1.sub a) → Shape R (fixS R c0 a d u) (d.1.sub a)
/-- One corruption, backwards. -/
def StBack : Prop := ∀ X, Spec X → ∀ R i t ω v' x mv a xk yk w, R.Ok → Corruptible R i → R.kind ≠ .reshare → PE.Inv R ω t → StructKB R t x.cs →
  ConsAll R ω t → Shape R x mv → slice R.C i (shown R v' x.lt) = slice R.C i ω →
  Link (R.addC i) (release R.C ω t i) ω v' (x.corruption R i) (R.addC i).i0 → Data (R.addC i) v' (release R.C ω t i) x.cs a xk yk w →
  ∃ v, (if i.val < 128 then X R (blankT t) (some (x.at R i)) i .zero v else v) = v' ∧ Link R t ω v x R.i0 ∧ Data R v t x.cs a xk yk w
/-- The static move, made to keep the coordinates of the set (but the late ones of Z, which go to the late table). -/
def StSpare (R : Par) {Φ : Type} (nw : NwS Φ) : Prop := ∀ D t c0 (C : Id → Bool), Sub C D → (withC R D).Ok → StructKB (withC R D) t c0 →
  ∃ Ψ : (Om × Φ × (Ix → FP)) × Om → (Om × Φ × (Ix → FP)) × Om,
    (∀ y y', GoodKB (withC R D) y.1.1 t c0 → GoodKB (withC R D) y'.1.1 t c0 → Ψ y = Ψ y' → y = y') ∧
    ∀ y, GoodKB (withC R D) y.1.1 t c0 → let z := (Ψ y).1; let a := secOf ((withC R D).hon R.S) ((withC R D).outAt z.1 t c0)
      let d := nw D z.1 t c0 a z.2
      FitS R.f ((withC R D).hon R.S) ((withC R D).outAt z.1 t c0) a ∧ Supp R c0 (d.1.sub a) ∧ Agree C z.1 y.1.1 ∧
      (∀ i, D i = true → C i = false → slice C i (shown R z.1 d.2.2) = slice C i y.1.1) ∧
      Link (withC R D) t y.1.1 z.1 ⟨c0, fun j => (d.1.sub a).at (withC R D).cOld j, d.2.1, d.2.2⟩ (withC R D).i0
/-- The draw reads Data only. -/
def Reads (R : Par) {Φ : Type} (nw : NwS Φ) : Prop := ∀ C D v v' t t' cs a xk yk w φ, Data (withC R C) v t cs a xk yk w →
  Data (withC R D) v' t' cs a xk yk w → nw C v t cs a φ = nw D v' t' cs a φ
/-- A step after the first pass, and one before it. -/
def StAct : Prop := ∀ R t t₁ ω v x y, R.Ok → R.kind ≠ .reshare → PE.Inv R ω t → StructKB R t₁ x.cs → PE.Le t₁ t → Link R t₁ ω v x R.i0 →
  ∀ g new, Holds R t₁ ω x.cs g → actS (R, v, t, some (x, g)) y new = some ((R.step ω t y).1, R, v, (R.step ω t y).2, some (x, g))
def StEarly : Prop := ∀ R C t t₁ ω v x y, (withC R C).Ok → Sub R.C C → R.kind ≠ .reshare → PE.Inv R ω t → StructKB (withC R C) t₁ x.cs →
  PE.Le (pT C R ω (R.step ω t y).2) (pT C (withC R C) ω t₁) → Agree C v ω → Link (withC R C) t₁ ω v x (withC R C).i0 →
  ¬ PE.IsPass (R.step ω t y).1 → R.step v t y = R.step ω t y
def StReplayS : Prop := ∀ X, Spec X → Quiet X → ∀ R : Par, R.Ok → R.kind ≠ .reshare → ∀ (Φ : Type) [FinT Φ] [Nonempty Φ] (nw : NwS Φ),
  StSpare R nw → Reads R nw → SysDom 1 (realM R).sys (idealM X R nw).sys
def StLazyS : Prop := ∀ X (R : Par) (Φ : Type) [FinT Φ] [Nonempty Φ] (nw : NwS Φ),
  (∀ C v t c a, Dist.Eqv ((unifT (Φ × (Ix → FP))).map (nw C v t c a)) ((withC R C).fresh v t c a)) → SysDom 1 (idealM X R nw).sys (engSAt X R)

end E2E.AD
