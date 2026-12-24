import Model.PE.Shift
namespace E2E.PE
open Lean.Grind MM MM.Pg Fields Classical
attribute [local instance] Semiring.natCast Ring.intCast

noncomputable def mach (R : Par) : Mach Om RunSt RunIn RunOut := ⟨.init, R.step⟩

section
variable (R : Par) (ω : Om) (t : RunSt)
/-- The honest receivers of a value, the shares that j holds in the state t, and the values that are dealt. -/
def rcvH : Val → List Id | .inl _ => R.hon R.D | .inr _ => R.hon R.S
def shAtP (j : Id) : Val → FP := R.shP (R.viewAt ω t j) j (t.tr j)
def shAtQ (j : Id) : Val → Fq := R.shQ (R.viewAt ω t j) j (t.tr j)
def InP : Val → Prop | .inl n => n < R.c1 | .inr n => n < R.nP + 12
def InQ : Val → Prop | .inl n => n < 32 | .inr n => n < R.nq + 32
noncomputable def secP (v : Val) : FP := if InP R v then interp ptP (rcvH R v) (fun j => shAtP R ω t j v) 0 else 0
noncomputable def secQ (v : Val) : Fq := if InQ R v then interp ptQ (rcvH R v) (fun j => shAtQ R ω t j v) 0 else 0
def TrueOn (c0 : List Common) (a : Val → FP) : Prop := AllTrue (fun p => a (R.plc c0 p)) (R.rounds c0).flatten (R.zp c0) 0
structure Good (c0 : List Common) : Prop where
  consP : ∀ v, InP R v → Cons ptP R.f (rcvH R v) fun j => shAtP R ω t j v
  consQ : ∀ v, InQ R v → Cons ptQ R.f (rcvH R v) fun j => shAtQ R ω t j v
  rel : TrueOn R c0 (secP R ω t)
structure Struct (c0 : List Common) : Prop where
  len : c0.length = R.k + 6
  joined : ∀ j ∈ R.hon R.S, ∃ J, t.join j = some J
  coms : ∀ j ∈ R.hon R.S, ((t.tr j).map (·.com)).take (R.k + 6) = c0
  tests : ∀ r, r < R.k + 6 → R.testKB (c0.take r) (c0.getD r .nil) ∧ R.WordOk r (c0.getD r .nil).word ∧
    (c0.getD r .nil).sum.Len (R.sumLen r)
def Owned (c0 : List Common) : Prop := ∀ r L, r < R.k + 6 → R.lst r = some L → ∀ j ∈ R.hon L.snd,
  (c0.getD r .nil).ents j = (R.sendKB (R.viewAt ω t j) j ((t.tr j).take r)).ent
def NoPass : Prop := ∀ j, (t.tr j).length < R.k + 7
def bad (x : RunIn) : Prop := ∃ o cs first, (R.step ω t x).1 = .pass o cs first ∧ NoPass R t ∧
  ¬ Good R ω (R.step ω t x).2 (cs.take (R.k + 6))
def SameSend (ω' : Om) : Prop := ∀ j ∈ R.hon R.S, ∀ r, r ≤ R.k + 6 →
  R.sendKB (R.viewAt ω' t j) j ((t.tr j).take r) = R.sendKB (R.viewAt ω t j) j ((t.tr j).take r)
def SamePeek (ω' : Om) : Prop := ∀ j J, R.dealMsg (view R.C ω' j J) j = R.dealMsg (view R.C ω j J) j
noncomputable def outOn (c0 : List Common) (s : Val → FP) (u : Val → Fq) : Sec :=
  match R.kind with | .reshare => Par.outR s u | _ => R.outK c0 s u
end

abbrev Nw (Φ : Type) := Om → RunSt → List Common → Sec → Φ → New
noncomputable def ideal (R : Par) {Φ : Type} (nw : Nw Φ) : PMach (Om × Φ) (RunSt × Option Fix) RunIn RunOut where
  s0 := (.init, none)
  step w s x :=
    let r := R.step w.1 s.1 x
    match r.1, s.2 with
    | .pass _ cs first, none =>
      let c0 := cs.take (R.k + 6); let a := secOf (R.hon R.S) (R.outAt w.1 r.2 c0)
      if FitS R.f (R.hon R.S) (R.outAt w.1 r.2 c0) a then
        let d := nw w.1 r.2 c0 a w.2; let y : Fix := ⟨c0, d.1.sub a, d.2.1, d.2.2⟩
        some (R.moved w.1 r.2 y (Par.actor x) cs first, r.2, some y)
      else none
    | .pass _ cs first, some y =>
      if cs.take (R.k + 6) = y.cs then some (R.moved w.1 r.2 y (Par.actor x) cs first, r.2, s.2) else none
    | o, _ => some (o, r.2, s.2)

structure MoveAt (R : Par) {Φ : Type} (nw : Nw Φ) (t : RunSt) (c0 : List Common) (Ψ : Om × Φ → Om × Φ) : Prop where
  inj : ∀ x y, Good R x.1 t c0 → Good R y.1 t c0 → Ψ x = Ψ y → x = y
  send : ∀ x, Good R x.1 t c0 → SameSend R x.1 t (Ψ x).1
  fit : ∀ x, Good R x.1 t c0 → FitS R.f (R.hon R.S) (R.outAt (Ψ x).1 t c0) (secOf (R.hon R.S) (R.outAt (Ψ x).1 t c0))
  out : ∀ x, Good R x.1 t c0 → ∀ i ∈ R.hon R.S, ∀ cs,
    let a := secOf (R.hon R.S) (R.outAt (Ψ x).1 t c0); let d := nw (Ψ x).1 t c0 a (Ψ x).2
    R.moved (Ψ x).1 t ⟨c0, d.1.sub a, d.2.1, d.2.2⟩ i cs (R.conv (R.viewAt (Ψ x).1 t i) i (R.outAt (Ψ x).1 t c0 i))
      = .pass ((R.outAt x.1 t c0 i).add (R.priv (R.viewAt x.1 t i) i)) cs (R.conv (R.viewAt x.1 t i) i (R.outAt x.1 t c0 i))
  peek : ∀ x, Good R x.1 t c0 → SamePeek R x.1 (Ψ x).1
def HasMove (R : Par) {Φ : Type} (nw : Nw Φ) : Prop := ∀ t c0, Struct R t c0 → ∃ Ψ, MoveAt R nw t c0 Ψ

abbrev ΦK := (Fin 5632 → Fin 3) × (Fin 12 → Fin 16291530649) × (Fin 2902 → Fin 10 → Fin (2 ^ 128))
def drawK (φ : ΦK) : KeyDraw where
  s n := if n < 2816 then 3 * ((ofFin φ.1 0 (2 * n)).val : Int) + (ofFin φ.1 0 (2 * n + 1)).val - 4 else 0
  sd n := (ofFin φ.2.1 0 n).val
  w n := if h : n < 2902 then wideOf fun k => Sig.gauss gaussM (ofFin (φ.2.2 ⟨n, h⟩) 0 k).val else 0
noncomputable def nwK (R : Par) : Nw ΦK := fun ω t _ a φ =>
  (newK a (Par.wide (R.viewAt ω t R.i0)) (drawK φ), leadK a (Par.wide (R.viewAt ω t R.i0)) (drawK φ), fun _ => 0)

def StSound (R : Par) : Prop := ∀ adv N, PrLe ((mach R).Hits (bad R) adv N) 1 (2 ^ 384)
def StReplay (R : Par) : Prop := ∀ (Φ : Type) [FinT Φ] (nw : Nw Φ), HasMove R nw →
  Skel.SysDom 1 (((mach R).guard (bad R)).ignore Φ).sys (ideal R nw).sys
def StLazy (R : Par) : Prop := ∀ (Φ : Type) [FinT Φ] [Nonempty Φ] (nw : Nw Φ),
  (∀ ω t c a, Skel.Dist.Eqv ((unifT Φ).map (nw ω t c a)) (R.fresh ω t c a)) → Skel.SysDom 1 (ideal R nw).sys (engKB R)
def StLawK : Prop := Skel.Dist.Eqv ((unifT ΦK).map drawK) keyDraw

end E2E.PE
