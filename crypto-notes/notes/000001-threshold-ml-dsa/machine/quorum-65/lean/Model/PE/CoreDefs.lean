import Model.PE.Defs
import Model.Engine
namespace E2E.PE
open Lean.Grind MM MM.Pg Fields Classical

section
variable (R : Par) (c0 : List Common)
/-- The places and public values of the check. -/
noncomputable def chkOf : Chk FP EP Val where
  L := R.layout
  nw := R.c1 - 12
  work := .inl
  no := R.nP
  out := .inr
  oblind k := .inr (R.nP + k)
  lg := R.log (c0.take R.k)
  γ := R.coinAt c0 R.k
  γ' := R.coinAt c0 (R.k + 2)
  γ'' := R.coinAt c0 (R.k + 4)
  s2 := R.s2 c0
  s4 := R.s4 c0
def LowP : Val → Prop | .inl n => n < R.nsm | .inr n => n < R.nP
def LowQ : Val → Prop | .inl _ => False | .inr n => n < R.nq
noncomputable def combQ (b : Val → Fq) : EQ := comb XQ (fun k => .inr (R.nq + k)) R.nq .inr (R.coinQ c0) b
structure Target (a : Val → FP) (b : Val → Fq) (a' : Val → FP) (b' : Val → Fq) : Prop where
  rel : TrueOn R c0 a'
  same : (chkOf R c0).Same a a'
  coin : ∀ k, k < 32 → b' (.inl k) = b (.inl k)
  comb : combQ R c0 b' = combQ R c0 b
  zeroP : ∀ v, ¬ InP R v → a' v = 0
  zeroQ : ∀ v, ¬ InQ R v → b' v = 0
def Near (ω ω' : Om) : Prop := ∀ x : Ix, x.2.1 ≠ .round → x.2.1 ≠ .late → ω.1 x = ω'.1 x ∧ ω.2.1 x = ω'.2.1 x
def Far (ω ω' : Om) : Prop := (∀ x : Ix, x.2.1 = .round ∨ x.2.1 = .late → ω.1 x = ω'.1 x ∧ ω.2.1 x = ω'.2.1 x) ∧ ω.2.2 = ω'.2.2
def Used (_ : Par) : Pl → Prop := Avail 18728 0 (cnt3 9186 3143 0)
noncomputable def liftV (s : Pl → FP) (a : Val → FP) (v : Val) : FP :=
  if h : ∃ p, Used R p ∧ R.plc c0 p = v then s (choose h) else a v
end

structure CoreSpec (R : Par) (t : RunSt) (c0 : List Common) where
  fillP : (Val → FP) → (Val → FP) → Val → FP
  fillQ : (Val → Fq) → (Val → Fq) → Val → Fq
  fillP_low : ∀ a a0 v, LowP R v → fillP a a0 v = a0 v
  fillQ_low : ∀ b b0 v, LowQ R v → fillQ b b0 v = b0 v
  fill_target : ∀ a b a0 b0, TrueOn R c0 a → TrueOn R c0 a0 → Target R c0 a b (fillP a a0) (fillQ b b0)
  target_unique : ∀ ω₁ ω₂ a' b', Good R ω₁ t c0 → Good R ω₂ t c0 → Target R c0 (secP R ω₁ t) (secQ R ω₁ t) a' b' →
    Target R c0 (secP R ω₂ t) (secQ R ω₂ t) a' b' → (∀ v, LowP R v → secP R ω₁ t v = secP R ω₂ t v) →
    (∀ v, LowQ R v → secQ R ω₁ t v = secQ R ω₂ t v) → secP R ω₁ t = secP R ω₂ t ∧ secQ R ω₁ t = secQ R ω₂ t
  core : (Val → FP) → (Val → Fq) → Om → Om
  core_far : ∀ a' b' ω, Far (core a' b' ω) ω
  core_inj : ∀ a' b' ω₁ ω₂, secP R ω₁ t = secP R ω₂ t → secQ R ω₁ t = secQ R ω₂ t →
    Near (core a' b' ω₁) (core a' b' ω₂) → Near ω₁ ω₂
  core_sh : ∀ a' b' ω ω', Near ω' (core a' b' ω) →
    (∀ v, InP R v → ∀ j ∈ rcvH R v, shAtP R ω' t j v = shAtP R ω t j v + (a' v - secP R ω t v) * ell ptP R.cOld (ptP j)) ∧
    ∀ v, InQ R v → ∀ j ∈ rcvH R v, shAtQ R ω' t j v = shAtQ R ω t j v + (b' v - secQ R ω t v) * ell ptQ R.cOld (ptQ j)
  core_good : ∀ a' b' ω ω', Good R ω t c0 → Target R c0 (secP R ω t) (secQ R ω t) a' b' → Near ω' (core a' b' ω) →
    Good R ω' t c0 ∧ secP R ω' t = a' ∧ secQ R ω' t = b'
  core_send : ∀ a' b' ω ω', Good R ω t c0 → Target R c0 (secP R ω t) (secQ R ω t) a' b' → Near ω' (core a' b' ω) →
    ∀ j ∈ R.hon R.S, ∀ r, r ≤ R.k + 6 →
      let m := R.sendKB (R.viewAt ω t j) j ((t.tr j).take r); let m' := R.sendKB (R.viewAt ω' t j) j ((t.tr j).take r)
      m'.sum = m.sum ∧ m'.ent = m.ent ∧ m'.plain = m.plain ∧ m'.kept = m.kept
  core_peek : ∀ a' b' ω ω', Near ω' (core a' b' ω) → SamePeek R ω ω'
  out_fit : ∀ ω, Good R ω t c0 → FitS R.f (R.hon R.S) (R.outAt ω t c0) (outOn R c0 (secP R ω t) (secQ R ω t)) ∧
    secOf (R.hon R.S) (R.outAt ω t c0) = outOn R c0 (secP R ω t) (secQ R ω t)
  out_move : ∀ a' b' ω ω', Near ω' (core a' b' ω) → ∀ i ∈ R.hon R.S, R.outAt ω t c0 i =
    (R.outAt ω' t c0 i).add (((outOn R c0 (secP R ω t) (secQ R ω t)).sub (outOn R c0 a' b')).at R.cOld i)
  used_low : ∀ p, Used R p → LowP R (R.plc c0 p)
  liftV_plc : ∀ s a p, Used R p → liftV R c0 s a (R.plc c0 p) = s p
  trueOn_congr : ∀ s a, (∀ p, Used R p → a (R.plc c0 p) = s p) →
    (TrueOn R c0 a ↔ AllTrue s (R.rounds c0).flatten (R.zp c0) 0)
def StCore (R : Par) : Prop := ∀ t c0, Struct R t c0 → Nonempty (CoreSpec R t c0)
def StMoveK : Prop := ∀ R : Par, R.Ok → R.kind = .keygen → StCore R → HasMove R (nwK R)

end E2E.PE
