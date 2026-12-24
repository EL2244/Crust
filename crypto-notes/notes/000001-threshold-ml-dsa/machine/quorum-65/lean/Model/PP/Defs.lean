import Model.PP.Phi
namespace E2E.PP
open Lean.Grind MM Fields Classical
open MM.Packed.Lay (nS nW baseW isrc iρb oS oU oX oE)
open E2E.PE (mach Nw ideal NoPass Near Far)
attribute [local instance] Semiring.natCast Ring.intCast

section
variable (R : Par) (ω : Om) (t : RunSt)
def atS (j : Id) : Nat → FP := R.onS (R.viewAt ω t j) j (t.tr j)
def atW (j : Id) : Nat → FP := R.onW (R.viewAt ω t j) j (t.tr j)
def atQ (j : Id) : Nat → Fq := R.onQ (R.viewAt ω t j) j (t.tr j)
noncomputable def secS (n h : Nat) : FP :=
  if n < nS R.task + 12 ∧ h < R.kap then interp ptP (R.hon R.places) (fun j => atS R ω t j n) (slP h) else 0
noncomputable def secW (n : Nat) : FP := if n < nW R.task + 12 then interp ptP (R.hon R.S) (fun j => atW R ω t j n) 0 else 0
noncomputable def secQ (n : Nat) : Fq := if n < R.task.n2 then interp ptQ (R.hon R.S) (fun j => atQ R ω t j n) 0 else 0
noncomputable def thru (a : Nat → Nat → FP) (n : Nat) : EP → EP :=
  interp (fun h => XP.emb (slP h)) (List.range R.kap) fun h => XP.emb (a n h)
def TrueOn (c0 : List Common) (a : Nat → Nat → FP) (b : Nat → FP) : Prop :=
  let lg := (R.lay c0).P.log (thru R a) (Par.upE b)
  (∀ k, k < R.task.nrel → ∀ h, h < R.kap → lg.err k h = 0) ∧ ∀ x, x < 648 * R.task.K → lg.err' x = 0
structure Good (c0 : List Common) : Prop where
  consS : ∀ n, n < nS R.task + 12 → Cons ptP R.task.fb (R.hon R.places) fun j => atS R ω t j n
  consW : ∀ n, n < nW R.task + 12 → Cons ptP R.f (R.hon R.S) fun j => atW R ω t j n
  consQ : ∀ n, n < 2816 * R.task.Kc + 32 → Cons ptQ R.f (R.hon R.S) fun j => atQ R ω t j n
  rel : TrueOn R c0 (secS R ω t) (secW R ω t)
structure Struct (c0 : List Common) : Prop where
  len : c0.length = 16
  joined : ∀ j ∈ R.hon R.places, ∃ J, t.join j = some J
  coms : ∀ j ∈ R.hon R.places, ((t.tr j).map (·.com)).take 16 = c0
  tests : ∀ r, r < 16 → R.testP (c0.take r) (c0.getD r .nil) ∧ R.WordP r (c0.getD r .nil).word ∧
    (c0.getD r .nil).sum.Len (R.sumLen r)
def Owned (c0 : List Common) : Prop := ∀ r L, r < 16 → R.lst r = some L → ∀ j ∈ R.hon L.snd,
  (c0.getD r .nil).ents j = (R.sendP (R.viewAt ω t j) j ((t.tr j).take r)).ent
def bad (x : RunIn) : Prop := ∃ o cs first, (R.step ω t x).1 = .pass o cs first ∧ NoPass R t ∧
  ¬ Good R ω (R.step ω t x).2 (cs.take 16)
def SameSend (ω' : Om) : Prop := ∀ j ∈ R.hon R.places, ∀ r, r ≤ 16 →
  R.sendP (R.viewAt ω' t j) j ((t.tr j).take r) = R.sendP (R.viewAt ω t j) j ((t.tr j).take r)
def SamePeek (ω' : Om) : Prop := ∀ j ∈ R.places, ∀ J, R.pDeal (view R.C ω' j J) j = R.pDeal (view R.C ω j J) j
end

structure MoveAt (R : Par) {Φ : Type} (nw : Nw Φ) (t : RunSt) (c0 : List Common) (Ψ : Om × Φ → Om × Φ) : Prop where
  inj : ∀ x y, Good R x.1 t c0 → Good R y.1 t c0 → Ψ x = Ψ y → x = y
  send : ∀ x, Good R x.1 t c0 → SameSend R x.1 t (Ψ x).1
  fit : ∀ x, Good R x.1 t c0 → FitS R.f (R.hon R.S) (R.outAt (Ψ x).1 t c0) (secOf (R.hon R.S) (R.outAt (Ψ x).1 t c0))
  out : ∀ x, Good R x.1 t c0 → ∀ i ∈ R.hon R.S,
    let a := secOf (R.hon R.S) (R.outAt (Ψ x).1 t c0); let d := nw (Ψ x).1 t c0 a (Ψ x).2
    (R.outAt (Ψ x).1 t c0 i).add ((d.1.sub a).at R.cOld i) = R.outAt x.1 t c0 i ∧ d.2.1 = (fun _ => 0) ∧
      R.priv (R.viewAt (d.2.2, (Ψ x).1.2) t i) i = R.priv (R.viewAt x.1 t i) i
  peek : ∀ x, Good R x.1 t c0 → SamePeek R x.1 (Ψ x).1
def HasMove (R : Par) {Φ : Type} (nw : Nw Φ) : Prop := ∀ t c0, Struct R t c0 → ∃ Ψ, MoveAt R nw t c0 Ψ

section
variable (R : Par)
def RetS (n : Nat) : Prop := Packed.Lay.base R.task ≤ n ∧ n < nS R.task
def RetW (n : Nat) : Prop := baseW R.task ≤ n ∧ n < nW R.task
def LowS (n : Nat) : Prop := n < R.task.n0 - 36 ∨ RetS R n
def LowW (n : Nat) : Prop := n < oE R.task ∨ RetW R n
def LowQ (n : Nat) : Prop := n < 2816 * R.task.Kc
def SameRet (a a' : Nat → Nat → FP) (b b' : Nat → FP) : Prop := (∀ n, RetS R n → a' n = a n) ∧ ∀ n, RetW R n → b' n = b n
noncomputable def ellS (h : Nat) : FP → FP := Packed.pk ptP slP R.cOld R.kap (fun _ => 0) fun g => if g = h then 1 else 0
end

structure CoreSpec (R : Par) (t : RunSt) (c0 : List Common) where
  Tg : (Nat → Nat → FP) → (Nat → FP) → (Nat → Fq) → (Nat → Nat → FP) → (Nat → FP) → (Nat → Fq) → Prop
  fillS : (Nat → Nat → FP) → (Nat → FP) → (Nat → Nat → FP) → (Nat → FP) → Nat → Nat → FP
  fillW : (Nat → Nat → FP) → (Nat → FP) → (Nat → Nat → FP) → (Nat → FP) → Nat → FP
  fillQ : (Nat → Fq) → (Nat → Fq) → Nat → Fq
  fillS_low : ∀ a b a0 b0 n h, LowS R n → h < R.kap → fillS a b a0 b0 n h = a0 n h
  fillW_low : ∀ a b a0 b0 n, LowW R n → fillW a b a0 b0 n = b0 n
  fillQ_low : ∀ c c1 n, LowQ R n → fillQ c c1 n = c1 n
  fill_target : ∀ a b c a0 b0 c1, TrueOn R c0 a b → TrueOn R c0 a0 b0 → SameRet R a a0 b b0 →
    Tg a b c (fillS a b a0 b0) (fillW a b a0 b0) (fillQ c c1)
  target_unique : ∀ ω₁ ω₂ a' b' c', Good R ω₁ t c0 → Good R ω₂ t c0 →
    Tg (secS R ω₁ t) (secW R ω₁ t) (secQ R ω₁ t) a' b' c' → Tg (secS R ω₂ t) (secW R ω₂ t) (secQ R ω₂ t) a' b' c' →
    (∀ n, LowS R n → secS R ω₁ t n = secS R ω₂ t n) → (∀ n, LowW R n → secW R ω₁ t n = secW R ω₂ t n) →
    (∀ n, LowQ R n → secQ R ω₁ t n = secQ R ω₂ t n) →
    secS R ω₁ t = secS R ω₂ t ∧ secW R ω₁ t = secW R ω₂ t ∧ secQ R ω₁ t = secQ R ω₂ t
  ret : ∀ ω₁ ω₂, SameRet R (secS R ω₁ t) (secS R ω₂ t) (secW R ω₁ t) (secW R ω₂ t)
  core : (Nat → Nat → FP) → (Nat → FP) → (Nat → Fq) → Om → Om
  core_far : ∀ a' b' c' ω, Far (core a' b' c' ω) ω
  core_inj : ∀ a' b' c' ω₁ ω₂, Good R ω₁ t c0 → Good R ω₂ t c0 → secS R ω₁ t = secS R ω₂ t → secW R ω₁ t = secW R ω₂ t →
    secQ R ω₁ t = secQ R ω₂ t → Tg (secS R ω₁ t) (secW R ω₁ t) (secQ R ω₁ t) a' b' c' →
    Near (core a' b' c' ω₁) (core a' b' c' ω₂) → Near ω₁ ω₂
  core_sh : ∀ a' b' c' ω ω', Good R ω t c0 → Tg (secS R ω t) (secW R ω t) (secQ R ω t) a' b' c' → Near ω' (core a' b' c' ω) →
    (∀ n, n < nW R.task + 12 → ∀ j ∈ R.hon R.S, atW R ω' t j n = atW R ω t j n + (b' n - secW R ω t n) * ell ptP R.cOld (ptP j)) ∧
    ∀ n, n < R.task.n2 → ∀ j ∈ R.hon R.S, atQ R ω' t j n = atQ R ω t j n + (c' n - secQ R ω t n) * ell ptQ R.cOld (ptQ j)
  core_good : ∀ a' b' c' ω ω', Good R ω t c0 → Tg (secS R ω t) (secW R ω t) (secQ R ω t) a' b' c' → Near ω' (core a' b' c' ω) →
    Good R ω' t c0 ∧ secS R ω' t = a' ∧ secW R ω' t = b' ∧ secQ R ω' t = c'
  core_send : ∀ a' b' c' ω ω', Good R ω t c0 → Tg (secS R ω t) (secW R ω t) (secQ R ω t) a' b' c' → Near ω' (core a' b' c' ω) →
    ∀ j ∈ R.hon R.places, ∀ r, r ≤ 16 →
      let m := R.sendP (R.viewAt ω t j) j ((t.tr j).take r); let m' := R.sendP (R.viewAt ω' t j) j ((t.tr j).take r)
      m'.sum = m.sum ∧ m'.ent = m.ent ∧ m'.give = m.give
  core_peek : ∀ a' b' c' ω ω', Good R ω t c0 → Tg (secS R ω t) (secW R ω t) (secQ R ω t) a' b' c' → Near ω' (core a' b' c' ω) →
    SamePeek R ω ω'
  out_fit : ∀ ω, Good R ω t c0 → FitS R.f (R.hon R.S) (R.outAt ω t c0) (R.outP c0 (secW R ω t) (secQ R ω t)) ∧
    secOf (R.hon R.S) (R.outAt ω t c0) = R.outP c0 (secW R ω t) (secQ R ω t)
  out_move : ∀ a' b' c' ω ω', Good R ω t c0 → Tg (secS R ω t) (secW R ω t) (secQ R ω t) a' b' c' → Near ω' (core a' b' c' ω) →
    ∀ i ∈ R.hon R.S, R.outAt ω t c0 i =
      (R.outAt ω' t c0 i).add (((R.outP c0 (secW R ω t) (secQ R ω t)).sub (R.outP c0 b' c')).at R.cOld i)

section
variable (R : Par) (c0 : List Common)
noncomputable def signOf (a : Nat → Nat → FP) (n h : Nat) : Bool := decide (a (isrc R.task n) h * a (iρb R.task n) h = 1)
def coinOf (σ : Nat → Nat → Bool) (ι h x : Nat) : Bool := σ (4128 * R.task.c + (356 * ι + x)) h
def candR (σ : Nat → Nat → Bool) (x h : Nat) : Nat := Index.wordR (coinOf R σ (x / 2) h) (x % 2)
def BitsOk (σ : Nat → Nat → Bool) : Prop := ∀ x, x < 2 * R.task.G → ∀ h, h < R.kap →
  R.opened c0 x h = Sig.iv (candR R σ x h < 16291530649)
/-- Source and slot of run e of coefficient j of the first part, or of the second. -/
def nplace (two : Bool) (j e : Nat) : Nat × Nat :=
  let T := R.task; let u := j / 256
  (T.src e (T.c * (if two then 11 * (u / 6) + 5 + u % 6 else 11 * (u / 5) + u % 5) + j % 256 % T.c), j % 256 / T.c)
def signsAt (σ : Nat → Nat → Bool) (two : Bool) (j e : Nat) : Bool := σ (nplace R two j e).1 (nplace R two j e).2
def FreeS (n : Nat) : Prop := n < R.task.wd * R.task.nmx ∧ ∀ p, p < R.task.b → R.task.mx p ≠ n
def FreeW (n : Nat) : Prop := (n < oS R.task ∧ ∀ r j h, R.task.IsUnp r j → h < R.kap → R.task.un (R.task.unp (R.live c0) r j) h ≠ n) ∨
  (oX R.task ≤ n ∧ n < oE R.task)
end
structure ValSpec (R : Par) (c0 : List Common) where
  ext : ∀ a b b', TrueOn R c0 a b → (∀ n, ¬ (oX R.task ≤ n ∧ n < oE R.task) → b' n = b n) → TrueOn R c0 a b'
  live : R.task.Live (R.live c0) ∧ R.pDrawOk (R.pDraw c0).1 (R.pDraw c0).2 ∧ ∀ a, a < R.K → R.live c0 a ∉ (R.pDraw c0).1
  bits : ∀ a b, TrueOn R c0 a b → BitsOk R c0 (signOf R a)
  mkS : (Nat → Nat → FP) → (Nat → FP) → (Nat → Nat → Bool) → (Nat → FP) → Nat → Nat → FP
  mkW : (Nat → Nat → FP) → (Nat → FP) → (Nat → Nat → Bool) → (Nat → FP) → Nat → FP
  mk_true : ∀ a b σ sh, TrueOn R c0 a b → BitsOk R c0 σ → TrueOn R c0 (mkS a b σ sh) (mkW a b σ sh) ∧
    SameRet R a (mkS a b σ sh) b (mkW a b σ sh) ∧
    (∀ n h, n < R.task.R → h < R.kap → signOf R (mkS a b σ sh) n h = σ n h) ∧ (∀ g, g < 2816 → mkW a b σ sh (oS R.task + g) = sh g) ∧
    (∀ n h, FreeS R n → h < R.kap → mkS a b σ sh n h = a n h) ∧ ∀ n, FreeW R c0 n → mkW a b σ sh n = b n
  unique : ∀ a b a' b', TrueOn R c0 a b → TrueOn R c0 a' b' → SameRet R a a' b b' →
    (∀ n h, n < R.task.R → h < R.kap → signOf R a' n h = signOf R a n h) → (∀ g, g < 2816 → b' (oS R.task + g) = b (oS R.task + g)) →
    (∀ n h, FreeS R n → h < R.kap → a' n h = a n h) → (∀ n, FreeW R c0 n → b' n = b n) →
    (∀ n h, LowS R n → h < R.kap → a' n h = a n h) ∧ ∀ n, LowW R n → b' n = b n
  outs : ∀ a b u xk yk (d : BatchDraw), TrueOn R c0 a b → (∀ n, n < 2816 → ((d.sh n : Nat) : FP) = b (oS R.task + n)) →
    d.x = (partOf rowL.p1 (signsAt R (signOf R a) false), partOf rowL.p2 (signsAt R (signOf R a) true)) →
    (∀ x, (R.candP c0 x).isSome → d.nonceKit x = kitOf (coinOf R (signOf R a) (x / R.kap) (x % R.kap))
      fun s => candR R (signOf R a) (2 * (x / R.kap) + s) (x % R.kap)) →
    (∀ n, R.inX n → ((d.ex (n - xb) : Nat) : FP) = b (oX R.task + R.xNo n)) →
    ∀ n, (R.outP c0 b u).p n = (newB R.f R.K (fun x => (R.candP c0 x).isSome) R.inX xk yk d).p n

def StSound (R : Par) : Prop := ∀ adv N, PrLe ((mach R).Hits (bad R) adv N) 1 (2 ^ 384)
def StReplay (R : Par) : Prop := ∀ (Φ : Type) [FinT Φ] (nw : Nw Φ), HasMove R nw →
  Skel.SysDom 1 (((mach R).guard (bad R)).ignore Φ).sys (ideal R nw).sys
def StCore (R : Par) : Prop := ∀ t c0, Struct R t c0 → Nonempty (CoreSpec R t c0)
def StVal (R : Par) : Prop := ∀ t c0, Struct R t c0 → Nonempty (ValSpec R c0)
def StMove (R : Par) : Prop := StCore R → StVal R → HasMove R (nwB R)

end E2E.PP
