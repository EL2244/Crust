import Model.Vault
namespace E2E
open Lean.Grind MM Fields Classical Skel
attribute [local instance] Semiring.natCast Ring.intCast

def Sec.zero : Sec := ⟨fun _ => 0, fun _ => 0⟩
def Sec.sub (a b : Sec) : Sec := ⟨fun n => a.p n - b.p n, fun n => a.q n - b.q n⟩
/-- a times the value at place i of the polynomial that is 1 at 0 and 0 on the list C. -/
def Sec.at (a : Sec) (C : List Id) (i : Id) : Sec := ⟨fun n => a.p n * ell ptP C (ptP i), fun n => a.q n * ell ptQ C (ptQ i)⟩
def Sec.vec (a : Sec) : Vec := ⟨tab 2944 a.p, tab 1280 a.q⟩
/-- The values at 0 through the shares of H. -/
def secOf (H : List Id) (o : Id → Sec) : Sec :=
  ⟨fun n => interp ptP H (fun j => (o j).p n) 0, fun n => interp ptQ H (fun j => (o j).q n) 0⟩
/-- The shares of H lie on polynomials of degree f with the values a at 0. -/
def FitS (f : Nat) (H : List Id) (o : Id → Sec) (a : Sec) : Prop :=
  (∀ n, Fit ptP f H (fun j => (o j).p n) (a.p n)) ∧ ∀ n, Fit ptQ f H (fun j => (o j).q n) (a.q n)

structure KeyDraw where
  s : Nat → Int
  sd : Nat → Nat
  w : Nat → Int
def keyDraw : Dist KeyDraw :=
  keyLaw.bind fun s => (draws (unifNat 16291530649) 0 12).bind fun sd => (draws wideL 0 2902).map fun w => ⟨s, sd, w⟩
/-- The 73 values of the key test with their caps, and the two sums of its bits. -/
def pairSq (s : Nat → Int) (m : Nat) : Int := (rowL.Gam s).coeff m ^ 2 + if m < 64 then (rowL.Gam s).coeff (128 - m) ^ 2 else 0
def testVal (s : Nat → Int) (n : Nat) : Int :=
  if n = 0 then (rowL.Gam s).coeff 0 else if n ≤ 64 then pairSq s n
  else if n < 70 then Sig.sumTo (if n = 69 then 4 else 15) fun j => pairSq s (15 * (n - 65) + 1 + j)
  else if n = 70 then Sig.sumTo 64 fun j => pairSq s (j + 1)
  else if n = 71 then (rowL.Gam1 s).coeff 0 else Sig.sum127 (rowL.Gam1 s) (rowL.Gam1 s)
def testCap (n : Nat) : Int := if n = 0 then 114679 else if n ≤ 70 then 1045557020 else if n = 71 then 9204 else 11500000
def testSum (s : Nat → Int) (h : Nat) : FP :=
  if h = 0 then Sig.sumTo 37 (fun n => (Sig.iv (testVal s n % 16291530649 ≤ testCap n) : FP)) - 36
  else Sig.sumTo 36 (fun n => (Sig.iv (testVal s (37 + n) % 16291530649 ≤ testCap (37 + n)) : FP)) - 35
/-- The outputs on the draw d. The blinds move with the wide integers of one honest party, from w to d.w. -/
def newK (a : Sec) (w : Nat → Int) (d : KeyDraw) : Sec where
  p n := if n < 2816 then (d.s n : FP) else if n < 2944 then (((rowL.Gam d.s).coeff (n - 2816) : Int) : FP)
    else if n < 4480 then 0 else if n < 4482 then testSum d.s (n - 4480)
    else if n < 4494 then (d.sd (n - 4482) : FP)
    else if n < 4580 then a.p n + ((d.w (2816 + (n - 4494)) - w (2816 + (n - 4494)) : Int) : FP) else 0
  q n := if n < 2902 then a.q n + ((d.w n - w n : Int) : Fq) else 0
/-- What that party adds to its entry of round 24, modulo P. -/
def leadK (a : Sec) (w : Nat → Int) (d : KeyDraw) (n : Nat) : FP :=
  if n < 2816 then ((d.s n - d.w n : Int) : FP) - (a.p n - (w n : FP)) else 0

/-- For each coefficient the dithers of f + 1 honest rounders and the additive shares of f of them. -/
abbrev Dt := Nat → (Nat → Int) × (Nat → Nat)
def dtLaw (f : Nat) : Dist Dt :=
  prodF (fun n => (draws (rowL.dither f n) 0 (f + 1)).bind fun e => (draws (unifNat 16291530649) 0 f).map fun u => (e, u))
    (fun _ => (fun _ => 0, fun _ => 0)) (List.range 2816)
/-- The sum of the rounded shares of these rounders, when their additive shares sum to X. -/
def lifted (f : Nat) (X : Nat → Int) (d : Dt) (n : Nat) : Int :=
  (roundL n ((X n - Sig.sumTo f fun h => ((d n).2 h : Int)) % 16291530649) ((d n).1 f) +
    Sig.sumTo f fun h => roundL n ((d n).2 h) ((d n).1 h)) % 8380417
/-- A kit: the word u, and for each side the fine part of the noise and the mask. -/
structure KitDraw where
  u : Nat
  e : Nat → Nat
  r : Nat → Nat
def kitDraw : Dist KitDraw :=
  (unifNat (2 ^ 50)).bind fun u => (draws rowL.fine 0 2).bind fun e => (draws (unifNat 16291530649) 0 2).map fun r => ⟨u, e, r⟩
/-- E + r, and cell j, of side s. -/
def KitDraw.kept (t : KitDraw) (s : Nat) : Int := rawE (sideU t.u s) (t.e s) + t.r s
def KitDraw.cell (t : KitDraw) (s j : Nat) : Prop := liveU (sideU t.u s) ∧ t.r s / 2 ^ 27 = j
instance (t : KitDraw) (s j : Nat) : Decidable (t.cell s j) := by unfold KitDraw.cell; infer_instance
structure BatchDraw where
  sh : Nat → Nat
  x : (Nat → Int) × (Nat → Int)
  dt : Nat → Dt
  nonceKit : Nat → KitDraw
  ex : Nat → Nat
def batchDraw (f K : Nat) : Dist BatchDraw :=
  (draws (unifNat 16291530649) 0 2816).bind fun sh => rowL.blockLaw.bind fun x =>
    (draws (dtLaw f) (fun _ => (fun _ => 0, fun _ => 0)) K).bind fun dt => (draws kitDraw ⟨0, fun _ => 0, fun _ => 0⟩ (nKit K)).bind fun nonceKit =>
    (draws (unifNat 16291530649) 0 262144).map fun ex => ⟨sh, x, dt, nonceKit, ex⟩
def BatchDraw.nonce (d : BatchDraw) (a m : Nat) : Int := rowL.nonce d.x a m
/-- The outputs on the draw d. live marks the kits that are not empty and ins the places of uniform values; xk and yk are the parts
of x and ŷ that do not come from the f + 1 rounders. -/
def newB (f K : Nat) (live ins : Nat → Bool) (xk : Nat → FP) (yk : Nat → Fq) (d : BatchDraw) : Sec where
  p n :=
    let a := (n - 2816) / 3710; let m := (n - 2816) % 3710
    if n < 2816 then (d.sh n : FP)
    else if xb ≤ n then (if ins n then (d.ex (n - xb) : FP) else 0)
    else if m < 3464 then (if ¬ a < K then 0 else if m < 2816 then (d.nonce a m : FP)
      else Sig.sumTo 11 fun i => slotL (m - 2816) (fun j => (d.nonce a (256 * i + j) : FP)) *
        slotL ((648 - (m - 2816)) % 648) fun j => (d.sh (256 * i + j) : FP))
    else if ¬ live a then 0
    else if (m - 3464) % 123 = 0 then (((d.nonceKit a).kept ((m - 3464) / 123) : Int) : FP)
    else Sig.iv ((d.nonceKit a).cell ((m - 3464) / 123) ((m - 3464) % 123 - 1))
  q n := if n / 2816 < K then yk n +
      ((lifted f (fun m => d.nonce (n / 2816) m - (xk (2816 * (n / 2816) + m)).val) (d.dt (n / 2816)) (n % 2816) : Int) : Fq)
    else 0

namespace Par
variable (R : Par) (ω : Om) (t : RunSt)
def viewAt (j : Id) : View := view R.C ω j ((t.join j).getD ⟨fun _ => false, ⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0⟩, .nil⟩)
/-- The outputs of j on the common parts cs. -/
noncomputable def outAt (cs : List Common) (j : Id) : Sec :=
  let s := R.shP (R.viewAt ω t j) j (t.tr j); let u := R.shQ (R.viewAt ω t j) j (t.tr j)
  match R.kind with
  | .batch => R.outP cs (R.onW (R.viewAt ω t j) j (t.tr j)) (R.onQ (R.viewAt ω t j) j (t.tr j))
  | .keygen => R.outK cs s u
  | .reshare => outR s u
/-- The first f + 1 honest rounders, and the first honest party. -/
def H0 : List Id := (R.hon R.D).take (R.f + 1)
def i0 : Id := (R.hon R.S).headD 0
/-- The shares of x̂ at j, and the pair of attempt a, in either kind of batch. -/
def xsh (j : Id) : Val → FP := if R.pk then R.xsP (R.viewAt ω t j) j (t.tr j) else R.shP (R.viewAt ω t j) j (t.tr j)
noncomputable def prs (cs : List Common) (a : Nat) : Nat := if R.pk then R.live cs a else R.pair cs a
/-- x^kn and the known part of ŷ at place 2816 a + m, for the secrets a. -/
noncomputable def xkn (cs : List Common) (a : Sec) (n : Nat) : FP :=
  a.p (base (n / 2816) + n % 2816) - MM.lsum R.H0 fun j =>
    R.addShare (R.viewAt ω t j) j (R.xsh ω t j) (2816 * R.prs cs (n / 2816) + n % 2816)
noncomputable def ykn (cs : List Common) (a : Sec) (n : Nat) : Fq :=
  a.q n - MM.lsum R.H0 fun j =>
    R.rounded (R.viewAt ω t j) j (R.xsh ω t j) (2816 * R.prs cs (n / 2816) + n % 2816)
end Par

/-- What is fixed at the first pass: the common parts up to the echo committed, the move of the secrets, the term of round 24, and
the table from which the late streams of a batch are read. -/
structure Fix where
  cs : List Common
  mv : Sec
  lead : Nat → FP
  lt : Ix → FP
abbrev New := Sec × (Nat → FP) × (Ix → FP)
namespace Par
variable (R : Par) (ω : Om) (t : RunSt)
/-- The law of the new secrets and of the term of round 24, given the old secrets a. -/
noncomputable def fresh (cs : List Common) (a : Sec) : Dist New :=
  if R.kind = .keygen then keyDraw.map fun d => (newK a (wide (R.viewAt ω t R.i0)) d, leadK a (wide (R.viewAt ω t R.i0)) d, fun _ => 0)
  else (batchDraw R.f R.K).bind fun d => (unifT (Ix → FP)).map fun lt =>
    (newB R.f R.K (fun x => (R.cand cs x).isSome) R.inX (R.xkn ω t cs a) (R.ykn ω t cs a) d, fun _ => 0, lt)
/-- The answer at a pass of i. -/
noncomputable def moved (x : Fix) (i : Id) (cs : List Common) (first : Vec) : RunOut :=
  .pass (((R.outAt ω t x.cs i).add (x.mv.at R.cOld i)).add (R.priv (R.viewAt (x.lt, ω.2) t i) i)) cs
    (if i = R.i0 then ⟨first.p.zipIdx.map fun y => y.1 + x.lead y.2, first.q⟩ else first)
def actor : RunIn → Id | .join i _ => i | .reply i _ => i | .fin i => i | .peek i _ => i
/-- A step of an ideal key generation or batch, with the law of new secrets as a parameter. It aborts at a pass on other common
parts than the first, and at a first pass with inconsistent outputs. -/
noncomputable def stepKB (law : List Common → Sec → Dist New) (fx : Option Fix) (x : RunIn) :
    Dist (RunOut × RunSt × Option Fix) :=
  let r := R.step ω t x
  match r.1, fx with
  | .pass _ cs first, none =>
    let c0 := cs.take (R.k + 6); let a := secOf (R.hon R.S) (R.outAt ω r.2 c0)
    if FitS R.f (R.hon R.S) (R.outAt ω r.2 c0) a then
      (law c0 a).map fun d => let y : Fix := ⟨c0, d.1.sub a, d.2.1, d.2.2⟩; (R.moved ω r.2 y (actor x) cs first, r.2, some y)
    else .zero
  | .pass _ cs first, some y => if cs.take (R.k + 6) = y.cs then .pure (R.moved ω r.2 y (actor x) cs first, r.2, fx) else .zero
  | o, _ => .pure (o, r.2, fx)

/-- The loaded shares of the old parties, and their secret through the honest ones. -/
def keyAt (j : Id) : Sec := Vec.sec (((t.join j).map Join.key).getD Vec.nil)
def kappa : Sec := (secOf (R.hon R.S) (keyAt t)).vec.sec
def rekey (g : Id → Vec) : RunSt := { t with join := fun j => (t.join j).map fun J => { J with key := g j } }
/-- A step of an ideal resharing. It aborts at a pass if the old shares are consistent and [k̂]' + d is no sharing of 0. -/
noncomputable def stepR (x : RunIn) : Dist (RunOut × RunSt) :=
  let z := fun j => ((keyAt t j).sub ((R.kappa t).at R.cOld j)).vec
  let r := R.step ω (rekey t z) x
  let t' := rekey r.2 fun j => (((t.join j).orElse fun _ => r.2.join j).map Join.key).getD Vec.nil
  match r.1 with
  | .pass o cs first =>
    if FitS R.f (R.hon R.S) (fun j => (z j).sec) .zero →
        FitS R.f' (R.hon R.N) (fun j => (stored .reshare (R.outAt ω r.2 cs j) (cs.getD 2 .nil).sum).sec) .zero then
      .pure (.pass (o.add ((R.kappa t).at R.cNew (actor x))) cs first, t')
    else .zero
  | o => .pure (o, t')
end Par

noncomputable def engI : Sys EngQ RunOut where
  σ := Option (Par × Om × RunSt × Option Fix)
  init := .pure none
  step s q := match s, q with
    | none, .init R => if R.Ok then (unifT Om).map fun ω => (.quiet, some (R, ω, .init, none)) else .zero
    | some (R, ω, t, fx), .act x =>
      if R.kind = .reshare then (R.stepR ω t x).map fun r => (r.1, some (R, ω, r.2, fx))
      else (R.stepKB ω t (R.fresh ω (R.step ω t x).2) fx x).map fun r => (r.1, some (R, ω, r.2))
    | _, _ => .zero

noncomputable def engAt (R : Par) : Sys RunIn RunOut :=
  ⟨Om × RunSt, (unifT Om).map fun ω => (ω, .init), fun s x => .pure ((R.step s.1 s.2 x).1, (s.1, (R.step s.1 s.2 x).2))⟩
noncomputable def engKB (R : Par) : Sys RunIn RunOut :=
  ⟨Om × RunSt × Option Fix, (unifT Om).map fun ω => (ω, .init, none),
   fun s x => (R.stepKB s.1 s.2.1 (R.fresh s.1 (R.step s.1 s.2.1 x).2) s.2.2 x).map fun r => (r.1, (s.1, r.2))⟩
noncomputable def engR (R : Par) : Sys RunIn RunOut :=
  ⟨Om × RunSt, (unifT Om).map fun ω => (ω, .init), fun s x => (R.stepR s.1 s.2 x).map fun r => (r.1, (s.1, r.2))⟩
def StmtEB : Prop := ∀ R : Par, R.Ok → R.kind = .batch → ¬ R.pk → SysClose (1 / 2 ^ 384) (engAt R) (engKB R)
def StmtEP : Prop := ∀ R : Par, R.Ok → R.pk → SysClose (1 / 2 ^ 384) (engAt R) (engKB R)
def StmtEK : Prop := ∀ R : Par, R.Ok → R.kind = .keygen → SysClose (1 / 2 ^ 384) (engAt R) (engKB R)
def StmtER : Prop := ∀ R : Par, R.Ok → R.kind = .reshare → SysClose (1 / 2 ^ 384) (engAt R) (engR R)

end E2E
