import Model.Fun
/-! The functionality with early commitments, late coins, challenges and reclaimed nonces. -/
namespace E2E
open Lean.Grind MM Fields Classical Skel
open Sig.Assemble (toq)
attribute [local instance] Semiring.natCast Ring.intCast

/-- What the caller knows of the terms of a challenge, by honest place: shares of the masks and of ν, weights, rows, the known parts of
the keys (60 values) and of the responses by challenge. -/
structure ChalIxIn where
  m : Nat
  av : Id → Nat → FP
  nv : Id → Nat → FP
  lam : Id → FP
  ell : Id → FP
  pos : Id → Nat
  xv : Id → Nat → FP
  zv : Id → Nat → List Fq
  elq : Id → Fq
/-- What the hidden parts A of mask e and N of ν add to the term of i. -/
def ChalIxIn.term (g : ChalIxIn) (i : Id) (e : Nat) (A N : FP) : FP :=
  g.lam i * ((g.av i e + A * g.ell i) * (g.nv i (e % 60 / 10) + N * g.ell i) - g.av i e * g.nv i (e % 60 / 10))
def ChalIxIn.Ok (g : ChalIxIn) (H : List Id) : Prop :=
  g.m ≤ 128 ∧ (∀ i ∈ H, g.pos i < g.m ∧ ∀ j ∈ H, g.pos i = g.pos j → i = j) ∧ (∀ i j, (g.zv i j).length = 1024) ∧
    ∀ e, e < 60 * g.m → ∀ A N, MM.lsum H (fun i => g.term i e A N) = A * (1 + N)
/-- A batch: degree, size, honest signers, the known part of the nonces, the draw and the late streams. -/
structure HBat where
  f : Nat
  K : Nat
  H : List Id
  xk : Nat → FP
  d : BatchDraw
  lt : Ix → FP
structure HPh where
  b : Nat
  I : List Nat
  ts : List Nat
  /-- the challenges by number, if each place has a pair -/
  o : Option (List (Sig.NP Int))
  g : Option ChalIxIn := none
structure St2 where
  kr : KSt := {}
  bats : List HBat := []
  phs : List HPh := []
  /-- reclaimed items, by batch, and signed messages -/
  ret : List (Nat × Nat) := []
  msgs : List Bytes := []
inductive Q2
  | hash (x : Bytes)
  | kg (q : KQ)
  | sample (f K : Nat) (H : List Id) (xk : Nat → FP)
  /-- kn a is the known part of the commitment of nonce a, and ts are the kits -/
  | psi (b : Nat) (I : List Nat) (M : Bytes) (kn : Nat → Nat → Fq) (ts : List Nat)
  | test (b : Nat) (I : List Nat)
  | chalIx (b : Nat) (I : List Nat) (g : ChalIxIn)
  | encResp (b : Nat) (I : List Nat) (i : Id) (j : Nat)
  | key (b : Nat) (I : List Nat) (i : Id) (j : Nat) (x : List FP)
inductive A2
  | y (y : Y)
  | kg (a : KA)
  /-- s − ŝ and the hidden parts of all commitments -/
  | drawn (st : Nat → Nat) (w : List Fq)
  | p (v : List FP)
  | terms (h : Id → List FP)
  | bytes (b : Bytes)
  | bit (b : Bool)
abbrev Adv2 := Prog Q2 A2 (Bytes × Bytes)
def Q2.isHash : Q2 → Nat | .hash _ => 1 | _ => 0
def Q2.isMsg : Q2 → Nat | .hash _ => 0 | _ => 1

namespace HBat
variable (E : Env) (k : FKey) (B : HBat)
def yb (a : Nat) : Nat → Int := lifted B.f (fun m => B.d.nonce a m - (B.xk (2048 * a + m)).val) (B.d.dt a)
noncomputable def w (a m : Nat) : Fq := (abar (E.xa k.rho) (polysQ (B.yb a)) (m / 256)).coeff (m % 256)
/-- The opened value, the bit and the response for nonce a, side t mod 2 of kit ⌊t/2⌋ and the challenge c. -/
def v (a t : Nat) (c : Sig.NP Int) : FP := ((rowL.expo k.s (B.d.nonce a) c + (B.d.nonceKit (t / 2)).kept (t % 2) : Int) : FP)
def bit (a t : Nat) (c : Sig.NP Int) : FP :=
  Sig.iv (liveU (sideU (B.d.nonceKit (t / 2)).u (t % 2)) ∧ rowL.Admits (B.v k a t c).val ((B.d.nonceKit (t / 2)).r (t % 2)))
noncomputable def z (a : Nat) (c : Sig.NP Int) (n : Nat) : Fq := (B.yb a n : Fq) + (toq c * polysQ k.s (n / 256)).coeff (n % 256)
/-- The streams between honest signers, and the hidden part of value e of the keys of i in phase p. -/
def st : Lab → Id → Id → Nat → FP := rdS B.lt (.inl ())
def xi (p : Nat) (i : Id) (e : Nat) : FP := keyAmong B.st B.H i (8192 * p + 7680 + e)
def keyAt (g : ChalIxIn) (p : Nat) (i : Id) (j : Nat) : List FP := tab 10 fun e => g.xv i (10 * j + e) + B.xi p i (10 * j + e)
end HBat
/-- Nonce, side and challenge by challenge index. -/
def HPh.rows (φ : HPh) : List (Nat × Nat × Sig.NP Int) := withKits φ.I φ.ts (φ.o.getD [])
noncomputable def St2.at (s : St2) (b : Nat) (I : List Nat) : Option (HBat × HPh × Nat) :=
  (s.bats[b]?).bind fun B => (s.phs.zipIdx.find? fun x => x.1.b = b ∧ x.1.I = I).map fun x => (B, x)

/-- The functionality for the key k with n blocks. A call outside its rules ends the game. -/
noncomputable def fun2 (E : Env) (k : FKey) (n : Nat) (s : St2) : Q2 → Prog Bytes Y (A2 × St2)
  | .hash x => (askH x).map fun y => (.y y, s)
  | .kg q => .coin (k.kr E s.kr q) fun r => .ret (.kg r.1, { s with kr := r.2 })
  | .sample f K H xk =>
    if ¬ (1 ≤ f ∧ f ≤ 63 ∧ K = 32 ∧ s.kr.e.isSome ∧ H.Nodup ∧ 2 ≤ H.length ∧ (s.bats.map (·.K / 4)).sum + K / 4 ≤ n) then
      Prog.fail else
    .coin (batchDraw f K) fun d => .coin (unifT (Ix → FP)) fun lt => let B : HBat := ⟨f, K, H, xk, d, lt⟩
      .ret (.drawn d.sh ((List.range K).flatMap fun a => tab 1024 (B.w E k a)), { s with bats := s.bats ++ [B] })
  | .psi b I M kn ts => match s.bats[b]?, s.kr.e with
    | some B, some sh =>
      if ¬ (Shape I ∧ phNo I < nPh ∧ (∀ a ∈ nonces I, a < B.K) ∧ ts.length = (nonces I).length ∧ ts.Nodup ∧
          (∀ t ∈ ts, t < nKit B.K) ∧ (∀ φ ∈ s.phs, φ.b = b → (∀ c ∈ I, c ∉ φ.I) ∧ ∀ t ∈ ts, t ∉ φ.ts) ∧
          ∀ c ∈ I.dropLast, 32 ≤ c → (b, c) ∈ s.ret) then Prog.fail else
      let ψ := tab 10 fun e => (B.d.ex (8192 * phNo I + e) : FP)
      (muProg (k.key E sh) M).bind fun μ =>
      (pickSeed E (E.xa k.rho) μ ψ (((nonces I).map fun a m => B.w E k a m + kn a m).zipIdx)).map fun o =>
        (.p ψ, { s with phs := s.phs ++ [{ b := b, I := I, ts := ts, o := (o.mapM id).map flatP }], msgs := M :: s.msgs })
    | _, _ => Prog.fail
  | .test b I => match s.at b I with
    | some (B, φ, _) => if φ.o = none then Prog.fail else .ret (.p (φ.rows.map fun x => B.v k x.1 x.2.1 x.2.2), s)
    | none => Prog.fail
  | .chalIx b I g => match s.at b I with
    | some (B, φ, u) => if ¬ (φ.o ≠ none ∧ φ.g = none ∧ g.Ok B.H) then Prog.fail else
      let bs := φ.rows.map fun x => B.bit k x.1 x.2.1 x.2.2; let p := phNo I
      .ret (.terms fun i => if i ∉ B.H then [] else tab (60 * g.m) fun e => g.term i e (B.d.ex (8192 * p + 10 + e)) (nuOf bs (e % 60 / 10)) +
          padAt B.st .late B.H i (8192 * p + e) + if e / 60 = g.pos i then B.xi p i (e % 60) else 0,
        { s with phs := s.phs.set u { φ with g := some g } })
    | none => Prog.fail
  | .encResp b I i j => match s.at b I with
    | some (B, φ, _) => (match φ.g, φ.rows[j]? with
      | some g, some x => if i ∉ B.H then Prog.fail else
        (encRespProg (B.keyAt g (phNo I) i j) (tab 1024 fun m => (g.zv i j).getD m 0 + B.z k x.1 x.2.2 m * g.elq i)).map fun c => (.bytes c, s)
      | _, _ => Prog.fail)
    | none => Prog.fail
  | .key b I i j x => match s.at b I with
    | some (B, φ, _) => (match φ.g with
      | some g => if ¬ (i ∈ B.H ∧ j < φ.rows.length) then Prog.fail else
        if x = B.keyAt g (phNo I) i j then .ret (.bit true, { s with ret := (back I j).map (b, ·) ++ s.ret }) else .ret (.bit false, s)
      | none => Prog.fail)
    | none => Prog.fail

/-- Success against it, under the shifted key. A key that fails the test counts as a loss. -/
noncomputable def succF2 (E : Env) (n : Nat) (A : Adv2) : Rat :=
  fkey.E fun k => if k.pass then (((A.via (fun2 E k n) {}).bind fun r => match r.2.kr.e with
    | some e => if r.1.1 ∈ r.2.msgs then .ret false else verifyProg E (k.key E e) r.1.1 r.1.2
    | none => .ret false).out sysH).Pr id else 0
/-- Guessed seeds and keys; keys that meet; values of H that meet, for n blocks, qH calls of H and qM
other calls. -/
def δ2 (n qH qM : Nat) : Rat := ((qH : Rat) + 512 * qM + 1) * (n + 1) / 2 ^ 322 + ((n : Rat) + 1) ^ 2 / 2 ^ 306 +
  ((qH : Rat) + 1024 * qM + 4) ^ 2 / 2 ^ 512

end E2E
