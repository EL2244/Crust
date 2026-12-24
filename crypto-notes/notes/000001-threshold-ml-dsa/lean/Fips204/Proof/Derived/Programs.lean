import Fips204.Statement.Derived
import Fips204.Proof.Derived.Congr
/-! # The standard's algorithms as programs that call H

Each program reads H only through pub and priv, which the real game answers from one random oracle, and the hybrid game from a
public and a private one. priv reads the points that hold secrets: the seed's expansion, ExpandS, the signing seed rho'' and
ExpandMask. pub reads the rest. At the end each program applies the standard's own function to the answers that it read, so
that it computes that function (Computes, in Reads). -/
noncomputable section
namespace Fips204.Derived
open Common

variable {Q : Type} {R : Q → Type} (G : Bytes → ℕ → Fin 256) (b : Bound) (pub priv : Bytes → Prog Q R Long)

/-- The bytes of an answer, as a stream. -/
def stream (o : Long) : ℕ → Fin 256 := fun i => if h : i < 1024 then o ⟨i, h⟩ else 0
/-- The functions whose H answers from the list of points and answers read so far, the first match first, and 0 elsewhere. -/
def patch (L : List (Bytes × Long)) : Xof :=
  ⟨fun x => ((L.find? (·.1 = x)).map fun e => stream e.2).getD fun _ => 0, G⟩
/-- The first n bytes of an answer. -/
def first (o : Long) (n : ℕ) : Bytes := List.ofFn fun i : Fin n => stream o i

/-- Reads each point of the list, in order, with its answer. -/
def readAll (read : Bytes → Prog Q R Long) : List Bytes → Prog Q R (List (Bytes × Long))
  | [] => pure []
  | y :: ys => do let o ← read y; let L ← readAll read ys; pure ((y, o) :: L)

/-- KeyGen_internal: the seed's expansion and ExpandS in private, then H(pk) in public. -/
def keyGenP (xi : Bytes) : Prog Q R (Option (Bytes × Bytes)) := do
  let y0 := xi ++ integerToBytes ml65.k 1 ++ integerToBytes ml65.l 1
  let o0 ← priv y0
  let L ← readAll priv (expandSPoints ml65 (part (first o0 128) 32 64))
  let L := (y0, o0) :: L
  match keyGenInternal ml65 (patch G L) b xi with
  | none => pure none
  | some (pk, _) => do
    let t ← pub pk
    pure (keyGenInternal ml65 (patch G ((pk, t) :: L)) b xi)

/-- One pass of the signer's loop: ExpandMask in private, then the commitment hash and SampleInBall in public. -/
def attemptP (A : Vector (Vector Rq ml65.l) ml65.k) (s1 : Vector Rq ml65.l) (s2 t0 : Vector Rq ml65.k) (mu rho'' : Bytes)
    (kappa : ℕ) (L : List (Bytes × Long)) : Prog Q R (Option (Option (Bytes × Vector Rq ml65.l × Vector R2 ml65.k)) × List (Bytes × Long)) := do
  let M ← readAll priv (maskPoints ml65 rho'' kappa)
  let L := M ++ L
  let y := modq (expandMask ml65 (patch G L) rho'' kappa)
  let w1 := ((matrixVectorNTT A (y.map ntt)).map intt).map (·.map (highBits ml65))
  let x := mu ++ w1Encode ml65 w1
  let o ← pub x
  let L := (x, o) :: L
  let ct := first o (ml65.lambda / 4)
  let oc ← pub ct
  let L := (ct, oc) :: L
  pure (attempt ml65 (patch G L) b A s1 s2 t0 mu rho'' kappa, L)

/-- The loop of Algorithm 7, for at most n passes. -/
def attemptsP (A : Vector (Vector Rq ml65.l) ml65.k) (s1 : Vector Rq ml65.l) (s2 t0 : Vector Rq ml65.k) (mu rho'' : Bytes) :
    (n kappa : ℕ) → List (Bytes × Long) → Prog Q R (Option (Bytes × Vector Rq ml65.l × Vector R2 ml65.k))
  | 0, _, _ => pure none
  | n + 1, kappa, L => do
    let (r, L) ← attemptP G b pub priv A s1 s2 t0 mu rho'' kappa L
    match r with
    | none => pure none
    | some (some a) => pure (some a)
    | some none => attemptsP A s1 s2 t0 mu rho'' n (kappa + ml65.l) L

/-- Sign_internal: mu in public, rho'' in private, then the loop. -/
def signP (sk M rnd : Bytes) : Prog Q R (Option Bytes) := do
  let s := skDecode ml65 sk
  let om ← pub (s.tr ++ M)
  let mu := first om 64
  let or ← priv (s.K ++ rnd ++ mu)
  let rho'' := first or 64
  match expandA ml65 (patch G []) b s.rho with
  | none => pure none
  | some A => do
    let r ← attemptsP G b pub priv A ((modq s.s1).map ntt) ((modq s.s2).map ntt) ((modq s.t0).map ntt) mu rho'' b.tries 0 []
    pure (r.map fun v => sigEncode ml65 v.1 (centre v.2.1) v.2.2)

/-- Verify_internal, all in public: H(pk), mu, SampleInBall's answer, and H(mu ‖ w1Encode(w1')). It always makes the four
reads, where the standard may stop before the last. -/
def verifyP (pk M sig : Bytes) : Prog Q R (Option Bool) := do
  let tr ← pub pk
  let om ← pub (first tr 64 ++ M)
  let mu := first om 64
  let ct := (sigDecode ml65 sig).1
  let oc ← pub ct
  let L := [(ct, oc), (first tr 64 ++ M, om), (pk, tr)]
  let A := (expandA ml65 (patch G L) b (pkDecode ml65 pk).1).getD (Vector.replicate _ (Vector.replicate _ 0))
  let c := (sampleInBall ml65 (patch G L) b ct).getD (Vector.replicate _ 0)
  let h := (sigDecode ml65 sig).2.2.getD (Vector.replicate _ (Vector.replicate _ false))
  let x := mu ++ w1Encode ml65 (Vector.zipWith (Vector.zipWith (useHint ml65)) h
    (approximation ml65 A (sigDecode ml65 sig).2.1 c (pkDecode ml65 pk).2))
  let o ← pub x
  pure (verifyMu ml65 (patch G ((x, o) :: L)) b pk mu sig)

end Fips204.Derived
