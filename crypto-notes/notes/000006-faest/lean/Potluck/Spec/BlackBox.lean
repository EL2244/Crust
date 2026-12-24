import Potluck.Spec.BlackBoxGames
import Potluck.Spec.SingleReductions
import Faest.Spec.Instances
/-!
# Presignatures from ordinary signatures, for any `H₅` (`thm:blackbox` of the paper)

Both reductions run the forger once, through `Single.play`, which answers an ordinary signing query by
finishing a presignature at once and then verifies the forgery. Neither depends on the fixed hash function.
Running time is not formalised. Lists stand for dictionaries: `source` is one lookup by `(ch₂, a, μ)`, and the
reductions here never read the `ro` events. The propositions are proved in `Potluck/BlackBox/Main.lean`.

Seven hashes are fixed functions, `H₂¹` and `H₂²` among them, so ordinary unforgeability in this model is an
assumption that no other theorem here discharges. The cipher of the tree is AES. The paper also allows other ciphers,
and oracles in the place of the fixed functions. Queries are bounded for each hash separately, so a forger with `q`
queries in all is covered with `4q` in the last term.

The inequality is the paper's, but the reductions differ slightly: the forger forwards `H₃` and `H₇`, redirects every
counter and takes a key from any query to `H₃`, and the predictor makes one more guess.
-/
namespace Faest.BlackBox
open Prog hiding pure bind
open Single (SignerQ SignerSig play)
variable (C : Ctx) {S : Sig} {α : Type} {N : Nat}

inductive Event (C : Ctx) (N : Nat) where
  | ro (q : Query) (answer : C.Ans)
  | fin (j : Fin N) (mu : C.Mu)

/-- A signer that hands out `N` presignatures in order. It keeps their count, and a log with the newest event first. -/
def pool [NeZero N] (pub : Fin N → C.Pub) (ro : List (Event C N) → Query → Prog S C.Ans)
    (fin : Fin N → C.Mu → Prog S (Vector C.K 7 × Option (Signature C.P))) :
    (q : SignerQ C (Fin N)) → Nat × List (Event C N) → Prog S ((SignerSig C (Fin N)).R q × Nat × List (Event C N))
  | .ro q, s => (ro s.2 q).bind fun a => .pure (a, s.1, .ro q a :: s.2)
  | .pre, s => .pure ((pub (Fin.ofNat N s.1), Fin.ofNat N s.1), s.1 + 1, s.2)
  | .fin j mu, s => (fin j mu).bind fun r => .pure (r, s.1, .fin j mu :: s.2)

/-! ## The predictor: sign honestly, and guess every `a` that is hashed -/

/-- The field `a` of an input to `H₂³`. -/
def fieldA (q : Query) : Vector C.K 7 := (chunks C.P.lam 7 (q.inp.drop (3 * C.P.lam + 64))).map GF.mk

def askRO (q : Query) : Prog (PredSig C N) C.Ans := ask (S := PredSig C N) (.ro q)
def askGuess (a : Vector C.K 7) : Prog (PredSig C N) Unit := ask (S := PredSig C N) (.guess a)
def askReveal (j : Fin N) : Prog (PredSig C N) C.Key := ask (S := PredSig C N) (.reveal j)

def guessingRO (q : Query) : Prog (PredSig C N) C.Ans :=
  if q.tag = .H23 then (askGuess C (fieldA C q)).bind fun _ => askRO C q else askRO C q

def revealingFin (k : C.Key) (pk : PK C.P) (pubs : Vector C.Pub N) (j : Fin N) (mu : C.Mu) :
    Prog (PredSig C N) (Vector C.K 7 × Option (Signature C.P)) := do
  let r ← askReveal C j
  let p ← (C.preSign k pk r pubs[j].ivpre).lift (S := C.O) (askRO C)
  askGuess C p.a
  let σ ← (C.finish p mu).lift (S := C.O) (askRO C)
  pure (p.a, σ)

def predictor (N : Nat) [NeZero N] (strong : Bool) (A : C.PreForger) : Predictor C N := fun k pk pubs => do
  let _ ← (play C (Fin N) strong A pk).simulate
    (pool C (pubs[·]) (fun _ => guessingRO C) (revealingFin C k pk pubs)) (0, [])

/-! ## The forger: move signatures from one message to another -/

/-- Add `μ` to `a₁ ‖ a₂`, or remove it. -/
def mask (mu : C.Mu) (σ : Signature C.P) : Signature C.P := { σ with a := C.addMu mu σ.a }

/-- `pub` and `a`, as the verifier computes them from a signature from which `μ` has been removed. -/
def rebuild (pk : PK C.P) (σ : Signature C.P) : Prog C.O (C.Pub × Vector C.K 7) := do
  let lbl ← C.label pk
  let iv ← C.hash .H4 (C.zH4 σ.ivpre lbl) 128
  let δ : C.Chal := σ.ch3.setWidth _
  let uh ← C.uhash iv
  let rc ← C.reconstruct iv uh δ σ.coms σ.nodes.toList σ.c σ.cmult
  let ch1 ← C.hash .H21 (C.z1 lbl rc.com σ.c σ.cmult σ.ivpre) _
  let vt := C.dTilde ch1 rc (C.delta δ) σ.ut
  let ch2 ← C.hash .H22 (C.z2 ch1 σ.ut vt σ.d) _
  let coms := C.openedComs δ σ.coms (C.leaves uh iv (C.openedKeys iv δ σ.nodes.toList))
  pure (⟨σ.ivpre, coms, σ.c, σ.cmult, σ.d, σ.ut, vt, ch2⟩,
    #v[C.owfVerify pk σ.d rc.Q rc.qbar ch2 (C.delta δ) σ.a] ++ σ.a)

structure Parsed (C : Ctx) where
  pub : C.Pub
  a : Vector C.K 7
  mu : C.Mu

def parse (pk : PK C.P) (msg : Bits) (σ : Signature C.P) : Prog C.O (Parsed C) := do
  let mu ← C.digest pk msg
  let r ← rebuild C pk (mask C mu σ)
  pure ⟨r.1, r.2, mu⟩

/-- The query `H₂³(ch₂ ‖ a ‖ μ ‖ ctr)`. -/
def point (ch2 : C.Ch2) (a : Vector C.K 7) (mu : C.Mu) (ctr : BitVec 32) : Query := ⟨.H23, C.z3' ch2 a.toList mu ctr⟩

def fieldCtr (q : Query) : BitVec 32 := ofBits 32 (q.inp.drop (12 * C.P.lam + 64))

/-- The signature, if any, that was moved to the digest in the query `q`, and has its `ch₂` and `a`. -/
def source (T : Fin N → Parsed C) (q : Query) : List (Event C N) → Option (Fin N)
  | [] => none
  | .ro _ _ :: log => source T q log
  | .fin j mu :: log => if q = point C (T j).pub.ch2 (T j).a mu (fieldCtr C q) then some j else source T q log

/-- Such a query is answered at the digest that the signature came with. -/
def redirect (T : Fin N → Parsed C) (log : List (Event C N)) (q : Query) : Query :=
  (source C T q log).elim q fun j => point C (T j).pub.ch2 (T j).a (T j).mu (fieldCtr C q)

/-- Run `f 0, …, f (n-1)`. -/
def each : (n : Nat) → (Fin n → Prog S α) → Prog S (Vector α n)
  | 0, _ => .pure #v[]
  | n + 1, f => (each n fun i => f i.castSucc).bind fun v => (f (Fin.last n)).bind fun a => .pure (v.push a)

def orZero (σ : Option (Signature C.P)) : Signature C.P := σ.getD (Signature.read C.P [])

/-- If a query to `H₃` held a valid key, sign the empty message. Otherwise pass the forgery on, after moving it
back if it rests on a redirected query. -/
def conclude (pk : PK C.P) (msgs : Fin N → Bits) (T : Fin N → Parsed C) (o : Single.Outcome C)
    (log : List (Event C N)) : Prog C.O (Bits × Bits) :=
  match o.guesses.find? (C.validKey pk) with
  | some k => (C.sign' k pk [] 0).bind fun σ => .pure ([], (orZero C σ).toBits)
  | none => (parse C pk o.msg o.σ).bind fun f => .pure <|
    (source C T (point C f.pub.ch2 f.a f.mu o.σ.ctr) log).elim (o.msg, o.σ.toBits)
      fun j => (msgs j, (mask C (T j).mu (mask C f.mu o.σ)).toBits)

def forger (N : Nat) [NeZero N] (strong : Bool) (A : C.PreForger) : RmaForger C N := fun pk signed => do
  let T ← each N fun j => parse C pk signed[j].1 (orZero C signed[j].2)
  let r ← (play C (Fin N) strong A pk).simulate
    (pool C (T[·].pub) (fun log q => ask (S := C.O) (redirect C (T[·]) log q))
      fun j mu => .pure (T[j].a, signed[j].2.map fun σ => mask C mu (mask C T[j].mu σ))) (0, [])
  conclude C pk (signed[·].1) (T[·]) r.1 r.2.2

/-! ## The theorem -/

/-- `4 (q + N + 1)² / 2^(2λ)`, where `q` counts the queries to the four random oracles. -/
def epsMove (q : Tag → Nat) (N : Nat) : Rat :=
  (4 * (q .H20 + q .H23 + q .H3 + q .H7 + N + 1) ^ 2 : Nat) / 2 ^ (2 * C.P.lam)

end BlackBox
open BlackBox

/-- For the twelve parameter sets, every fixed `H`, existential or strong unforgeability on both sides, and
deterministic or randomised signing on the right. -/
def PreToOrdinary : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX strong det : Bool),
    let C := faest s T skWithX
    C.TablesOK → ∀ (H : Query → C.Ans) A q qs qp, C.PreBounded A q qs qp → ∀ (N : Nat) [NeZero N], qs + qp ≤ N →
      probMixed H (C.preGame strong A) ≤ probMixed H (rmaGame C strong det N (forger C N strong A))
        + probMixed H (predGame C N (predictor C N strong A)) + epsMove C q N

/-- The predictor's guesses, and the forger's queries to the random oracles. The `2^32` is the worst case of the
one signature that it makes if it finds a key. -/
def PreToOrdinaryResources : Prop :=
  ∀ (C : Ctx) strong A q qs qp, C.PreBounded A q qs qp → ∀ (N : Nat) [NeZero N], qs + qp ≤ N →
    Guesses C (predictor C N strong A) (q .H23 + N + 1) ∧
    ∀ pk signed t, isRandom t → (forger C N strong A pk signed).AtMost (fun x : Query => x.tag = t)
      (q t + 1 + if t = .H20 then 2 * N + 1 else if t = .H23 then 2 ^ 32 else 0)

/-- The presigning box needs no random oracle. -/
def BoxIsOracleFree : Prop := ∀ (C : Ctx) (H : Query → C.Ans) k pk r ivpre, ∃ p, mixed H (C.preSign k pk r ivpre) = .pure p

end Faest
