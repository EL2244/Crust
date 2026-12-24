import Potluck.Spec.PreGame
/-! # A model in which the box evaluates no random oracle, and two games in it -/
namespace Faest.BlackBox
open Prog hiding pure bind
variable (C : Ctx) {S : Sig} {α : Type}

/-- The hashes that stay random. `preSign` calls none of them. -/
def isRandom : Tag → Bool
  | .H20 | .H23 | .H3 | .H7 => true
  | _ => false

/-- Answer all other hash queries, those to `H₅` among them, by the fixed function `H`. -/
def mixed {m : Nat} (H : Query → BitVec m) (p : Prog (RO m) α) : Prog (RO m) α :=
  p.lift (S := RO m) fun q => if isRandom q.tag then ask (S := RO m) q else .pure (H q)

def probMixed {m : Nat} (H : Query → BitVec m) (p : Prog (RO m) Bool) : Rat := probROM (mixed H p)

/-! ## Ordinary unforgeability, under a random-message attack -/

/-- The forger gets `N` signed messages, and has no signing oracle. -/
abbrev RmaForger (N : Nat) := PK C.P → Vector (Bits × Option (Signature C.P)) N → Prog C.O (Bits × Bits)

/-- Sign a uniform `2λ`-bit message, with `ρ = 0` if `det` and a uniform `ρ` otherwise. -/
def signRandom (det : Bool) (k : C.Key) (pk : PK C.P) : Prog C.O (Bits × Option (Signature C.P)) := do
  let m ← bits (2 * C.P.lam)
  let rho ← C.pickRho det
  let σ ← C.sign' k pk (toBits m) rho
  pure (toBits m, σ)

def rmaGame (strong det : Bool) (N : Nat) (B : RmaForger C N) : Prog C.O Bool := do
  let kp ← C.keyGen
  let signed ← vec (signRandom C det kp.1 kp.2) N
  let out ← B kp.2 signed
  let ok ← C.verifyBits' kp.2 out.1 out.2
  pure (ok && C.isFresh strong signed.toList out.1 out.2)

/-! ## Predicting `a` -/

inductive PredQ (C : Ctx) (N : Nat) where
  | ro (q : Query)
  | guess (a : Vector C.K 7)
  | reveal (j : Fin N)

abbrev PredSig (N : Nat) : Sig := ⟨PredQ C N, fun | .ro _ => C.Ans | .guess _ => Unit | .reveal _ => C.Key⟩

/-- The predictor gets the signing key and the public parts of `N` presignatures. -/
abbrev Predictor (N : Nat) := C.Key → PK C.P → Vector C.Pub N → Prog (PredSig C N) Unit

structure PredState (C : Ctx) (N : Nat) where
  guesses : List (Vector C.K 7) := []
  revealed : List (Fin N) := []
  won : Bool := false

/-- `reveal j` returns the root seed of presignature `j`. The first such call wins if its `a` was guessed. -/
def predOracles {N : Nat} (ps : Vector (C.Key × C.Presig) N) :
    (q : PredQ C N) → PredState C N → Prog C.O ((PredSig C N).R q × PredState C N)
  | .ro q, s => do pure (← ask (S := C.O) q, s)
  | .guess a, s => pure ((), { s with guesses := a :: s.guesses })
  | .reveal j, s => pure (ps[j].1,
      { s with revealed := j :: s.revealed, won := s.won || (j ∉ s.revealed ∧ ps[j].2.a ∈ s.guesses) })

def seededPresig (k : C.Key) (pk : PK C.P) : Prog C.O (C.Key × C.Presig) := do
  let r ← bits C.P.lam
  let ivpre ← bits 128
  let p ← C.preSign k pk r ivpre
  pure (r, p)

def predGame (N : Nat) (P : Predictor C N) : Prog C.O Bool := do
  let kp ← C.keyGen
  let ps ← vec (seededPresig C kp.1 kp.2) N
  let r ← (P kp.1 kp.2 (ps.map (·.2.pub))).simulate (predOracles C ps) {}
  pure r.2.won

def PredQ.isGuess {C : Ctx} {N : Nat} : PredQ C N → Bool | .guess _ => true | _ => false

/-- At most `g` guesses. -/
def Guesses {N : Nat} (P : Predictor C N) (g : Nat) : Prop := ∀ k pk pubs, (P k pk pubs).AtMost PredQ.isGuess g

end Faest.BlackBox
