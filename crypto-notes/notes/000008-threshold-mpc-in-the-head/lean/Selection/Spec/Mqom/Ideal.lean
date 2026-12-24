import Selection.Spec.Counting
import Selection.Spec.Mqom.Scheme
/-! # The ideal-cipher bound for correlated trees (`simulators:mqom` (a)) -/
namespace Selection.Mqom
open Faest
open Faest.Prog hiding pure bind
variable {P : Params} {α : Type}

abbrev Hashes (P : Params) := (t : Tag) → Bits → BitVec (t.len P)

def cipherIn (H : Hashes P) : CipherIn (O P) 128 128 where
  asks | .enc k p => some (.enc k.val p.val) | .dec k c => some (.dec k.val c.val) | .hash .. => none
  block | .enc .., a => a.val | .dec .., a => a.val | .hash .., _ => 0
  fns E | .enc k p => ⟨E.enc k.val p.val⟩ | .dec k c => ⟨E.dec k.val c.val⟩ | .hash t x => H t x
  block_fns E q c h := by cases q <;> cases h <;> rfl
  fns_congr E E' q h := by cases q <;> first | rfl | exact congrArg GF.mk (Option.some.inj h)

/-- Calls of the cipher under keys whose last bit is 0. -/
def Call.counts : Call → Bool
  | .enc k _ | .dec k _ => !k.val.msb
  | .hash .. => false

/-! ## Partial-guessing one-wayness -/

inductive GuessQ where
  | fn (q : Call)
  | guess (g : K)

abbrev GuessSig (P : Params) : Sig := ⟨GuessQ, fun | .fn q => (O P).R q | .guess _ => Bool⟩

def GuessQ.isGuess : GuessQ → Bool | .guess _ => true | .fn _ => false
def GuessQ.counts : GuessQ → Bool | .guess _ => false | .fn q => q.counts

def pgowOracles (δ : K) : (q : GuessQ) → (won : Bool) → Prog (O P) ((GuessSig P).R q × Bool)
  | .fn q, won => .query q fun a => pure (a, won)
  | .guess g, won => pure (g == δ, won || g == δ)

def pgowGame (A : PK P → Prog (GuessSig P) Unit) : Prog (O P) Bool := do
  let (pk, w) ← gen
  pure (← (A pk).simulate (pgowOracles w[0]) false).2

def advPgow (H : Hashes P) (A : PK P → Prog (GuessSig P) Unit) : Rat :=
  icm fun E => (scheme P).probOthers ((cipherIn H).fns E) (pgowGame A)

/-! ## The reduction -/

/-- What a key is used for: a hidden node of height `h + 1`, a block of the commitment, or a call for the stream. -/
inductive Role where
  | node (h : Nat) | com₀ | com₁ | base | w | v

def roles (P : Params) : List Role := (List.range (P.ell - 1)).map .node ++ [.com₀, .com₁, .base, .w, .v]

def Role.key (P : Params) (salt : K) (e : Nat) : Role → K
  | node h => nodeKey P salt e (h + 1)
  | com₀ => tweak salt 0 e
  | com₁ => tweak salt 1 e
  | base => tweak salt 3 e
  | w => tweak salt 3 (e + 64)
  | v => tweak salt 3 (e + 128)

def Role.height : Role → Nat
  | node h => h + 1
  | _ => 0

/-- The hidden node of height `h` is the first block of the key plus the opened nodes of height at least `h`. -/
def above (z : Vector K P.ell) (h : Nat) : K := (z.toList.drop h).sum

/-- The part of a session that fixes keys and guesses. -/
structure Session (P : Params) where
  salt : K
  i : Indices P
  z : Paths P
  c : Vector (K × K) P.tau

/-- The input that gives the output `y`, for the calls that are not for a stream. The inverse of `ψ` is `ψ + id`. -/
def Role.solve (s : Session P) (e : Fin P.tau) (y : K) : Role → Option K
  | node h => let t := y + s.z[e].getD h 0; some (if s.i[e].getLsbD h then psi t + t else psi t)
  | com₀ => some (psi (y + s.c[e].1) + (y + s.c[e].1))
  | com₁ => some (psi (y + s.c[e].2) + (y + s.c[e].2))
  | _ => none

def slots (P : Params) : List (Fin P.tau × Role) := (List.finRange P.tau).flatMap fun e => (roles P).map (e, ·)

def label (k : BitVec 128) : BitVec 112 := k.extractLsb' 0 112

/-- The guesses for one call of the cipher: at most two for each of the first `ν` sessions that have its key. -/
def guesses (ν : Nat) (sessions : List (Session P)) (q : Selection.Call 128 128) : List K :=
  ((sessions.filter fun s => label s.salt.val == label q.key).take ν).flatMap fun s =>
    ((slots P).find? fun (e, r) => (r.key P s.salt e).val == q.key).toList.flatMap fun (e, r) =>
      (⟨q.inp⟩ :: (r.solve s e ⟨q.out⟩).toList).map (· + above s.z[e] r.height)

/-- Record the calls of the cipher. This does not read the hash functions in `cipherIn`. -/
def logged (p : Prog (O P) α) : Prog (O P) (α × List (Selection.Call 128 128)) := (cipherIn fun _ _ => 0).logged p

/-- A row and `Sim`, with the coins of `Sim` and the calls of `Rec` on nodes. -/
def simSession (pk : PK P) :
    Prog (O P) (((scheme P).Row × (scheme P).Triple) × Session P × List (Selection.Call 128 128)) := do
  let R ← vec (bits 256) 1
  let ch ← (scheme P).sel R
  let i ← indices ch
  let salt ← block
  let z ← vec (vec block P.ell) P.tau
  let c ← vec blockPair P.tau
  let aux ← vec block P.tau
  let α₁ ← vec block P.tau
  let (pub, a) ← recompute pk salt i z c (aux.map (cut P)) α₁
  let y ← if ch.isSome then released salt i z else pure []
  let logs ← tabulate P.tau fun e => logged (leavesWith salt e i[e].toNat z[e] ⟨0, c[e], 0, 0⟩)
  pure ((R, pub, a, y), ⟨salt, i, z, c⟩, logs.toList.flatMap (·.2))

/-- Run the ideal world from `pk`, and list the guesses. -/
def candidates (ν qp : Nat) (D : (scheme P).Distinguisher) (pk : PK P) : Prog (O P) (List K) := do
  let (_, ofGen) ← logged (equations pk.seed)
  let sessions := (← vec (simSession pk) qp).toList
  let (_, ofD) ← logged (D pk (sessions.map (·.1)))
  let Q := (ofGen ++ sessions.flatMap (·.2.2) ++ ofD).filter (!·.key.msb)
  pure (Q.flatMap (guesses ν (sessions.map (·.2.1))))

def reduction (ν qp : Nat) (D : (scheme P).Distinguisher) (pk : PK P) : Prog (GuessSig P) Unit := do
  let gs ← (candidates ν qp D pk).lift fun q => ask (S := GuessSig P) (.fn q)
  let _ ← mapList (β := Bool) (fun g => ask (S := GuessSig P) (.guess g)) gs

/-! ## Statements -/

/-- Calls of `Gen`, and of `Rec` on the nodes of one session. -/
def genCalls (P : Params) : Nat := P.m * P.ne
def nodeCalls (P : Params) : Nat := P.tau * (6 * 2 ^ P.ell - 2)

/-- On `qp` sessions, `D` makes at most `q` calls of the cipher under keys whose last bit is 0. -/
def Budget (D : (scheme P).Distinguisher) (qp q : Nat) : Prop :=
  ∀ pk l, l.length = qp → (D pk l).AtMost (S := O P) Call.counts q

def advZkIdeal (H : Hashes P) (qp : Nat) (D : (scheme P).Distinguisher) : Rat :=
  icm fun E => (scheme P).advZk ((cipherIn H).fns E) sim qp D

def IdealBound : Prop := ∀ P (H : Hashes P) (ν qp q : Nat) D, Budget D qp q →
  let qE := q + genCalls P + qp * nodeCalls P
  let bound := advPgow H (reduction ν qp D) + ν * qE / 2 ^ 128 +
    choose qp (ν + 1) / 2 ^ (112 * ν) + qp ^ 2 * (P.tau * (P.ell + 4)) / 2 ^ 240
  advZkIdeal H qp D ≤ bound ∧ -advZkIdeal H qp D ≤ bound

def ReductionCalls : Prop := ∀ P (ν qp q : Nat) (D : (scheme P).Distinguisher) pk, Budget D qp q →
  (reduction ν qp D pk).AtMost GuessQ.isGuess (2 * ν * (q + genCalls P + qp * nodeCalls P)) ∧
  (reduction ν qp D pk).AtMost GuessQ.counts (q + (qp + 1) * genCalls P + 3 * qp * nodeCalls P)

/-- The fast set with `ν = 4`, for `q'` calls by `D` and `Gen`. -/
def IdealBoundFast : Prop := ∀ H (qp q : Nat) (D : (scheme .fast).Distinguisher), Budget D qp q → qp ≤ 2 ^ 64 →
  let q' := q + 4288
  advZkIdeal H qp D ≤ advPgow H (reduction 4 qp D) + 4 * q' / 2 ^ 128 + qp / 2 ^ 111 ∧
  ∀ pk, (reduction 4 qp D pk).AtMost GuessQ.isGuess (8 * (q' + 26078 * qp))

/-! ## The games are the intended ones -/

def guessAll (gs : List K) (_ : PK P) : Prog (GuessSig P) Unit := do
  let _ ← mapList (β := Bool) (fun g => ask (S := GuessSig P) (.guess g)) gs

/-- Blind guessing wins with probability `Q / 2¹²⁸`, and needs its `Q` guesses. -/
def BlindGuessing : Prop := ∀ P H (gs : List K), gs.Nodup →
  advPgow H (guessAll (P := P) gs) = gs.length / 2 ^ 128 ∧
  ∀ pk n, (guessAll (P := P) gs pk).AtMost GuessQ.isGuess n ↔ gs.length ≤ n

/-- Test guesses of the first block of the key against the hidden commitment of tree `e` in the first session. -/
def keyGuesser (e : Fin P.tau) (gs : List K) : (scheme P).Distinguisher
  | _, [] => pure false
  | _, (R, pub, _, y) :: _ => do
    let some (_, i) ← sampleChallenge R[0] | pure false
    let z ← openedNodes pub.salt i y
    let leaves ← mapList (fun g => leaf pub.salt e (g + z[e].toList.sum)) gs
    pure (leaves.any (·.com == pub.coms[e].get i[e].toNat))

def selProb (f : (scheme P).Others) : Rat := (scheme P).probOthers f do
  pure (← (scheme P).sel (← vec (bits 256) 1)).isSome

/-- Ask the oracle of PGOW for the first `Q` blocks that `gs` lists. -/
def guessFirst (Q : Nat) (gs : PK P → Prog (O P) (List K)) (pk : PK P) : Prog (GuessSig P) Unit := do
  guessAll ((← (gs pk).lift fun q => ask (S := GuessSig P) (.fn q)).take Q) pk

/-- Test them against a session instead. -/
def testFirst (e : Fin P.tau) (Q : Nat) (gs : PK P → Prog (O P) (List K)) : (scheme P).Distinguisher := fun pk l => do
  keyGuesser e ((← gs pk).take Q) pk l

/-- Guesses that win PGOW distinguish, for all functions and every program that computes the guesses from the public key
with the cipher and the hash functions. -/
def KeyGuessing : Prop := ∀ P f (e : Fin P.tau) (gs : PK P → Prog (O P) (List K)) (Q n : Nat),
  (∀ pk, (gs pk).AtMost (S := O P) Call.counts n) →
  selProb f * ((scheme P).probOthers f (pgowGame (guessFirst Q gs)) - Q / 2 ^ 256) ≤
    (scheme P).advZk f sim 1 (testFirst e Q gs) ∧
  Budget (testFirst e Q gs) 1 (n + (P.tau * 2 ^ P.ell + 5 * Q)) ∧
  ∀ pk, (guessFirst Q gs pk).AtMost GuessQ.isGuess Q

/-- A call counts if and only if it is a call of the cipher under a key whose last bit is 0. -/
def BudgetCounts : Prop := ∀ P (q : Call) (n : Nat),
  let within := 1 ≤ n ∨ (∃ t x, q = .hash t x) ∨ ∃ k u, (q = .enc k u ∨ q = .dec k u) ∧ k.val.getLsbD 127
  (Budget (P := P) (fun _ _ => .query q fun _ => pure true) 0 n ↔ within) ∧
  ((ask (S := GuessSig P) (.fn q)).AtMost GuessQ.counts n ↔ within)

end Selection.Mqom
