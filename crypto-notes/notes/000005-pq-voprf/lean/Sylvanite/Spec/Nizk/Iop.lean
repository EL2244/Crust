import Sylvanite.Spec.Oracle
import Sylvanite.Spec.Merkle
/-!
The non-interactive proof system, for any public-coin oracle proof with one commitment.

The prover commits to `2^logN` leaves with a Merkle tree, answers `n` challenges, grinds a nonce
and opens the leaves at the positions that the nonce selects. The functions are written for any
monad: `Id` is what the code computes, `Comp` is the random-oracle game.
-/
namespace Sylvanite.Nizk

/-- Inputs of the hash calls that return a digest. -/
inductive HQ (St Msg Leaf D : Type)
  | init (st : St)
  | root (h₀ rt : D)
  | absorb (i : ℕ) (h : D) (m : Msg)
  | leaf (i : ℕ) (v : Leaf)
  | node (i : ℕ) (a b : D)

/-- Inputs of the challenge streams. One query stands for all blocks of all streams of one seed
(for `query`: of one seed and nonce). -/
inductive XQ (D : Type)
  | chal (i : ℕ) (h : D)
  | query (h : D) (nonce : ℕ)

/-- The two kinds of oracle call. `X` is the type of raw challenge streams. -/
structure Oracle (m : Type → Type*) (St Msg Leaf D X : Type) where
  hash : HQ St Msg Leaf D → m D
  xof : XQ D → m X

/-- An oracle proof. Lists hold the messages and raw challenges so far, oldest first. -/
structure Iop (St Wit Coins Msg Part Leaf X : Type) where
  logN : ℕ
  /-- Number of challenge-message rounds after the commitment. -/
  n : ℕ
  /-- The prover tries the nonces below this bound. -/
  maxNonce : ℕ
  /-- The committed leaf at a position below `2^logN`. -/
  leaf : St → Wit → Coins → ℕ → Leaf
  /-- The prover's message after the challenges `xs`. -/
  msg : St → Wit → Coins → List X → Msg
  /-- Public test after each round, on lists of equal length. The prover restarts and the
  verifier rejects when it fails. -/
  ok : St → List Msg → List X → Bool
  /-- The part of an opened leaf that is sent. -/
  part : Leaf → Part
  /-- The verifier's reconstruction of an opened leaf. -/
  derive : St → List Msg → List X → ℕ → Part → Leaf
  /-- The verifier's last algebraic test. -/
  final : St → List Msg → List X → Bool
  grind : X → Bool
  /-- The opened positions, ascending; `none` if the capped sampler fails. -/
  pos : X → Option (List ℕ)

structure Proof (Msg Part D : Type) where
  rt : D
  msgs : List Msg
  nonce : ℕ
  parts : List Part
  sibs : List D

variable {St Wit Coins Msg Part Leaf X D : Type} {m : Type → Type*} [Monad m]

namespace Iop
variable (P : Iop St Wit Coins Msg Part Leaf X) (O : Oracle m St Msg Leaf D X)

/-- The verifier's tests on messages and challenges: `ok` after each round, and `final`. -/
def check (st : St) (ms : List Msg) (xs : List X) : Bool :=
  (List.range P.n).all (fun i => P.ok st (ms.take (i + 1)) (xs.take (i + 1))) && P.final st ms xs

/-- Digests of the leaves; leaf `x` is hashed with its heap index `2^logN + x`. -/
def hashLeaves (f : ℕ → Leaf) : m (List D) :=
  (List.range (2 ^ P.logN)).mapM fun x => O.hash (.leaf (2 ^ P.logN + x) (f x))

/-- The prover's remaining rounds from chain value `h`. -/
def rounds (st : St) (w : Wit) (c : Coins) :
    ℕ → D → List Msg → List X → m (Option (D × List Msg × List X))
  | 0, h, ms, xs => pure (some (h, ms, xs))
  | r + 1, h, ms, xs => do
    let x ← O.xof (.chal xs.length h)
    let mi := P.msg st w c (xs ++ [x])
    if P.ok st (ms ++ [mi]) (xs ++ [x]) then
      let h' ← O.hash (.absorb xs.length h mi)
      rounds st w c r h' (ms ++ [mi]) (xs ++ [x])
    else pure none

/-- The least nonce in `[s, s + r)` whose stream passes the grinding test. -/
def findNonce (h : D) : ℕ → ℕ → m (Option (ℕ × X))
  | 0, _ => pure none
  | r + 1, s => do
    let x ← O.xof (.query h s)
    if P.grind x then pure (some (s, x)) else findNonce h r (s + 1)

/-- The prover; `none` means restart. -/
def prove [Inhabited D] (st : St) (w : Wit) (c : Coins) : m (Option (Proof Msg Part D)) := do
  let h₀ ← O.hash (.init st)
  let ds ← P.hashLeaves O (P.leaf st w c)
  let t ← Merkle.build (fun i a b => O.hash (.node i a b)) P.logN (fun x => ds.getD x default)
  let h₁ ← O.hash (.root h₀ (t 1))
  match ← P.rounds O st w c P.n h₁ [] [] with
  | none => pure none
  | some (h, ms, _) =>
    match ← P.findNonce O h P.maxNonce 0 with
    | none => pure none
    | some (nonce, x) =>
      match P.pos x with
      | none => pure none
      | some S => pure (some
          { rt := t 1, msgs := ms, nonce := nonce
            parts := S.map fun i => P.part (P.leaf st w c i)
            sibs := Merkle.siblings P.logN t S })

/-- The verifier's replay of the rounds: the last chain value and the challenges. -/
def replay (O : Oracle m St Msg Leaf D X) : D → List X → List Msg → m (D × List X)
  | h, xs, [] => pure (h, xs)
  | h, xs, mi :: ms => do
    let x ← O.xof (.chal xs.length h)
    let h' ← O.hash (.absorb xs.length h mi)
    replay O h' (xs ++ [x]) ms

/-- The verifier. -/
def verify [DecidableEq D] (st : St) (π : Proof Msg Part D) : m Bool := do
  let h₀ ← O.hash (.init st)
  let h₁ ← O.hash (.root h₀ π.rt)
  let hx ← replay O h₁ [] π.msgs
  let x ← O.xof (.query hx.1 π.nonce)
  match P.pos x with
  | none => pure false
  | some S =>
    let opened ← (S.zip π.parts).mapM fun ip => do
      let d ← O.hash (.leaf (2 ^ P.logN + ip.1) (P.derive st π.msgs hx.2 ip.1 ip.2))
      pure (ip.1, d)
    let r ← Merkle.root (fun i a b => O.hash (.node i a b)) P.logN opened π.sibs
    pure (decide (π.msgs.length = P.n) && decide (π.parts.length = S.length) && P.grind x &&
      decide (r = some π.rt) && P.check st π.msgs hx.2)

end Iop

/-- The proof system's queries to the random oracle. -/
abbrev Q (St Msg Leaf D : Type) := HQ St Msg Leaf D ⊕ XQ D

/-- Answers: a digest or a raw challenge. -/
abbrev Ans (St Msg Leaf D X : Type) : Q St Msg Leaf D → Type :=
  SumR (fun _ => D) (fun _ => X)

/-- The oracle of the random-oracle game. -/
def romOracle : Oracle (Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X)) St Msg Leaf D X where
  hash q := Comp.ask (R := Ans St Msg Leaf D X) (.inl q)
  xof q := Comp.ask (R := Ans St Msg Leaf D X) (.inr q)

end Sylvanite.Nizk
