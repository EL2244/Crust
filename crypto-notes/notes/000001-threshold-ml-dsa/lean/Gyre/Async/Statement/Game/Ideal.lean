import Gyre.Async.Statement.Circuit.Signing
import Gyre.Async.Statement.Game.Values
/-! # An ideal for many keys: blank outputs, commitments and the signing circuit for each key

The simulator in `Gyre.Async.Statement.Game.Simulator` calls this ideal. The number κ of a key's key generation names
the key. The ideal draws the values s1, s2 and ω of a blank output the first time any call reads them. It opens ω and
t. It commits to x plus l times a chunk of these values, for any x and l that the caller names. It runs the attempts
of the signing circuit (`Gyre.Async.Statement.Circuit.Signing`) under each key. The ideal may pass one key on to an
outer game, which then holds that key's s1. The programs call the FIPS 204 hash. Each claim reads their probabilities
with a fixed function H in place of this hash. ExpandA is a fixed function `Ex`. -/
open Gyre.Async.Circuit Common Common.Coin
noncomputable section
namespace Gyre.Async.Game
open Gyre.Async.Arith Gyre.Async.Base Classical
variable {Q α : Type} {R : Q → Type}
/-- A string of 32 bytes, each a value below 256. -/
abbrev Rho := Fin 32 → Fin 256
/-- A vector of 12 elements of `Fq`. -/
abbrev Omega := Fin 12 → Fq
/-- The public functions: the draws behind B1 and B2, the hash on ω that gives rho, and ExpandA. The adversary gets each
of them in full. -/
abbrev Public := Com × (Omega → Rho) × (Rho → Arith.Mat)
/-- The key of ω and t. Its rho is the first 32 bytes of the hash on ω alone, and its matrix A is ExpandA(rho). -/
def Public.key (u : Public) (ω : Omega) (t : Vec 6 Fq) : Key := ⟨u.2.1 ω, u.2.2 (u.2.1 ω), t⟩
/-- The values s1, s2 and ω of a blank output. -/
structure Blank where (s1 : Vec 5 Fq) (s2 : Vec 6 Fq) (ω : Omega)
/-- Chunk `c` of the values s1, s2 and ω, in that order, as bytes A4 fixes it. Chunk u, counting from 0, holds the values
from position 1,280u on. Its entries past the last value are 0. -/
def Blank.chunk (b : Blank) (c : ℕ) : Vec 5 Fq := fun i =>
  (List.ofFn b.s1 ++ List.ofFn b.s2 ++ List.ofFn b.ω).getD (1280 * c + i) 0
/-- A call to the ideal. -/
inductive Ask
  /-- A call of the FIPS 204 hash on `x`. -/
  | hash (x : Bytes)
  /-- Opens ω of key κ. -/
  | omega (κ : ℕ)
  /-- Asks for t of key κ. -/
  | tee (κ : ℕ)
  /-- Asks for a commitment to `x` plus `l` times chunk `c` of key κ's values. -/
  | commit (κ c : ℕ) (l : Fq) (x : Vec 5 Fq)
  /-- A step of the signing circuit on attempt `i` of key κ. -/
  | step (κ i : ℕ)
  /-- Gives the message `m` to the signing circuit on attempt `i` of key κ. -/
  | message (κ i : ℕ) (m : Bytes)
/-- The type of the answer to each call. A `hash` call returns an output of the hash, and an `omega` call returns ω. A
`tee` or `commit` call returns a vector in `Vec 6 Fq`. A `step` or `message` call returns a list of field elements. -/
abbrev Ask.Reply : Ask → Type
  | hash _ => Common.Out | omega _ => Omega | tee _ | commit .. => Vec 6 Fq | _ => List Fq
/-- The state of the ideal. -/
structure Many where
  /-- The values drawn so far for each key. -/
  (blank : ℕ → Option Blank)
  /-- The keys, in the order in which their ω opened. -/
  (order : List ℕ)
  /-- The number of commitments made so far. -/
  (count : ℕ)
  /-- The state of the signing circuit of each key, with its attempts and messages. -/
  (st : ℕ → St)
/-- The initial state. No values are drawn, no key is opened and no commitment is made. Each key has an initial circuit
state. -/
def Many.init : Many := ⟨fun _ => none, [], 0, fun _ => ⟨fun _ => pure none, [], fun _ => none⟩⟩
/-- How the ideal makes commitment number k. `none` gives a uniform vector. `some p` gives a sample of `p` with the
committed value added to its entries from index 256 on. -/
abbrev Mix := ℕ → Option (Coin.P (Vec 6 Fq))
variable (out : (x : Call) → Coin.Prog Q R x.Reply) (u : Public) (mix : Mix) (outer : Option (ℕ × Omega × Vec 6 Fq))
/-- Runs a program and sends each of its calls of the FIPS 204 hash out as a `hash` call. -/
def lift (p : Coin.P α) : Coin.Prog Q R α := Prod.fst <$> p.serve (fun x _ => (·, ()) <$> out (.hash x)) ()
/-- Key κ's values, drawn at the first read and stored after that. s1 and s2 are uniform on [-4, 4], and ω is uniform. -/
def Many.get (g : Many) (κ : ℕ) : Coin.P (Blank × Many) := match g.blank κ with
  | some b => pure (b, g)
  | none => do
    let b : Blank := ⟨← box 5 (-4) 8, ← box 6 (-4) 8, ← Coin.unif Omega⟩
    pure (b, { g with blank := Function.update g.blank κ b })
/-- ω and t of the outer key, if κ is the key whose ω opened at the place that `outer` names, and `none` otherwise. -/
def Many.passed (g : Many) (κ : ℕ) : Option (Omega × Vec 6 Fq) :=
  (outer.filter fun o => g.order[o.1]? = some κ).map (·.2)
/-- Key κ's values once its ω has opened, and `none` before that. -/
def Many.known (g : Many) (κ : ℕ) : Option Blank := if κ ∈ g.order then g.blank κ else none
/-- The key of the values `b`: its ω gives rho and A, and t is A s1 + s2. -/
def Blank.key (b : Blank) : Key := u.key b.ω ((u.key b.ω 0).A.app b.s1 + b.s2)
/-- The ideal's answer to a call, with its new state. A `hash` call goes out. A `commit` call raises the count and makes
the commitment as `mix` says. An `omega` call records the key's place in the order. For the passed key it returns the
outer ω. For any other key it draws the values and sets up the key's signing circuit. A `step` or `message` call on
the passed key goes out to the outer game. A `message` call on a key whose ω has not opened returns the empty list. On
an opened key, the circuit finishes with the first 64 bytes of the hash of the encoded public key. -/
def many : (x : Ask) → Many → Coin.Prog Q R (x.Reply × Many)
  | .hash x, g => (·, g) <$> out (.hash x)
  | .commit κ c l x, g => let g := { g with count := g.count + 1 }
    match mix (g.count - 1) with
    | none => (·, g) <$> Coin.unif (Vec 6 Fq)
    | some p => lift out do
      let y ← p; let (b, g) ← g.get κ
      pure (fun i => y i + if 256 ≤ i.1 then nth (x + l • b.chunk c) (i - 256) else 0, g)
  | .omega κ, g => let new := κ ∉ g.order; let g := if new then { g with order := g.order ++ [κ] } else g
    match g.passed outer κ with
    | some o => pure (o.1, g)
    | none => lift out do
      let (b, g) ← g.get κ
      pure (b.ω, if new then { g with st := Function.update g.st κ ⟨fun _ => prepare (b.key u).A, [], fun _ => none⟩ } else g)
  | .tee κ, g => pure (((g.passed outer κ).map (·.2)).getD (((g.known κ).map fun b => (b.key u).t).getD 0), g)
  | .step κ i, g => if (g.passed outer κ).isSome then (·, g) <$> out (.step i) else lift out do
      let (v, s) ← (g.st κ).step i; pure (v, { g with st := Function.update g.st κ s })
  | .message κ i m, g => if (g.passed outer κ).isSome then (·, g) <$> out (.message i m) else
      (g.known κ).elim (pure ([], g)) fun b => lift out do
        let k := b.key u; let tr := take 64 (← Coin.call (pkEncode k.rho k.t))
        let (v, s) ← Arith.respond tr (fun s r mu => pure (finish k.A k.t b.s1 r mu, s)) (.message i m) (g.st κ)
        pure (v, { g with st := Function.update g.st κ s })
/-- A program that calls this ideal, given the public functions, and outputs a forgery. -/
abbrev User := Public → Coin.Prog Ask Ask.Reply Forgery
/-- A test at the end of a game. It reads the FIPS 204 hash, each key with the messages given under it, and the
adversary's output. -/
abbrev Test := (Bytes → Coin.P Common.Out) → List (Key × List Bytes) → Forgery → Coin.P Bool
/-- The test for a forgery. It passes when Verify accepts the output under some key, with at most 55 hints, on a message
that was not given under that key. -/
def forged : Test := fun H ks f =>
  ks.foldr (init := pure false) fun y rest => do
    pure ((← Arith.verify H y.1.rho y.1.A y.1.t f) && decide (hints f.h ≤ 55) && decide (f.msg ∉ y.2) || (← rest))
variable (Ex : Rho → Arith.Mat)
/-- The game against this ideal with no outer key, for the draws B. The hash on ω is uniform. At the end the test reads
each key whose ω opened, with the messages given under it, and the output. -/
def world (𝒮 : User) (test : Test) (B : Com) : Coin.P Bool := do
  let u : Public := (B, ← Coin.unif _, Ex)
  let (f, g) ← (𝒮 u).serve (many (fun x => match x with | .hash x => Coin.call x | .step _ | .message .. => pure []) u mix none) .init
  test Coin.call (g.order.filterMap fun κ => (g.blank κ).map fun b => (b.key u, (g.st κ).msgs)) f
/-- The adversary of the outer game that passes on the key whose ω opens at place `i`. It draws B, the hash on ω and that
ω, and sets the hash on that ω to rho. The ideal makes each commitment uniform. The adversary reads no opening of key
generation. -/
def routed (𝒮 : User) (i : ℕ) : Attacker := fun rho _ t _ => do
  let B ← Coin.unif Com; let h ← Coin.unif (Omega → Rho); let ω ← Coin.unif Omega
  let u : Public := (B, Function.update h ω rho, Ex)
  Prod.fst <$> (𝒮 u).serve (many Coin.call u (fun _ => none) (some (i, ω, t))) .init
/-- The commitment of the specification on a fresh opening r of 3,584 uniform bits: B applied to r. -/
def opened (B : Com) : Coin.P (Vec 6 Fq) := (fun r => B.app (bits r)) <$> Coin.unif (Vec 14 Bool)
/-- The reduction to `hides` at commitment number `j`. Commitments before `j` are uniform, and the sample `y` stands for B
r at `j`. Later commitments are fresh commitments `opened B`. -/
def toHide (𝒮 : User) (test : Test) (j : ℕ) (B : Com) (y : Vec 6 Fq) : Coin.P Bool :=
  world (fun k => if k < j then none else some (if k = j then pure y else opened B)) Ex 𝒮 test B
/-- The advantage of `D` against MLWE for [B1; B2] with binary r, when the FIPS 204 hash is `H`. It is the probability of
`D` on a commitment minus its probability on a uniform vector. It keeps its sign. -/
def hides (H : Bytes → Common.Out) (D : Com → Vec 6 Fq → Coin.P Bool) : ℝ :=
  PrH H (do let B ← Coin.unif Com; D B (← opened B)) - PrH H (do D (← Coin.unif Com) (← Coin.unif (Vec 6 Fq)))
end Gyre.Async.Game
