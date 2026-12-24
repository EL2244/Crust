import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic

/-! One-round PPSS relative to a random oracle, and the game with one online attempt. -/

open scoped BigOperators Classical

namespace OneRound

/-- The probability of an event on a finite type with the uniform law. -/
noncomputable def Pr {Ω : Type} [Fintype Ω] (p : Ω → Prop) : ℝ :=
  𝔼 ω, if p ω then 1 else 0

variable {X : Type}

/-- A deterministic algorithm with an oracle that has a value in `Y x` at each point `x`. -/
inductive Alg (Y : X → Type) (α : Type) : Type
  | ret (a : α)
  | ask (x : X) (next : Y x → Alg Y α)

variable {Y : X → Type}

def Alg.run {α : Type} (O : ∀ x, Y x) : Alg Y α → α
  | .ret a => a
  | .ask x next => (next (O x)).run O

/-- At most `n` queries, whatever the answers are. -/
def Alg.Queries {α : Type} : Alg Y α → ℕ → Prop
  | .ret _, _ => True
  | .ask _ _, 0 => False
  | .ask _ next, n + 1 => ∀ y, (next y).Queries n

/-- A one-round PPSS, for the recovery with one fixed set of servers. Each party draws its own coins. -/
structure Protocol (Y : X → Type) (Server D K : Type) where
  (Pub State Msg Reply Mem Coins : Type)
  [finite : Fintype Coins]
  [nonempty : Nonempty Coins]
  setup : D → Coins → Alg Y (K × Pub × (Server → State))
  first : D → Pub → Coins → Alg Y ((Server → Msg) × Mem)
  serve : Server → State → Msg → Coins → Alg Y Reply
  finish : Mem → (Server → Reply) → Alg Y (Option K)

attribute [instance] Protocol.finite Protocol.nonempty

variable {Server D K : Type} [Fintype Server] (P : Protocol Y Server D K)

/-- The set-up, the client and the servers make at most `q` queries together, on any inputs. -/
def Protocol.Queries (q : ℕ) : Prop :=
  ∃ (a b c : ℕ) (s : Server → ℕ), a + b + c + ∑ k, s k ≤ q ∧
    (∀ pw r, (P.setup pw r).Queries a) ∧ (∀ pw pub r, (P.first pw pub r).Queries b) ∧
    (∀ mem replies, (P.finish mem replies).Queries c) ∧ ∀ k st m r, (P.serve k st m r).Queries (s k)

/-- The oracle, and the coins of the set-up, of the honest client and of the servers. -/
abbrev Protocol.World := (∀ x, Y x) × P.Coins × P.Coins × (Server → P.Coins)

/-- The first recovery after set-up, on the right password and with honest servers, returns the key. -/
def Protocol.Recovers (pw : D) : P.World → Prop
  | (O, rs, rc, r) =>
    let (key, pub, st) := (P.setup pw rs).run O
    let (m, mem) := (P.first pw pub rc).run O
    (P.finish mem fun k => (P.serve k (st k) (m k) (r k)).run O).run O = some key

/-- An adversary that corrupts the servers in `M`. It gets the challenge key, the public string, the states of `M`
and the messages of one honest client to `M`, whose other messages it drops. It sends one message to each honest
server and outputs a bit. -/
structure Protocol.Adversary (M : Finset Server) where
  Mem : Type
  send : K → P.Pub → (M → P.State) → (M → P.Msg) → Alg Y ((↥Mᶜ → P.Msg) × Mem)
  guess : Mem → (↥Mᶜ → P.Reply) → Alg Y Bool

variable {P} {M : Finset Server} (A : P.Adversary M)

def Protocol.Adversary.Queries (n : ℕ) : Prop :=
  ∃ a b, a + b ≤ n ∧ (∀ key pub st m, (A.send key pub st m).Queries a) ∧ ∀ mem replies, (A.guess mem replies).Queries b

/-- The number of honest recoveries that the adversary uses: none if it ignores the messages of the honest client. -/
noncomputable def Protocol.Adversary.recoveries : ℕ :=
  if ∀ key pub st m m', A.send key pub st m = A.send key pub st m' then 0 else 1

/-- The adversary outputs 1. The challenge is the key of the set-up if `real`, and an independent key if not. -/
def Protocol.Adversary.Accepts (real : Bool) : D × K × P.World → Prop
  | (pw, random, O, rs, rc, r) =>
    let (key, pub, st) := (P.setup pw rs).run O
    let (m, _) := (P.first pw pub rc).run O
    let (m', mem) := (A.send (if real then key else random) pub (fun k => st k) fun k => m k).run O
    (A.guess mem fun k => (P.serve k (st k) (m' k) (r k)).run O).run O = true

noncomputable def Protocol.Adversary.advantage [Fintype X] [∀ x, Fintype (Y x)] [Fintype D] [Fintype K] : ℝ :=
  |Pr (A.Accepts true) - Pr (A.Accepts false)|

end OneRound
