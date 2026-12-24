import Gyre.Async.Statement.Game.Calls
/-! # Runs in stages, with all probabilities drawn ahead

Once the tables and tapes are fixed, the game and the simulator against the ideal functionality become plain
functions. This module defines how an adversary that draws no coins runs in stages. Each stage makes one call: a
handler answers the program's next query from its state. The module defines configurations, the single step, the
configuration after `n` steps, the next query, and the predicate for a program without coins. -/
open Gyre.Async.Arith Common Common.Coin
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {α β σ Qu : Type} {Re : Qu → Type}

/-- A configuration of a run. It holds the rest of the program, `prog`, and the state, `st`, of the side that answers its
queries. -/
structure Cfg (Qu : Type) (Re : Qu → Type) (α σ : Type) where
  /-- The part of the program that still has to run. -/
  (prog : Coin.Prog Qu Re α)
  /-- The current state of the side that answers the program's queries. -/
  (st : σ)
/-- One step of a run. If the program asks query `x`, the handler `h` answers `x` from the current state and returns a new
state. The program then continues on that answer. A program that has returned or that draws a coin stays unchanged. -/
def Cfg.next (h : (x : Qu) → σ → Re x × σ) (g : Cfg Qu Re α σ) : Cfg Qu Re α σ :=
  match g.prog with
  | .ask x k => ⟨k (h x g.st).1, (h x g.st).2⟩
  | _ => g
/-- The configuration after `n` steps of `Cfg.next` with handler `h`, starting from program `p` and state `s`. -/
def stage (h : (x : Qu) → σ → Re x × σ) (p : Coin.Prog Qu Re α) (s : σ) (n : ℕ) : Cfg Qu Re α σ := (Cfg.next h)^[n] ⟨p, s⟩
/-- The query that the program asks next. It is `none` if the program has returned or draws a coin. -/
def Cfg.head (g : Cfg Qu Re α σ) : Option Qu := match g.prog with | .ask x _ => some x | _ => none
/-- The program draws no coin: every branch reaches a return through queries alone. -/
def Plain : Coin.Prog Qu Re α → Prop | .ret _ => True | .coin .. => False | .ask _ k => ∀ r, Plain (k r)
def Resolves : Coin.Prog Qu Re α → Coin.Prog Qu Re α → Prop
  | .ret a, p' => p' = .ret a
  | .coin _ k, p' => ∃ i, Resolves (k i) p'
  | .ask x k, p' => ∃ k', p' = .ask x k' ∧ ∀ r, Resolves (k r) (k' r)
def evalQ (h : (x : Qu) → σ → Re x × σ) (d : β) : Coin.Prog Qu Re β → σ → β × σ
  | .ret b, s => (b, s)
  | .coin .., s => (d, s)
  | .ask x k, s => evalQ h d (k (h x s).1) (h x s).2

def nextOn (H : Bytes → Common.Out) (sup : ℕ → Fq) : Arith.Circ Fq α → ℕ → List Fq × Arith.Circ Fq α × ℕ
  | .ret a, u => ([], .ret a, u)
  | .coin _ k, u => nextOn H sup (k 0) u
  | .ask (.fresh n) k, u => nextOn H sup (k fun i => sup (u + i)) (u + n)
  | .ask (.hash x) k, u => nextOn H sup (k (H x)) u
  | .ask (.reveal _ v) k, u => (List.ofFn v, k v, u)
  | .ask (.multiply _ x y l) k, u => (List.ofFn (x * y - l), k (x * y - l), u)
def stepsOn (H : Bytes → Common.Out) (sup : ℕ → Fq) : ℕ → Arith.Circ Fq α × ℕ → List (List Fq) × Arith.Circ Fq α × ℕ
  | 0, g => ([], g)
  | n + 1, g => let r := nextOn H sup g.1 g.2; let z := stepsOn H sup n r.2; (r.1 :: z.1, z.2)
structure ISt where (attempts : ℕ → Attempt × ℕ) (msgs : List Bytes)
def muOf (H : Bytes → Common.Out) (k : Key) (m : Bytes) : Bytes := take 64 (H (take 64 (H (pkEncode k.rho k.t)) ++ m))

variable {L : Type} [Field L] [Algebra Fq L]

def Call.blank : (x : Call (V L)) → x.Reply | .hash _ => 0 | .guess .. => false | .fips _ => 0 | .act _ => none

def DealtBy (σ : State ℕ (V L)) (s : Sid ℕ (V L)) (i : ℕ) (keys : List (List (V L))) (H : Header ℕ (V L)) : Prop :=
  ∃ x ∈ σ.procs, (∃ sh, .joined s i sh ∈ x.mem) ∧ .dealt s keys H ∈ x.mem
def Call.aim : Call (V L) → Option (Sid ℕ (V L) × ℕ × ℕ × ℕ)
  | .hash (.stream s b i l ..) | .guess s b i l .. => some (s, b, i, l)
  | _ => none

def hid (τ : Place (V L) → V L) (s : Sid ℕ (V L)) (b i l : ℕ) : V L :=
  (Ctx.keyOf (keys τ s b i) l).headD 0 + diag (τ (.offset s b i l) 0)

def tried (σ : State ℕ (V L)) : List (Sid ℕ (V L) × ℕ) :=
  (σ.procs.flatMap (·.mem.filterMap fun | .used s (.w r) .. => some (s, r) | _ => none)).dedup
def Below (σ σ' : State ℕ (V L)) : Prop :=
  ∀ (n : ℕ) x, σ.procs[n]? = some x → ∃ x', σ'.procs[n]? = some x' ∧ x'.party = x.party ∧ ∀ y ∈ x.mem, y ∈ x'.mem
end Gyre.Async.Base
