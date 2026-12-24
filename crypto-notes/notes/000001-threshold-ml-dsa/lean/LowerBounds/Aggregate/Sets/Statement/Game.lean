import LowerBounds.Aggregate.Sets.Statement
/-! # The forger of `Late` plays an unforgeability game

In `Late` one tree holds the moves of all parties. Here the two sides are apart. The honest side is a machine that keeps a
state and answers requests. The corrupt side is a program that sees its own view, the answers of the two oracles and the
replies to its requests, and nothing else. It also carries all messages. The claims write the forger out as such a program,
with one more call, and show that it wins the usual game whenever the forger of `Late` wins. So the premise on the forger
follows from unforgeability with all parties outside the honest side corrupt.

Key generation stays one joint run, in which the forger acts as the corrupt side does. `Stock.lean` puts the signer of
ML-DSA-65 in the place of the honest side, and a win is then an existential forgery under chosen messages.

The protocol supplies the fields `View`, `joined` and `reads`. The game is the usual one only if `View` holds no secret of
the honest side, `joined` lists each message that it signed, and `reads` is the public verifier. `Stock.lean` meets all
three. The error carries `q ε`, so `ε` must lie far below `1 / q`, a loss of 64 bits at `q = 2^64`. The forger redirects
one classical call, and nothing here carries over to calls in superposition. -/
noncomputable section
namespace LowerBounds.Aggregate.Sets
open Classical Function Finset

/-- One move of the honest side: a program that calls the two oracles. -/
inductive Step (A D W C O : Type)
  | ret (o : O)
  | hash (x : D × W) (k : C → Step A D W C O)
  | digest (a : A) (k : D → Step A D W C O)

/-- The move, and then the run `f` on its result. The calls of the move are tagged honest. -/
def Step.andThen {A D W C O O' : Type} : Step A D W C O → (O → Run A D W C O') → Run A D W C O'
  | ret o, f => f o
  | hash x k, f => .hash true x fun c => (k c).andThen f
  | digest a k, f => .digest true a fun d => (k d).andThen f

/-- A program of the corrupt side. It calls the two oracles, and sends requests in `I` that the honest side answers in `J`. -/
inductive Side (A D W C I J O : Type)
  | ret (o : O)
  | hash (x : D × W) (k : C → Side A D W C I J O)
  | digest (a : A) (k : D → Side A D W C I J O)
  | send (i : I) (k : J → Side A D W C I J O)

namespace Side
variable {A D W C I J O O' Hs : Type}
/-- The joint run with an honest side in state `h`. It returns the program's result and the last state. -/
def play (honest : Hs → I → Step A D W C (J × Hs)) : Side A D W C I J O → Hs → Run A D W C (O × Hs)
  | ret o, h => .ret (o, h)
  | hash x k, h => .hash false x fun c => (k c).play honest h
  | digest a k, h => .digest false a fun d => (k d).play honest h
  | send i k, h => (honest h i).andThen fun r => (k r.1).play honest r.2
/-- At most `q` calls and `r` requests on each path. -/
def Within : Side A D W C I J O → ℕ → ℕ → Prop
  | ret _, _, _ => True
  | hash _ k, q, r => 0 < q ∧ ∀ c, (k c).Within (q - 1) r
  | digest _ k, q, r => 0 < q ∧ ∀ d, (k d).Within (q - 1) r
  | send _ k, q, r => 0 < r ∧ ∀ j, (k j).Within q (r - 1)
/-- The program with its calls at `x` answered by `y`, and `g` applied to its result. -/
def pin (x : D × W) (y : C) (g : O → O') : Side A D W C I J O → Side A D W C I J O'
  | ret o => ret (g o)
  | hash x' k => if x' = x then (k y).pin x y g else hash x' fun c => (k c).pin x y g
  | digest a k => digest a fun d => (k d).pin x y g
  | send i k => send i fun j => (k j).pin x y g
end Side

/-- **The forger, as a program.** It runs the corrupt side on `m` and logs each set with the digest that this side computes.
At challenge call number `t` it looks the digest up, and gives up if it finds none. If it finds a set `s`, it computes the
digest of `(s, m')`, calls `H` under it, and gives the answer here and at each repeat. It returns the output for `s` as a
signature on `m'`. -/
def forger {S M D W C I J O Sig : Type} (output : O → S → Option Sig) (m m' : M) :
    Side (S × M) D W C I J O → List (S × D) → ℕ → Side (S × M) D W C I J (Option (S × M × Sig))
  | .ret _, _, _ => .ret none
  | .send i k, log, t => .send i fun j => forger output m m' (k j) log t
  | .digest a k, log, t => .digest a fun d => forger output m m' (k d) (if a.2 = m then (a.1, d) :: log else log) t
  | .hash x k, log, t + 1 => .hash x fun c => forger output m m' (k c) log t
  | .hash x k, log, 0 => match log.find? fun p => p.2 = x.1 with
    | none => .ret none
    | some p => .digest (p.1, m') fun d => .hash (d, x.2) fun c =>
        (k c).pin x c fun o => (output o p.1).map fun σ => (p.1, m', σ)

/-- The honest side of a scheme, and its verifier. -/
structure Protocol (S M D W C : Type) where
  /-- All coins other than the two oracles. -/
  Ω : Type
  /-- The state of the honest side. -/
  Hs : Type
  /-- What the corrupt side holds after key generation: the public keys, and its own keys and coins. -/
  View : Type
  (I J Sig : Type)
  [finΩ : Fintype Ω] [neΩ : Nonempty Ω]
  before : Ω → Run (S × M) D W C (Hs × View)
  honest : Hs → I → Step (S × M) D W C (J × Hs)
  /-- The messages of all sessions in which the honest party took part. -/
  joined : Hs → List M
  /-- The ordinary verifier under the key of a set, as in `Combining`. -/
  reads : View → S → Sig → Option (W × C)

attribute [instance] Protocol.finΩ Protocol.neΩ

namespace Protocol
variable {S M D W C G F O : Type} (P : Protocol S M D W C)

/-- The scheme of `Late` for a corrupt side that runs `corrupt` in a session and combines by `output`. -/
def combining (corrupt : P.View → M → Side (S × M) D W C P.I P.J O) (output : O → S → Option P.Sig) :
    Combining S M D W C where
  Ω := P.Ω
  St := P.Hs × P.View
  Out := O × P.Hs
  Sig := P.Sig
  before := P.before
  session st m := (corrupt st.2 m).play P.honest st.1
  output o := output o.1
  joined o := P.joined o.2
  reads st := P.reads st.2

/-- **The game.** A forger `B` with coins `g` and `f` gets the corrupt side's view and talks to the honest side. It wins if it
returns a signature that verifies for some set on a message that the honest party never joined. -/
def Wins (B : P.View → G → F → Side (S × M) D W C P.I P.J (Option (S × M × P.Sig)))
    (z : Coins P.Ω (S × M) D W C G F) : Prop :=
  let st := (P.before z.ω).eval z.H z.μ
  let r := ((B st.2 z.g z.f).play P.honest st.1).eval z.H z.μ
  ∃ s m σ w, r.1 = some (s, m, σ) ∧ P.reads st.2 s σ = some (w, z.H (z.μ (s, m), w)) ∧ m ∉ P.joined r.2
end Protocol

/-- **The forger wins the game** on all coins on which the forger of `Late` wins. -/
def Tied : Prop :=
  ∀ {S M D W C G F O : Type} (P : Protocol S M D W C) (corrupt : P.View → M → Side (S × M) D W C P.I P.J O)
    (output : O → S → Option P.Sig) (msg : G → M) (pick : F → M) (t : ℕ) (z : Coins P.Ω (S × M) D W C G F),
    (P.combining corrupt output).Forges msg pick z t →
      P.Wins (fun v g f => forger output (msg g) (pick f) (corrupt v (msg g)) [] t) z

/-- **The forger is cheap.** It makes at most one call more than the corrupt side, and no more requests. -/
def Cheap : Prop :=
  ∀ {S M D W C I J O Sig : Type} (output : O → S → Option Sig) (m m' : M) (c : Side (S × M) D W C I J O) (t q r : ℕ),
    c.Within q r → (forger output m m' c [] t).Within (q + 1) r

/-- **The bound from unforgeability.** Let the limits on calls hold: these are the premises of `Late` at `ε = 1`, where the
one on the forger asks nothing. If each of the `q` forgers wins the game with probability at most `ε`, the conclusion of `Late`
holds. -/
def InGame : Prop :=
  ∀ {S M D W C G F O : Type} [Fintype S] [Fintype M] [Fintype D] [Fintype W] [Fintype C] [Fintype G] [Fintype F]
    [Nonempty D] [Nonempty C] [Nonempty G] [Nonempty F] (P : Protocol S M D W C)
    (corrupt : P.View → M → Side (S × M) D W C P.I P.J O) (output : O → S → Option P.Sig) (msg : G → M) (pick : F → M)
    (q₀ Q q n : ℕ) (ε : ℝ), Injective msg → Injective pick →
    let A := P.combining corrupt output
    A.Premises msg pick q₀ Q q n 1 →
    (∀ t < q, (Pr fun z : Coins P.Ω (S × M) D W C G F =>
      P.Wins (fun v g f => forger output (msg g) (pick f) (corrupt v (msg g)) [] t) z) ≤ ε) →
    (Pr fun z : Coins A.Ω (S × M) D W C G F => (∃ s w, A.Completed msg z s w ∧ ¬ A.Served msg z s w) ∨
      ((A.run msg z).calls z.H z.μ).countP (·.1) < #{s | ∃ w, A.Completed msg z s w}) ≤
    error q₀ Q q n (Fintype.card G) (Fintype.card F) (Fintype.card D) ε
end LowerBounds.Aggregate.Sets
