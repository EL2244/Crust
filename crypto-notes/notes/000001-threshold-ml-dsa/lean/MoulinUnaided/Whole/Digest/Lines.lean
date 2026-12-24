import MoulinUnaided.Whole.Digest.Layer
/-! # Several instances of the game with real nonces and digests
This module runs `n + 1` instances of one game side by side. Each instance keeps its own log and its own game below,
and all instances share the oracles. The coordinator names an instance with each protocol call. A direct oracle call
names no instance and is served by instance 0. Key generation starts in the instance that `route` assigns to its
committee. A batch or a resharing starts only if no other instance holds the name of its stored share. Otherwise the
start is refused. Nonces and digests are real. Beyond the protocol, the adversary also wins if two instances hold one
name (`Cross`) or if any instance is lost. The claims state three things. First, the network meets the conditions of
the key layer for each choice of codes. Second, the chance of a win is at most the chance of a hash collision, plus
`(n + 1) * nb ^ 2 / 2 ^ 512`, plus the sum over instances of the chance of a win in that instance against an adversary
that plays all other instances. Third, under stated limits on the protocol and the games below, that adversary makes
at most `3 m c` oracle calls for each message and sends at most `3 m` messages. -/
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines
open Classical Finset MoulinUnaided.Whole.Pairwise
open _root_.Common (ofCoins Two)
open _root_.Common (Game Layer Nothing onBelow)
variable {G : Setup} {It Pad Share Long P σ σ₀ I Q α κ : Type} {R : Q → Type} {n : ℕ}
  [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]

/-- A family of `n + 1` games that share one set of calls with replies `R` and one family of oracles with distributions
`ν`. Each game has its own state, initial state, handler of calls and final test. -/
structure Many (n : ℕ) {Q : Type} (R : Q → Type) (α : Type) where
  (σ : Fin (n + 1) → Type) (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z))
  (init : ∀ x, σ x)
  (host : ∀ x (y : Q), σ x → Prog (Empty ⊕ Z) (Two Nothing V) (R y × σ x))
  (last : ∀ x, α → σ x → Prog (Empty ⊕ Z) (Two Nothing V) Bool)
abbrev Many.at (Λ : Many n R α) (x : Fin (n + 1)) : Game Unit R α :=
  ⟨Λ.σ x, Λ.Z, Λ.V, Λ.ν, fun _ => pure ((), Λ.init x), Λ.host x, Λ.last x⟩
variable (B : Stack G It Pad Share Long σ₀ R)
/-- The fields of the stack `B` that read or change a state of type `σ`. A value of this type supplies them for the state
of one instance. -/
structure Reach (σ : Type) where
  (sealed : σ → Digest G → Party G → Party G → Dealt) (regate : Finset (Party G) → Pairs G (Pad × Share) → σ → B.Out × σ)
  (pads : σ → ℕ → List It → Option (Pairs G Long)) (repad : ℕ → List It → Party G → Pairs G Long → σ → B.Out × σ)
/-- The stack `B` with the fields of `S` in place of its state fields, so that it runs on the state type `σ`. -/
abbrev on (S : Reach B σ) : Stack G It Pad Share Long σ R :=
  { B with sealed := S.sealed, regate := S.regate, pads := S.pads, repad := S.repad }

variable (A : P → Codes G It Pad Share Long) (nb : ℕ) (route : ℕ → Fin (n + 1)) (Λ : Many n R α) (S : ∀ x, Reach B (Λ.σ x))
inductive Call (n : ℕ) (B : Stack G It Pad Share Long σ₀ R)
  | pass (x : Fin (n + 1)) (y : Turn G It B.Other) (off : Dealt) | book (x : Fin (n + 1)) | free (y : Q)
abbrev Call.Reply : Call n B → Type
  | .pass .. => (Option B.Out × Book G It) × Done (chained G It Pad Share Long) | .book _ => Book G It × View G It | .free y => Option (R y)
def Call.isOra : Call n B → Bool | .free y => B.free y | _ => false
/-- The log `b` holds the name `N`: the digest under `A p` of the chain of some name in `b` equals `N`. -/
def Holds (p : P) (b : Book G It) (N : Piece) : Prop := ∃ y ∈ b.names, (A p).digest (y.2.2.chain (A p) B) = N
/-- Two distinct instances hold the same name in their logs `b`. The game counts this as a win for the adversary. -/
def Cross (p : P) (b : Fin (n + 1) → Book G It) : Prop := ∃ x x' N, x ≠ x' ∧ Holds B A p (b x) N ∧ Holds B A p (b x') N
def Admits (p : P) (b : Fin (n + 1) → Book G It) (x : Fin (n + 1)) : Turn G It B.Other → Prop
  | .start _ t name => match t.kind with | .make ρ => route ρ = x | _ => ∀ x' ≠ x, ¬ Holds B A p (b x') name.1
  | _ => True
/-- Maps the number `k` of instance `x` to `k * (n + 1) + x`. Numbers from different instances therefore never coincide. -/
def wide (x : Fin (n + 1)) (k : ℕ) : ℕ := k * (n + 1) + x
/-- Applies `wide x` to the number of a final check in an outcome. Other outcomes are unchanged. -/
def widen {T : Kinds} (x : Fin (n + 1)) : Done T → Done T | .gated no => .gated (wide x no) | d => d
abbrev St (G : Setup) (It : Type) (Λ : Many n R α) := (x : Fin (n + 1)) → Book G It × Λ.σ x
def host {Q' : Type} {R' : Q' → Type} (serve : ∀ x (y : Q), Λ.σ x → Prog Q' R' (R y × Λ.σ x)) (p : P) :
    (y : Call n B) → St G It Λ → Prog Q' R' (y.Reply × St G It Λ) :=
  let line (x : Fin (n + 1)) (y : DigestLayer.Call B) (s : St G It Λ) : Prog Q' R' (y.Reply × St G It Λ) :=
    (fun r => (r.1.1, Function.update s x (r.1.2, r.2))) <$> (ofCoins (layer (A p) B nb y (s x).1)).serve (serve x) (s x).2
  fun | .pass x y off, s => if Admits B A route p (s · |>.1) x y then
          (fun r => ((r.1.1, widen x r.1.2), r.2)) <$> line x (.pass y off) s else pure (((none, (s x).1), .nothing), s)
      | .book x, s => line x .book s
      | .free y, s => line 0 (.free y) s
def start : St G It Λ := fun x => (.empty, Λ.init x)
abbrev atop (last : P → Fin (n + 1) × α → St G It Λ → Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) Bool) :
    Layer (P × Unit) (Call.Reply (n := n) B) (Fin (n + 1) × α) P Nothing Bool where
  σ := P × St G It Λ
  Z := Λ.Z
  V := Λ.V
  ν := Λ.ν
  first p := pure ((p, ()), p, start Λ)
  host y s := (fun r => (r.1, s.1, r.2)) <$> host B A nb route Λ Λ.host s.1 y s.2
  last a s := last s.1 a s.2
abbrev game := atop B A nb route Λ fun p a s =>
  (· || decide (Cross B A p (s · |>.1) ∨ ∃ x, (s x).1.Lost (A p) B)) <$> Λ.last a.1 a.2 (s a.1).2

/-- The task `t` of instance `x`, with the number of its stored share spread by `wide x`. Tasks of key generation are
unchanged. -/
def apart (x : Fin (n + 1)) (t : Moulin.Engine.Task G) : Moulin.Engine.Task G := ⟨match t.kind with
  | .make ρ => .make ρ | .batch U home no K => .batch U home (wide x no) K | .hand U home no ρ => .hand U home (wide x no) ρ⟩
abbrev net : Net G (chained G It Pad Share Long) (P × Unit) (Call.Reply (n := n) B) where
  Q := Fin (n + 1) × Turn G It B.Other
  μ := P
  R _ := Option B.Out × Book G It
  free := Call.isOra B
  notes i := i.1
  ring no := wide (.ofNat (n + 1) no) (B.ring (no / (n + 1)))
  aim y p := (fun z : Book G It × View G It => (z.1.aim (A p) B z.2 y.2).map fun a =>
    ⟨wide y.1 a.run, a.seat, apart y.1 a.task, a.step⟩) <$> Coin.call (Call.book y.1)
  go y off p := (·, p) <$> Coin.call (Call.pass y.1 y.2 off)
def sight : Sight (net (n := n) B A) (P × St G It Λ) :=
  let one (p : P) (x : Fin (n + 1)) := DigestLayer.sight (I := Unit) (A p) (on B (S x))
  { logged := fun z i e d y => ∃ x, (one z.2.1 x).logged ((), z.2.2 x) i e d y
    sealed := fun z d i j => ∑ x, (one z.1 x).sealed (z.2 x) d i j
    refit := fun y t k π r => let o := (one r.2.1 y.1).refit y.2 t k π (r.1, r.2.2 y.1); (o.1, r.2.1, Function.update r.2.2 y.1 o.2) }

def Shares (ask : (z : Λ.Z) → Prog Q R (Λ.V z)) : Prop := ∃ Inv : ∀ x, Λ.σ x → Prop, (∀ x, Inv x (Λ.init x)) ∧
  (∀ x q s, Inv x s → Leaves (Inv x ·.2) (Λ.host x q s)) ∧
  (∀ x z s, Inv x s → (ask z).serve (Λ.host x) s = (·, s) <$> call (Sum.inr z)) ∧
  ∀ q, B.free q → ∃ f, ∀ x s, Inv x s → Λ.host x q s = (·, s) <$> f

end MoulinUnaided.Whole.DigestLayer.Lines
