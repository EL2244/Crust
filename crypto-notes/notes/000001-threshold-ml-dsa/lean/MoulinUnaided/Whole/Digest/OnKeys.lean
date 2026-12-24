import MoulinUnaided.Whole.Digest.Handed
/-! # A game over all places of the first honest party, with a named parameter of the codes

This module defines a game that runs, for every place `x`, the part of the proof for keys whose first honest party i_0
stands at place `x`. The caller may also name one parameter of type `P`, in use the list of public keys, and the first name stays. Before it is
named, only oracle calls run. Every other call is refused and gets a fixed reply. A refused call that ends the part at
place `x` gets the reply `Λ.init x`. The whole game uses this module with one part, the flat game, which serves the keys of all places. The game makes no claim
about corruption or leakage chosen adaptively over time. -/
open _root_.Common Moulin.Engine MoulinUnaided.Whole.DigestLayer.Handed MoulinUnaided.Whole.DigestLayer.Seeded
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.OnKeys
open Classical Finset MoulinUnaided.Whole.Pairwise
open _root_.Common (Two)
open MoulinUnaided.Whole.DigestLayer.Lines (Many Shares)
open _root_.Common (Game Layer Nothing onBelow)
variable {G : Setup} {It Pad Share Long P σ₀ Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {n : ℕ}
  [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]
variable (B : Stack G It Pad Share Long σ₀ R) (A : P → Codes G It Pad Share Long) (Y : Seeded.Says G It) (nb : ℕ)
  (route : ℕ → ℕ → Option (Fin (n + 1))) (Λ : Many n R α) (p₀ : P)

/-- The type of replies. A call of the parts gets its usual reply, and the call that names a parameter of type `P` gets the
unit reply. -/
abbrev Reply (P : Type) : Handed.Call B Λ ⊕ P → Type := Two (Handed.Call.Reply B Λ) fun _ => Unit
def isOra : Handed.Call B Λ ⊕ P → Bool := Sum.elim (Handed.Call.isOra B Λ) fun _ => false
/-- The reply to a refused call. A call that ends the part at place `x` gets the fixed value `Λ.init x`, a free call gets
`none`, and every other call gets an empty reply. -/
def idle : (y : Handed.Call B Λ) → y.Reply
  | .pass .. => ((none, .empty, fun _ => []), .nothing) | .book _ => ((.empty, fun _ => []), ⟨[], fun _ _ => [], []⟩)
  | .free _ => none | .drop x => Λ.init x
/-- One step of the game, where `serve` answers the calls at each place. The first named parameter stays, and a later name
changes nothing. Before a parameter is named, an oracle call runs with the default parameter `p₀`, and every other call is
refused with the reply `idle`. -/
def host (serve : ∀ x (y : Q), Λ.σ x → Prog Q' R' (R y × Λ.σ x)) :
    (y : Handed.Call B Λ ⊕ P) → Option P × All G It Λ → Prog Q' R' (Reply B Λ P y × Option P × All G It Λ)
  | .inl y, s => if s.1.isSome ∨ y.isOra then (fun r => (r.1, s.1, r.2)) <$> Handed.host B A Y nb route Λ serve (s.1.getD p₀) y s.2
      else pure (idle B Λ y, s)
  | .inr p, s => pure ((), s.1.or (some p), s.2)
/-- The game over all places. It starts with no named parameter and with each place `x` in the state `Λ.init x`. Its steps are
those of `host`, and `last` ends the game with the named parameter (or `p₀`), the output and the state. -/
abbrev atop (last : P → α → All G It Λ → Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) Bool) : Game Unit (Reply B Λ P) α where
  σ := Option P × All G It Λ
  Z := Λ.Z
  V := Λ.V
  ν := Λ.ν
  first _ := pure ((), none, ⟨[], ∅, fun x => ((.empty, fun _ => []), Λ.init x)⟩)
  host := host B A Y nb route Λ p₀ Λ.host
  last a s := last (s.1.getD p₀) a s.2
abbrev game (keep : Bool) := atop B A Y nb route Λ p₀ fun p a s => (Handed.game B A Y nb route Λ keep).last a (p, s)
/-- The chance that adversary `X` makes the search `found` of `A p` produce a collision of `A p`, where `p` is the named
parameter or `p₀`. The search runs over all values that the parts at every place have hashed. This is the term Coll_Hash. -/
def finds (X : Unit → Prog (Handed.Call B Λ ⊕ P) (Reply B Λ P) α) : ℝ :=
  (atop B A Y nb route Λ p₀ fun p _ s => pure (decide ((A p).Collides
    ((A p).found ((List.finRange (n + 1)).flatMap fun x => (s.lines x).1.1.hashed (A p) B))))).chance X
/-- The adversary of the game for the part at place `x`. It forwards each call at place `x` and each free call to the
outer game. It runs the calls at every other place itself and answers their queries with `ask`. It also notes the
parameter that the caller names. -/
def others (ask : (z : Λ.Z) → Prog Q R (Λ.V z)) (x : Fin (n + 1)) : Layer Unit (Reply B Λ P) α Unit R α where
  σ := Option P × All G It Λ
  Z := Empty
  V := Nothing
  ν z := z.elim
  first _ := pure ((), none, ⟨[], ∅, fun x => ((.empty, fun _ => []), Λ.init x)⟩)
  host := host B A Y nb route Λ p₀ fun x' q t =>
    if x' = x ∨ B.free q then (·, t) <$> call (Sum.inl q) else (Λ.host x' q t).via fun
      | .inl e => e.elim
      | .inr z => (ask z).via fun q => call (Sum.inl q)
  last a _ := pure a

def Parts : Prop := Each fun {_ _ _ _ _ _ _ _ _ n} {_} _ _ _ _ _ _ B A Y nb route Λ _ => ∀ p₀ ask X (keep : Bool), Shares B Λ ask →
  (keep → ∀ x a a' s, Λ.last x a s = Λ.last x a' s) → (game B A Y nb route Λ p₀ keep).chance X ≤
    finds B A Y nb route Λ p₀ X + (n + 1) * nb ^ 2 / 2 ^ 512 + ∑ x, (Λ.at x).chance ((others B A Y nb route Λ p₀ ask x).run X)
def Passing : Prop := ∀ (G : Setup) (It Pad Share Long P Q α σ₀ : Type) n (R : Q → Type) [Fintype Pad] [Nonempty Pad]
  [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long] (B : Stack G It Pad Share Long σ₀ R) (A : P → Codes G It Pad Share Long)
  (Y : Seeded.Says G It) nb route (Λ : Many n R α) p₀ ask x m c,
  (∀ y, (B.act y).Calls B.free 0 ∧ (B.act y).Calls (!B.free ·) m) → B.look.Calls B.free 0 → B.look.Calls (!B.free ·) m →
  (∀ x q s, ¬ B.free q → Law.Calls (fun _ => true) (Λ.host x q s) c) →
  (∀ z, Law.Calls B.free (ask z) 1 ∧ Law.Calls (!B.free ·) (ask z) 0) →
  let L := others B A Y nb route Λ p₀ ask x
  (∃ ans, L.Reads (isOra B Λ) B.free (fun _ => ()) ans id) ∧
  L.Steps (isOra B Λ) (Sum.elim B.free fun _ => true) (fun _ => True) (3 * m * c) ∧
  L.Steps (isOra B Λ) (onBelow (!B.free ·)) (fun _ => True) (3 * m)
end MoulinUnaided.Whole.DigestLayer.OnKeys
