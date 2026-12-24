import Stateless.Steps.Proof.Realizes.Lock.Sem
import Stateless.Steps.Proof.Tables
/-! # Two runs in step: the invariant

`Inv` relates the states of the two games between the parts of a request. It keeps a record for each reply of steps 1 to 5 that an
honest party gave at a view, matches the hidden streams of the adder, and says that each MAC given stands for a message or a fact
that the game of sessions allows. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Nunatak.Engine (B32 B64)
open Stateless.Sessions (Index Item Session Fact Book label FactsHold send6 send7 send8 Takes7)

variable {P : Setup}
/-- A record: the session with no message, `μ`, the place and the round, the slots so far, the last delivery, and both halves. -/
structure Rec (P : Setup) where
  (s : Sess) (mu : Bytes) (y : Place) (n : ℕ) (slots : ℕ → Slots) (d : Delivery P) (one : Half P Unit) (two : Half P Shown)
/-- The records, by party and view. -/
abbrev Recs (P : Setup) := Party × B64 → Option (Rec P)
/-- The fact of the game of sessions. -/
def factOf : Known → Fact
  | .rounded ν _ => .rounded ν | .failedAttempt i => .failedAttempt i | .failedNonce ν => .failedNonce ν
/-- The book keeps what it held. -/
def Fuller (b b' : Book) : Prop := b.passed ⊆ b'.passed ∧ b.approved ⊆ b'.approved ∧ b.cookies ⊆ b'.cookies

namespace Fix
variable (X : Fix P)
/-- What one message of the two games shares. -/
structure Alike (s : Sess) (m : ℕ) (x y : Place) (b b' : Body P) : Prop where
  coins : b.2.2.1 = b'.2.2.1
  hash : b.2.2.2.1 = b'.2.2.2.1
  pair : b.2.2.2.2.1 = b'.2.2.2.2.1
  dealer : s.S.E₁ ≠ X.J → s.S.E₂ ≠ X.J → x = 0 → b.1 = b'.1 ∧ b.2.1 = b'.2.1 ∧ b.2.2.2.2.2.1 = b'.2.2.2.2.2.1
  masks : s.S.E₁ ≠ X.J → s.S.E₂ ≠ X.J → m = s.C.E + 3 → b.1 = b'.1 ∧ b.2.2.2.2.2.1 = b'.2.2.2.2.2.1
  held : X.Holds s x y → b = b'
/-- What the states and messages of a party share in the two games, but for what it sent last. -/
structure Rel (s : Sess) (y : Place) (n : ℕ) (z : Run P Unit) (z' : Run P Shown) (msg msg' : Msgs P) : Prop where
  views : z.views = z'.views
  took : ∀ m < n, ∀ x, s.Due m x y → X.Alike s m x y (msg m x y) (msg' m x y)
  gave : ∀ m ≤ n, ∀ x, s.Due m y x → X.Alike s m y x (msg m y x) (msg' m y x)
  checks : y ≠ 0 → s.C.E + 2 ≤ n → z.pairD = z'.pairD ∧ z.pairO = z'.pairO ∧ z.hashD = z'.hashD ∧ z.hashO = z'.hashO ∧
    (s.party (across y) ≠ X.J → z.macD = z'.macD) ∧ (s.S.D = X.J → z.tags = z'.tags)
/-- One half can be run again: the delivery opens to its messages, and the reply, or at step 5 its encryption, repeats. -/
structure Again {Memo τ : Type} (G : Game P Memo τ) (σ : St P) (s : Sess) (mu : Bytes) (y : Place) (n : ℕ) (d : Delivery P)
    (h : Half P Memo) : Prop where
  start : n = 0 → h.prev = run₀ ∧ h.inbox = fun _ => none
  opens : ∀ m, n = m + 1 → X.Rep G.e σ (openDelivery s y m d h.prev).run (some (h.inbox, h.z.views n))
  round : n ≤ s.C.E + 2 → X.Rep G.e σ
    (round G.F G.settle X.A s (label mu) (X.g (label mu)) y n (h.z.views n) h.inbox h.prev).run (some (h.said, h.z))
  sends : X.Rep G.e σ (sendAll s y n (h.z.views n) h.said.out) h.z.sent
  five : n = s.C.E + 3 → let V := h.z.views (s.C.E + 1)
    let u := G.um s mu y V (topsOf s (halfE G.F X.A s (label mu) y h.z)) h.prev.macD
    X.Rep G.e σ (streams s y n (h.z.views n) h.prev) { h.z with memo := h.prev.memo, sent := h.prev.sent } ∧
      h.said = .only (toOne (across y) (.sealed (planesOf u.1, 0, 0, 0, 0, u.2.1, 0)))
/-- A session that an honest party in place `y` started on `μ`. -/
structure Started (z : Notes) (b : Book) (s : Sess) (mu : Bytes) (y : Place) : Prop where
  valid : s.Valid
  length : mu.length = 64
  honest : s.party y ≠ X.J
  took : (s.party y, label mu) ∈ z.took
  facts : y ≠ 0 → s.kind = .attempts → FactsHold X.J b.cookies (label mu) s.S (s.party y)
/-- A record is sound. -/
structure RecOK (D : Recs P) (z : Notes) (a : St P) (b : St P × Book) (κ : Party × B64) (ρ : Rec P) : Prop where
  key : κ = (ρ.s.party ρ.y, ρ.one.z.views ρ.n)
  blank : ρ.s.blank = ρ.s
  started : X.Started z b.2 ρ.s ρ.mu ρ.y
  early : ρ.n ≤ ρ.s.C.E + 3 ∧ (ρ.y = 0 → ρ.n ≤ ρ.s.C.E + 2)
  baseA : X.Base a ρ.s ρ.mu ρ.y ρ.n ρ.slots ρ.one
  baseB : X.Base b.1 ρ.s ρ.mu ρ.y ρ.n ρ.slots ρ.two
  ownA : X.Own X.one a ρ.s ρ.mu ρ.y ρ.n ρ.one.z ρ.one.msg
  ownB : X.Own X.two b.1 ρ.s ρ.mu ρ.y ρ.n ρ.two.z ρ.two.msg
  rel : X.Rel ρ.s ρ.y ρ.n ρ.one.z ρ.two.z ρ.one.msg ρ.two.msg
  sent : ρ.one.z.sent = ρ.two.z.sent
  againA : X.Again X.one a ρ.s ρ.mu ρ.y ρ.n ρ.d ρ.one
  againB : X.Again X.two b.1 ρ.s ρ.mu ρ.y ρ.n ρ.d ρ.two
  parent : ∀ m, ρ.n = m + 1 → ρ.d.slots = ρ.slots m ∧
    (∀ x, ((ρ.d.from' x).isSome ↔ ρ.s.Due m x ρ.y) ∧ (x ≠ ρ.y → SlotIs a.T (ρ.d.from' x) (ρ.d.slots x ρ.y))) ∧
    ∃ ρ₀, D (ρ.s.party ρ.y, ρ.one.z.views m) = some ρ₀ ∧ ρ₀.one.z = ρ.one.prev ∧ ρ₀.two.z = ρ.two.prev
/-- The streams under the seed that `J` lacks match: at each view of a session in which `J` is an evaluator, the dealt halves that it
takes and the shares that the other evaluator opens are the same in both games. -/
structure Match (T : Table P) (S S' : B64 → Option Planes) : Prop where
  dom : ∀ V, S V = none ↔ S' V = none
  named : ∀ V, S V ≠ none → V ∈ Names T
  same : ∀ (s : Sess) l views slots n y, s.Valid → s.blank = s → n ≤ s.C.E + 1 → y ≠ 0 → s.party y = X.J →
    Hist T s l views slots n → S (views n) ≠ none →
    let h := X.canon X.F S s l views n; let h' := X.canon (blank X.J X.n) S' s l views n
    (∀ m ≤ n, S (views m) ≠ none) ∧
    (y = 2 → ∀ k i w, s.Uses k i → s.C.round w ≤ n → (h 2 k i).getD w 0 = (h' 2 k i).getD w 0) ∧
    ∀ msg : Msgs P, (∀ m ∈ Ico 1 n, Wired X.held T s views slots m 1 2 (msg m 1 2) ∧ Wired X.held T s views slots m 2 1 (msg m 2 1)) →
      let e := ∑ m ∈ Ico 1 n, ((msg m 1 2).1 + (msg m 2 1).1)
      ∀ m ∈ Icc 1 n, sharesAt s (across y) m (h (across y)) (X.r X.F s l) e = sharesAt s (across y) m (h' (across y)) (X.r X.F s l) e
/-- Each record that the ideal answers keep belongs to a reply. -/
structure Owned (D : Recs P) (σ : St P) : Prop where
  chan : ∀ i l V, σ.kept.chan (i, l, V) ≠ none → D (i, V) ≠ none
  link : ∀ i l V c, Mac.link i l V (.sealed c) ∈ σ.log.issued →
    ∃ ρ x t, D (i, V) = some ρ ∧ ρ.s.party x = l ∧ ρ.one.z.sent x = some (.sealed c, t)
  prov : ∀ y V, σ.kept.prov (y, V) ≠ none ∨ σ.log.names (.inl (y, V)) ≠ none → ∃ i ρ, D (i, V) = some ρ ∧ ρ.y = y
  prf : ∀ VP, σ.kept.prf VP ≠ none ∨ σ.log.names (.inr VP) ≠ none → ∃ i V ρ, D (i, V) = some ρ ∧ ViewOf σ.T ρ.y V VP
  etas : ∀ V, σ.log.etas V ≠ none → ∃ i ρ, D (i, V) = some ρ ∧ ρ.y = 0
/-- A message of steps 6 to 8 between two honest evaluators is that of the game of sessions, but for its tags. -/
def Clear (T : Table P) (V : B64) (m : Payload P) : Prop := ∀ (s : Sess) views slots n,
  Hist T s (s.S.label X.H X.pk) views slots n → views n = V →
  let v := X.values (muOf X.H X.pk s.S.msg)
  match m with
  | .sealed _ => True
  | .six m => ∃ d, m = moveClaims d (send6 v s.S)
  | .seven m => ∃ d, m = moveClaims d (send7 X.H X.pk X.t v s.S (send6 v s.S))
  | .eight m => Takes7 X.H X.pk X.t v s.S (send7 X.H X.pk X.t v s.S (send6 v s.S)) ∧
      ∃ d, m = moveFinals d (send8 v s.S (send7 X.H X.pk X.t v s.S (send6 v s.S)))
/-- The game of sessions holds the cookie of party `i` on the fact, and a rounding is the true one. -/
def FactOK (b : Book) (i : Party) (l : Dig) (f : Known) : Prop :=
  (i, l, factOf f) ∈ b.cookies ∧ ∀ ν g, f = .rounded ν g → g = X.g l ν
/-- **The invariant.** -/
structure Inv (D : Recs P) (z : Notes) (a : St P) (b : St P × Book) : Prop where
  twins : X.Twins a b.1
  streams : X.Match a.T a.2.S b.1.2.S
  recs : ∀ κ ρ, D κ = some ρ → X.RecOK D z a b κ ρ
  ownA : Owned D a
  ownB : Owned D b.1
  clear : ∀ i l V m, Mac.link i l V m ∈ a.log.issued → V ∈ Names a.T ∧ (¬ (KeyName.pair s(i, l)).HeldBy X.J → X.Clear a.T V m)
  facts : ∀ i l f, Mac.cookie i l f ∈ a.log.issued ∨ (∃ j, Mac.directed i j l f ∈ a.log.issued) → X.FactOK b.2 i l f
  book : X.End z b.2
/-- No record of the ideal answers belongs to the reply of party `i` in place `y` at the view `V`. -/
structure Free (σ : St P) (i : Party) (y : Place) (V : B64) : Prop where
  chan : ∀ l, σ.kept.chan (i, l, V) = none
  prov : σ.kept.prov (y, V) = none ∧ σ.log.names (.inl (y, V)) = none
  prf : ∀ VP, σ.kept.prf VP ≠ none ∨ σ.log.names (.inr VP) ≠ none → ∃ y' V', ViewOf σ.T y' V' VP ∧ (y', V') ≠ (y, V)
  etas : y = 0 → σ.log.etas V = none
/-- What a delivery at place `y` under view `V` of round `n` opened to. -/
structure Heard (D : Recs P) (σ : St P) (s : Sess) (mu : Bytes) (y : Place) (n : ℕ) (V : B64) (sent : Place → Option (Wire P))
    (d : Delivery P) (inbox inbox' : Place → Option (Payload P)) : Prop where
  due : ∀ x, d.slots x x = none ∧ ((d.from' x).isSome ↔ s.Due n x y)
  slots : ∀ x ≠ y, SlotIs σ.T (sent x) (d.slots y x) ∧ SlotIs σ.T (d.from' x) (d.slots x y)
  none : ∀ x, d.from' x = none → inbox x = none ∧ inbox' x = none
  sealed : ∀ x c t, d.from' x = some (.sealed c, t) → if s.party x = X.J then
      inbox x = some (.sealed (shape s n x y (c - X.held (.pad (s.party x) (s.party y) V)))) ∧ inbox' x = inbox x
    else ∃ ρ, D (s.party x, V) = some ρ ∧ ρ.s = s ∧ ρ.mu = mu ∧ ρ.y = x ∧ ρ.n = n ∧
      inbox x = some (.sealed (ρ.one.msg n x y)) ∧ inbox' x = some (.sealed (ρ.two.msg n x y))
  clear : ∀ x m t, d.from' x = some (m, t) → (∀ c, m ≠ .sealed c) → inbox x = some m ∧ inbox' x = some m ∧
    (s.party x ≠ X.J → Mac.link (s.party x) (s.party y) V m ∈ σ.log.issued)
end Fix
end Stateless.Steps.Ops
