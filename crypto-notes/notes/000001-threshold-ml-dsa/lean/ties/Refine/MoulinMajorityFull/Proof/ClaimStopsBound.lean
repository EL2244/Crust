import Refine.MoulinMajorityFull.Proof.ClaimFollow
/-! # Fed games that are given by programs

Here the first step and the step of a move are programs that read points of the drawn tables and draw other values. At
a table a step asks the points that its program reads. The bound on stops (stop_boundS in Proof.ClaimStopsSharp) holds
for such a game under two premises, on the states that an invariant admits. An oracle call reads at most two points,
draws nothing and keeps the state, and the first step and each message read at most 2^43 points (ProgFed.CountedBy). A
message reads G at "source" only at points that hold its fresh values (ProgFed.Sourced in Proof.ClaimStopsSource). -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setup} {α β : Type}

/-- The tables as one function on the points. -/
def Tables.pt (g : Tables) : (z : Point) → z.Ans | .inl z => g.ora z | .inr f => g.fn f
/-- The distribution of a program's result at the fixed answers g, with the points that it read, in order. -/
def tracedAt {Z : Type} {V : Z → Type} (g : (z : Z) → V z) : Prog Z V β → PMF (β × List Z)
  | .ret b => PMF.pure (b, [])
  | .draw p f => p.bind fun c => tracedAt g (f c)
  | .ask z f => (tracedAt g (f (g z))).map fun r => (r.1, z :: r.2)

/-- A fed game that is given by programs on the points of the drawn tables. -/
structure ProgFed (G : Setup) (α : Type) where
  /-- The states of the game. -/
  (σ : Type)
  /-- The first step, on the hosts' seeds. -/
  (first : (Party G → Dig) → Prog Point Point.Ans σ)
  /-- The step on a move and three fresh values. -/
  (step : (x : Move G) → (Fin 3 → Sixty) → σ → Prog Point Point.Ans (x.Reply × σ))
  /-- The game's event at the end. -/
  (won : Tables → α → σ → Prop)
/-- The fed game of these programs, in which each step asks the points that its program reads. -/
def ProgFed.toFed (P : ProgFed G α) : Fed G α where
  σ := P.σ
  first g s := tracedAt g.pt (P.first s)
  step g x u t := (tracedAt g.pt (P.step x u t)).map fun r => (r.1.1, r.1.2, r.2)
  won := P.won
structure ProgFed.CountedBy (P : ProgFed G α) (Inv : P.σ → Prop) : Prop where
  (ora : ∀ x t, x.isOra = true → ∃ f : Prog Point Point.Ans x.Reply, Law.Plain (fun _ => true) f 2 ∧
    ∀ u, P.step x u t = (·, t) <$> f)
  (first : ∀ s, Law.Spends (fun _ => true) (P.first s) (2 ^ 43) fun t _ => Inv t)
  (step : ∀ x u t, x.isOra = false → Inv t → Law.Spends (fun _ => true) (P.step x u t) (2 ^ 43) fun r _ => Inv r.2)
def ProgFed.Counted (P : ProgFed G α) : Prop := ∃ Inv, P.CountedBy Inv
theorem ProgFed.Counted.ora {P : ProgFed G α} (h : P.Counted) : ∀ x t, x.isOra = true →
    ∃ f : Prog Point Point.Ans x.Reply, Law.Plain (fun _ => true) f 2 ∧ ∀ u, P.step x u t = (·, t) <$> f :=
  fun x t hx => h.elim fun _ hh => hh.ora x t hx

end Refine.MoulinMajorityFull
