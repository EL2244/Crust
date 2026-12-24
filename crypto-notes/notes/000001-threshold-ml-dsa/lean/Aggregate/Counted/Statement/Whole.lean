import Aggregate.Counted.Statement.Planted
import Aggregate.Costed.Statement
/-! # The player of a reduction as one program of the descent

`Aggregate.Costed` bounds the tree game for programs of a given cost, and `Planted.Plays` counts the steps around an adversary.
Here the adversary is a program too. The reduction's code and the adversary's code make one program of the descent, with the sum
of both lengths and the sum of both counts of steps. The format lends the routines of `Planted.library`, so the games of the
descent are read for programs that may call them at their prices. -/
noncomputable section
namespace Aggregate.Planted
open Classical Common Cost Form Descent
open Cost.Data (code)
variable {X : Setting} {U : ℕ}

/-- A distribution on its own support. -/
def onSupport {β : Type} (l : PMF β) : PMF l.support := l.bindOnSupport fun a h => .pure ⟨a, h⟩
/-- A run as the honest parties can meet it. Draws give possible values alone. At a reply of more than `κ` bits, at a call that is no
move and at a call of the private oracle, it ends with `y`. Honest replies are shorter, so no win is lost (`Joined.Witness.uncutSame`). -/
def moves (κ : ℕ) (y : X.Y) : Run (Val × ℕ) → Prog (Move X U) (Reply X U) X.Y
  | .ret r => .ret (decode r.1)
  | .draw l k => .draw (onSupport l) fun a => moves κ y (k a.1)
  | .ask (.inl v) k => if h : Codes (Move X U) v then
      .ask h.choose fun r => if (code r).size ≤ κ then moves κ y (k (code r)) else .ret y else .ret y
  | .ask (.inr _) _ => .ret y
variable (X U) in
/-- The player that the code `a` is, on keys of at most `κ` bits. -/
def ran (E : Library) (a : Code) (κ : ℕ) (y : X.Y) : Player X U := fun i =>
  if (∀ u, (code (i.1 u)).size ≤ κ) then moves κ y (run E a (code i)) else .ret y
variable (X U) in
/-- On keys of at most `κ` bits the code calls no private oracle, whatever it draws or is told. On such keys and replies of at most `κ` bits it makes moves
alone and pays for its steps and the
bits of its output within `g`. -/
def Within (E : Library) (a : Code) (κ g : ℕ) : Prop := ∀ i : (Fin U → X.Γ.PK) × X.F.Salt, (∀ u, (code (i.1 u)).size ≤ κ) →
  (run E a (code i)).Calls (·.isRight) 0 ∧ Pays (Reply X U) E κ a (code i) 0 g fun r m => Codes X.Y r ∧ r.size ≤ m
/-- The player that ends by writing a move of the descent, from the output, the extracted witness and the pair. -/
def mover {W : Type} [Data W] (write : X.Y → X.F.proof.Wit → X.Γ.PK × Bytes → W) (lost : W) : Role X where
  Seed := Unit
  Coins := Unit
  Got := X.D.Entry
  Out := W
  someO := ⟨lost⟩
  make z := z.2.2.1
  finish z T log := z.2.1.elim lost (write z.1 (witness X z.1 z.2.2.1 T log))

/-- One program of the descent: `N` makes the keys and names the place, and then the steps of `Z` run around the code `a`. -/
def joined (N : Code) (Z : Reduction) (a : Code) (steps : ℕ) : Costed.Program :=
  ⟨N, .comp Z.last (.comp (.serve a Z.host) Z.first), steps⟩
/-- **The player is a program.** The codes `N` and `Z` are short and fixed first. Let the format lend the routines of the mover, and let
each win `won` of the written player be a win at depth `J` of the move that is written for it. Then the written player wins no more
often than the joined program, whose steps are those of the adversary and of the reduction. -/
def Programmed : Prop := ∀ U (u : Fin U), ∃ (N : Code) (Z : Reduction), N.size + Z.size + 3 ≤ 2 ^ 13 + 2 ^ 5 * U.size ∧
  ∀ (X : Setting) [Nonempty X.Place] [Data X.D.Trapdoor] [Nonempty X.D.Trapdoor] (S : Shape) (Named : Type)
    (M : Costed.Format X.F S Named) (run : X.F.Held → Named → S.Run) write (lost : M.Said) (p : Prices) κ c s v ω a y g x J
    (won : X.F.Held → X.F.Candidate → Prop), X.Fits κ c s v → (mover write lost).Fits κ ω → p.request = 0 → M.top = 13 →
    M.lent = library (mover write lost) p → Within X U M.library a κ g → Capped (ran X U M.library a κ y) x →
    (∀ h y s T log e, won h ⟨(X.said y).1, witness X y s T log, e⟩ →
      Win S J (out run h (M.move (write y (witness X y s T log) e)))) →
    (Lazy.player X.names (reader (ran X U M.library a κ y)) (fun pk => X.addr (pk u)) (· = u)).wins won ≤
      pr ((M.programs run).law (joined N Z a (g + steps p U κ c s v ω 1 X.most 0 x))) (Win S J)
end Aggregate.Planted
