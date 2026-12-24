import Aggregate.Statement.Tree
/-! # Classical players against the challenger

The class of programs for the descent, built on the challenger of the inner game. A player names a place, gets the
trapdoor and the planted table, and gets a fresh salt for each list that it names. `run` writes what the game fixes from
the challenger's view and from values that the player names, such as a list and a message. The size of a program stays a
parameter. -/
noncomputable section
namespace Aggregate.Descent
open Classical Common
variable {Γ : Scheme} {Place : Type} {D : DigestScheme Place} {F : Form Γ D} {α β : Type}

/-- The challenger of `Form.Player.wins`. It ends with its own view and the player's output. -/
def challenge (Z : F.Player α) : Closed (F.Held × α) := do
  let (place, z) ← Z.names
  let (K, T₀) ← sample D.world
  let T := D.shift place T₀
  let s₀ ← sample (unif F.Salt)
  let (out, lists) ← (Z.plays z K T s₀).serve (fun l lists => (fun s => (s, (l, s) :: lists)) <$> sample (unif F.Salt)) []
  pure (⟨place, K, T, s₀, lists⟩, out)
/-- The same player, which keeps its own copy of the challenger's view and applies `f` at the end. It makes the same calls. -/
def thenApply (Z : F.Player α) (f : F.Held → α → β) : F.Player β where
  State := Place × Z.State
  names := (fun z => (z.1, z)) <$> Z.names
  plays z K T s₀ := (fun r => f ⟨z.1, K, T, s₀, r.2⟩ r.1) <$>
    (Z.plays z.2 K T s₀).serve (fun l lists => (fun s => (s, (l, s) :: lists)) <$> call l) []

variable (S : Shape) {Named Size : Type} (run : F.Held → Named → S.Run)
/-- What a player hands over: named values, a node and a child. -/
abbrev Move (Named : Type) := Named × S.Node × S.Obj
variable {S} in
@[inherit_doc Move] def out (h : F.Held) (m : Move S Named) : Out S := ⟨run h m.1, m.2.1, m.2.2⟩
variable {S}
/-- The distribution of a player's output, and of an extractor's output with its witness. -/
def law (Z : F.Player (Move S Named)) : PMF (Out S) := (Env.closed.law (challenge Z)).map fun r => out run r.1 r.2
@[inherit_doc law] def lawExt (E : F.Player (Move S Named × S.Node)) : PMF (Out S × S.Node) :=
  (Env.closed.law (challenge E)).map fun r => (out run r.1 r.2.1, r.2.2)
/-- A step down runs the extractor once, and then tests children with the trapdoor. -/
def down (j : ℕ) (E : F.Player (Move S Named × S.Node)) : F.Player (Move S Named) :=
  thenApply E fun h m => let o := step S j (out run h m.1, m.2); (m.1.1, o.node, o.kid)
/-- **The step down is a player of the same game.** -/
def StepsDown : Prop := ∀ j E, law run (down run j E) = (lawExt run E).map (step S j)
/-- The class, for any measure of size. -/
def players (size : F.Player (Move S Named) → Size) (h : StepsDown run) : Programs S Size :=
  ⟨_, _, size, law run, lawExt run, down run, h⟩
/-- The class holds the extractor that extracts nothing, so `Steps` and `Hardness` apply to it. -/
def Idles : Prop := ∀ (size : F.Player (Move S Named) → Size) h,
  Idle (players run size h) fun Z => thenApply Z fun _ m => (m, m.2.1)
/-- **The player that enters the tree game is in the class** (`Tree.Top`, and `Tree.enters` for the built tree). It reads a candidate as a move, or hands over a losing move. -/
def Enters : Prop := ∀ (read : F.Held → F.Candidate → Move S Named) (lose : Move S Named) (Z : F.Player (Option F.Candidate))
    (J : ℕ), ¬ S.rel lose.2.1 →
  Z.wins (fun h y => Win S J (out run h (read h y))) = pr (law run (thenApply Z fun h y => y.elim lose (read h))) (Win S J)
/-- **Printed wins are rare.** Let a tied node carry a salt that the challenger gave. Then a player that names `q` lists
wins under a salt of a fixed set `X` with chance at most `q` times the share of `X`. -/
def Printed : Prop := ∀ (salt : S.Node → F.Salt) (X : Finset F.Salt) (Z : F.Player (Move S Named)) (q J : ℕ),
  (∀ h n w, S.tied (run h n) w → ∃ l, (l, salt w) ∈ h.lists) → (∀ z K T s, (Z.plays z K T s).Calls (fun _ => true) q) →
  pr (law run Z) (fun o => Win S J o ∧ salt o.node ∈ X) ≤ q * (X.card / Fintype.card F.Salt)
end Aggregate.Descent
