import Common.OracleGames.Statement.Rules
import Common.Prog
import Common.Oracle
/-! # The game HashChain: classical calls that hold a witness or two equal heads

The game bounds false openings in hash trees and chains. The challenger draws w and hands it to the player. The oracle
gives each point a uniform value, and each value has a head (its digest). For each w, a point may lie in a numbered part
and names some heads. A witness is a finite set of entries with a last point, each other entry of which is named by an
entry of the set. The player wins if the entries of its classical calls look hold a witness or two equal heads. -/
noncomputable section
namespace Common.HashChain
open Classical Function
variable {W X Y T Q α : Type} {R : Q → Type}

structure Game (W X Y T : Type) where
  (ω : PMF W) (head : Y → T) (part : W → X → Option ℕ) (names : W → X → Finset T)
  (wit : W → Finset (X × Y) → X → Prop)
/-- Two entries at unequal points have one head. -/
def Clash (head : Y → T) (D : Finset (X × Y)) : Prop := ∃ a ∈ D, ∃ b ∈ D, a.1 ≠ b.1 ∧ head a.2 = head b.2
/-- The counts: parts below R, l other entries in a witness, ν heads named by a point, a chance γ for each head, and a
share ε r of values that end a witness in part r. -/
structure Sizes where (R l ν : ℕ) (γ : ℝ) (ε : ℕ → ℝ)
variable [Fintype Y] [Nonempty Y] (Γ : Game W X Y T)
structure Game.Ok (z : Sizes) : Prop where
  spread : ∀ t, (unif Y).toOuterMeasure {y | Γ.head y = t} ≤ .ofReal z.γ
  few : ∀ w x, (Γ.names w x).card ≤ z.ν
  parts : ∀ w x r, Γ.part w x = some r → r < z.R
  last : ∀ w D x, Γ.wit w D x → (∃ y, (x, y) ∈ D) ∧ (Γ.part w x).isSome
  one : ∀ w D x, Γ.wit w D x → ∀ a ∈ D, ∀ b ∈ D, (Γ.part w a.1).isSome → Γ.part w a.1 = Γ.part w b.1 → a = b
  rest : ∀ w D x, Γ.wit w D x → (D.filter fun a => Γ.part w a.1 = none).card ≤ z.l
  linked : ∀ w D x, Γ.wit w D x → ∀ a ∈ D, a.1 ≠ x → ∃ b ∈ D, b.1 ≠ a.1 ∧ Γ.head a.2 ∈ Γ.names w b.1
  rare : ∀ w (D : Finset (X × Y)) x r, (∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 → a = b) → ¬ Clash Γ.head D → (∀ y, (x, y) ∉ D) →
    Γ.part w x = some r → (unif Y).toOuterMeasure {y | ∃ D' ⊆ insert (x, y) D, Γ.wit w D' x} ≤ .ofReal (z.ε r)
def Game.Wins (w : W) (D : Finset (X × Y)) : Prop := Clash Γ.head D ∨ ∃ D' ⊆ D, ∃ x, Γ.wit w D' x
/-- The state holds the entries of look. -/
def answer (c : Probe X) (D : Finset (X × Y)) : Prog X (fun _ => Y) (Y × Finset (X × Y)) :=
  (fun y => (y, if c matches .look _ then insert (c.point, y) D else D)) <$> call c.point
def chance (P : W → Prog (Probe X) (fun _ => Y) Unit) : ℝ :=
  (lazy (fun _ => unif Y) (do let w ← sample Γ.ω; let r ← (P w).serve answer ∅; pure (decide (Γ.Wins w r.2)))
    (fun _ => none) true).toReal
/-- The rule on an adversary whose calls of oracles o marks: relays with one call for a call that k marks too, none for
another, n calls of their own and m of these in parts. -/
def Resists (o k : Q → Bool) (p : Prog Q R α) (z : Sizes) (n m : ℕ) (e : ℝ) : Prop :=
  ∀ (W X Y T : Type) [Fintype Y] [Nonempty Y] (Γ : Game W X Y T) (H : W → Relay R fun _ : Probe X => Y), Γ.Ok z →
    (∀ w, (H w).Fits o (· matches .ask _) (fun _ => true) p 1 n ∧
      (H w).Fits o (· matches .ask _) (fun c => (Γ.part w c.point).isSome) p 1 m ∧
      ∀ x s, o x → ¬ k x → Law.Calls (fun _ => true) ((H w).answer x s) 0) →
    chance Γ (fun w => (fun _ => ()) <$> (H w).run p) ≤ e
/-- The bound for a player with at most N calls, M of them in parts, and the rule for a program with at most q calls of
oracles that k marks. The relay answers a call of an oracle that k does not mark with no call (Resists). -/
def Counted : Prop :=
  (∀ (W X Y T : Type) [Fintype Y] [Nonempty Y] (Γ : Game W X Y T) z P (N M : ℕ) (ε : ℝ), Γ.Ok z → 0 ≤ z.γ → 0 ≤ ε →
    (∀ r < z.R, z.ε r ≤ ε) → (∀ w, Law.Calls (fun _ => true) (P w) N ∧ Law.Calls (fun c => (Γ.part w c.point).isSome) (P w) M) →
    chance Γ P ≤ M * ε + (z.ν + 1) * N ^ 2 * z.γ) ∧
  ∀ (Q α : Type) (R : Q → Type) o k (p : Prog Q R α) z (q n m : ℕ) (ε : ℝ), Law.Calls (fun x => o x && k x) p q →
    0 ≤ z.γ → 0 ≤ ε →
    (∀ r < z.R, z.ε r ≤ ε) → Resists o k p z n m ((q + m) * ε + (z.ν + 1) * (q + n) ^ 2 * z.γ)
end Common.HashChain
