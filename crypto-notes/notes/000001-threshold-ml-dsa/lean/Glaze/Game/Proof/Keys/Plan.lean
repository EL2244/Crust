import Glaze.Game.Statement.AllKeys
import Glaze.Game.Proof.Parts.Engine
import Moulin.Engine.Rules
/-! # The steps from the game on keys to the engine's network -/
noncomputable section
namespace Glaze.Game.OnKeys
open Common hiding Vec
open Common.Channels Function Classical
open Finset hiding image
open Moulin.Engine (Setup Face After Crs Digest Piece O Top Body PartyProg scene)
open OnWire (limits)
open MoulinUnaided.EngineWire (Suite Wider Asker toHash unparted strings nameOf handle)
open scoped ENNReal

/-- Each call of the program meets the test, on all paths. -/
def Only {Q α : Type} {R : Q → Type} (ok : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only ok (k b)
  | .ask x k => ok x ∧ ∀ r, Only ok (k r)
/-- The later game that is also won if a name came twice, and the one that is won in this way alone. -/
def flagged {G : Setup} {F : Face G} {α : Type} (K : After F α) : After F (α × Prop) :=
  { K with last := fun a k => (· || decide a.2) <$> K.last a.1 k }
def twiceOnly {G : Setup} {F : Face G} {α : Type} (K : After F α) : After F (α × Prop) := { K with last := fun a _ => pure (decide a.2) }

/-- Streams are read for pairs of honest parties alone. -/
def HonestPairs : Prop := ∀ (G : Setup) (α : Type) (F : Face G) (Φ : Suite G) [Fintype F.W] [Nonempty F.W] (Ψ : Wider Φ) (Ξ : Widest Ψ) p
  (A : Caller F Φ α) ρ (K : After F α) s y,
  Only (fun | .inl (.inr x) => x.1.1 ∉ G.C ∧ x.1.2 ∉ G.C ∧ x.1.1 < x.1.2 | _ => True) (play Ξ p A ρ K s y)
/-- With random streams, the game after the write is the game of `Statement/EngineParts` on unhashed inputs, but for a collision of the hash. -/
def Unhashes : Prop := ∀ (G : Setup) (α : Type) (F : Face G) (Φ : Suite G) [Fintype F.W] [Nonempty F.W] (Ψ : Wider Φ) (Ξ : Widest Ψ)
  (A : Caller F Φ α) ρ (K : After F α) pk T known, let B := tracked Ξ A pk T known
  (Env.random K.ν).Pr (aside (fun _ => Common.unif _) (openGame Ξ A ρ K pk T known)) ≤
    (Env.random K.ν).Pr (aside (fun _ => Common.unif _) (OnParts.openGame ρ (flagged K) B)) +
    collision (.random K.ν) (fun y => pure (Φ.hash y)) (toHash K (OnParts.openGame ρ K fun x => Prod.fst <$> B x))

/-! ## Names -/
section Points
open MoulinUnaided.EngineWire.Tosses
variable (P : Plan) {Y W : Type} (step : Y → P.S) (view : Y → P.κ) (opens : Y → P.Id → P.Rnd) (fits : Y → P.V → Prop)
/-- The point names a settled toss with its one late opening, openings that the table holds for all other holders, and a rest that fits the value. -/
def Valid (z : State P) (y : Y) : Prop := ∃ i c v, P.late (step y) = {i} ∧ z.vowed (step y, i) = some (c, some (opens y i)) ∧
  z.done (step y) = some (view y, v) ∧ fits y v.1 ∧
  ∀ j ∈ P.who (step y), j ≠ i → ∃ pad, z.com (step y, j, opens y j) = some ((P.list (step y) (view y) j).1, pad)
/-- Two such points have one name, and at most `r` tosses have such a point. -/
def Clash (r : ℕ) (z : State P) (T : Y → Option W) : Prop := {s | ∃ y, step y = s ∧ Valid P step view opens fits z y}.encard ≤ r ∧
  ∃ y y', y ≠ y' ∧ Valid P step view opens fits z y ∧ Valid P step view opens fits z y' ∧ T y ≠ none ∧ T y = T y'
/-- The ideal tosses beside a random oracle for names. -/
def beside [Fintype W] [Nonempty W] : (x : Call P ⊕ Y) → State P × (Y → Option W) → PMF (Two (Call.Ans P) (fun _ => W) x × State P × (Y → Option W))
  | .inl x, z => (host false x z.1).map fun r => (r.1, r.2, z.2)
  | .inr y, z => (MoulinUnaided.EngineWire.value (Common.unif W) z.2 y).map fun r => (r.1, z.1, r.2)
end Points
open MoulinUnaided.EngineWire.Tosses in
/-- Names at such points rarely agree. -/
def Points : Prop := ∀ (P : Plan) (Y W β : Type) [Fintype W] [Nonempty W] (step : Y → P.S) (view : Y → P.κ) (opens : Y → P.Id → P.Rnd)
  (fits : Y → P.V → Prop) (Z : Prog (Call P ⊕ Y) (Two (Call.Ans P) fun _ => W) β) (T : Y → Option W) (r q n h h' : ℕ),
  (∀ y y' v, step y = step y' → view y = view y' → (∀ j ∈ P.who (step y), opens y j = opens y' j) → fits y v → fits y' v → y = y') →
  Z.Calls (· matches .inl (.G _)) q → Z.Calls (fun | .inl (.G _) => false | .inl _ => true | .inr _ => false) n → Z.Calls Sum.isRight h →
  {y | T y ≠ none}.encard ≤ h' →
  mean (lawWith (beside P) Z (.init P, T)) (fun x => ind (Clash P step view opens fits r x.2.1 x.2.2)) ≤
    r ^ 2 / (2 * Fintype.card W) + n * (h + h') / Fintype.card P.Rnd + 2 * (q + n * (P.N + 2)) ^ 2 / Fintype.card P.Fp

section Shape
variable {G : Setup} (s : Crs G) (t : Moulin.Engine.Task G)
/-- The fields of rounds 1 and 6 in the replies so far, newest first. -/
def fields (l : List (Body G)) (f : Moulin.Engine.Field G) : O := ((if f.step = 6 then l.head? else l.getLast?).getD {}).ring f
/-- The part of test E5 that reads the responses `rk` and `ck` alone. -/
def Tight (l : List (Body G)) (γ : O) (rk : Fin G.n → Fin 6 → O) (ck : O) : Prop :=
  let D : Moulin.Engine.Scene G := ⟨s, t, ⟨0, [], fun _ => (0, 0), fun _ _ => False, fun _ _ => .done none⟩, fields l, 0, 0, 0⟩
  let z : Moulin.Engine.Part G → O | .rk j e => rk j e | .ck => ck | _ => 0
  (∀ j ∈ t.old, ∀ e, Moulin.Engine.In 16 (rk j e) ∧ Moulin.Engine.size (rk j e) ≤ 4600 ∧ Moulin.Engine.size (D.err γ D.V z (.ua j e)) ≤ 4600) ∧
  Moulin.Engine.size ck ≤ 4600 * #t.old ∧ Moulin.Engine.size (D.err γ D.V z .ca) ≤ 4600 * #t.old
/-- After the reply with the responses `b`, the program sends nothing, and it ends well only if they pass. -/
inductive Ends (ok : Prop) : PartyProg G (Option (Moulin.Engine.Kept G)) → Prop
  | ret (a) : (a.isSome → ok) → Ends ok (.ret a)
  | coin (n f) : (∀ i, Ends ok (f i)) → Ends ok (.coin n f)
  | draw (x f) : (∀ z, Ends ok (f z)) → Ends ok (.ask (.draw x) f)
/-- After toss 3 the program stops, or it sends one message with no echo. -/
inductive Responds (l : List (Body G)) (γ : O) : PartyProg G (Option (Moulin.Engine.Kept G)) → Prop
  | ret : Responds l γ (.ret none)
  | coin (n f) : (∀ i, Responds l γ (f i)) → Responds l γ (.coin n f)
  | draw (x f) : (∀ z, Responds l γ (f z)) → Responds l γ (.ask (.draw x) f)
  | send (m f) : m.echo = none → (∀ g : Moulin.Engine.Got G, Ends (Tight s t l γ (fun j e => g.body.ring (.z (.rk j e))) (g.body.ring (.z .ck))) (f g)) →
      Responds l γ (.ask (.send m) f)
/-- Before toss 3, after the replies `l`. -/
inductive Before : List (Body G) → PartyProg G (Option (Moulin.Engine.Kept G)) → Prop
  | ret (l) : l ≠ [] → Before l (.ret none)
  | coin (l n f) : l ≠ [] → (∀ i, Before l (f i)) → Before l (.coin n f)
  | draw (l x f) : l ≠ [] → (∀ z, Before l (f z)) → Before l (.ask (.draw x) f)
  | send (l m f) : m.echo ≠ some .three → m.echo ≠ some .final → (∀ g : Moulin.Engine.Got G, Before (g.body :: l) (f g)) → Before l (.ask (.send m) f)
  | three (l m f) : m.echo = some .three → l ≠ [] → (∀ g : Moulin.Engine.Got G, Responds s t l (Moulin.Engine.challenge g.coin.2.2) (f g)) → Before l (.ask (.send m) f)
end Shape
/-- The code of a party in a batch has this shape, whatever the escrow matrices are. It begins with a message. -/
def Shaped : Prop := ∀ (G : Setup) (ρ : Moulin.Engine.Rules G) (s : Crs G) W (t : Moulin.Engine.Task G) j x, ρ.Ok → t.Ok → t.to = none →
  Before s t [] ((scene ρ { s with W } t).party j x).run
/-- The string binds, and then at most one list of responses passes. -/
def Unique : Prop := ∀ G : Setup, ∃ Good : Crs G → Prop, mean strings (fun s => ind (¬ Good s)) ≤ 1 / 2 ^ 93000 ∧ ∀ s, Good s →
  ∀ (t : Moulin.Engine.Task G) l γ rk ck rk' ck', #t.old ≤ 128 → Tight s t l γ rk ck → Tight s t l γ rk' ck' → (∀ j ∈ t.old, rk j = rk' j) ∧ ck = ck'
/-- Over ideal tags and tosses, a name rarely comes twice. -/
def Names : Prop := ∀ (G : Setup) (α : Type) (F : Face G) (Φ : Suite G) [Fintype F.W] [Nonempty F.W] (Ψ : Wider Φ) (Ξ : Widest Ψ)
  (A : Caller F Φ α) (ρ : Moulin.Engine.Rules G) (K : After F α) pk (T : F.I → Table F Φ) known (m q h : ℕ), G.Ok → ρ.Ok → Fintype.card F.W = 2 ^ 256 →
  (∀ x, (A x).Calls (· matches .inl (.inl (.begin ..)) | .inl (.inl (.reply ..)) | .inl (.inl (.pass ..))) m) →
  (∀ x, (A x).Calls (· matches .inl (.inl (.G _)) | .inl (.inr _)) q) → (∀ x, (A x).Calls Sum.isRight h) → (∀ i, {z | T i z ≠ none}.encard ≤ h) →
  (Env.random K.ν).Pr (MoulinUnaided.EngineWire.From.midGame ρ (twiceOnly K) (OnWire.wired (unparted (tracked Ξ A pk T known)))) ≤ nameLoss ρ.nb m q h

end Glaze.Game.OnKeys
