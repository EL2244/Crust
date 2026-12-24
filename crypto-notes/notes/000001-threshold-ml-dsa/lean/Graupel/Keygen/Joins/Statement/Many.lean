import Graupel.Keygen.Joins.Statement.Wire
/-! # Many key generations of one committee, and one later game

Each session that passes round 22 goes on with rounds 23 to 32, for up to Q sessions, as in Graupel.Keygen.Links.Statement.Many and
with its difference on the streams of the coins. One later game runs beside them from the start. It takes the stores of one session, the
first in which a party stores. The specification lets a party go on to round 24 in one run alone. Here a party may go on in each session,
and the stores of other sessions are dropped. But the adversary also wins if two sessions store while no honest party went on in both. So
for parties that keep the specification's rule each store of a second session is a win. No claim states the game with this rule or the
step from it to this game. A reduction guesses the session, passes its
moves on, and runs the others itself. -/
noncomputable section
namespace Graupel.Keygen.Links.Joins
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open Program (everyChance)
variable (Λ : Tools) (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {α : Type} (F : After Λ.Hist α) (Q : ℕ)

/-- The adversary calls a public oracle, names the session that the next rows serve, moves in a session, or moves in the later game. -/
inductive Among | pub (z : Public) | name (s : Λ.Name) | within (s : Λ.Name) (x : Call Λ F) | later (x : F.Q)
abbrev Among.Ans : Among Λ F → Type | pub z => z.Ans | name _ => Unit | within _ x => Option x.Ans | later x => F.R x
variable {Λ F} in
/-- A party begins on the name of its session alone, and a move of the later game names no session. -/
def Call.Fits (s : Λ.Name) : Call Λ F → Prop | .inl _ => False | .inr (.inr (.inr (_, .begin name ..))) => name = s | _ => True
/-- A session: the parties, the record of formed shares and the key store. -/
abbrev Sitting := ((Party → Seat Λ) × Formed) × Ring Λ
def Sitting.first : Sitting Λ := ((Seat.blank, fun _ => none), ⟨default, 0, fun _ => none⟩)
variable {Λ} in
def Sitting.enter (x : Party → Held) (y : Sitting Λ) : Sitting Λ := ((fun i => { y.1.1 i with held := x i, round := 22 }, y.1.2), y.2)
variable {Λ} in
/-- Two sessions have a party that stored, and no honest party took the reply to round 23 in both. -/
def Twice (l : List (Λ.Name × Sitting Λ)) : Prop := let Went (y : Sitting Λ) (i : Party) := ∃ p, .inr p ∈ (y.1.1 i).hist.2
  ∃ y ∈ l, ∃ z ∈ l, y.1 ≠ z.1 ∧ (∃ i, (y.2.1.1 i).round = 32) ∧ (∃ i, (z.2.1.1 i).round = 32) ∧ ∀ i ∈ honest N C, ¬ (Went y.2 i ∧ Went z.2 i)
/-- A move in the session y, beside the state g of the later game. -/
def sit (x : Call Λ F) (y : Sitting Λ) (g : F.S) : Base Λ (x.Ans × Sitting Λ × F.S) :=
  (fun r => (r.1, ((r.2.1.1, r.2.1.2.1), r.2.2), r.2.1.2.2)) <$> (wire Λ T N C loads F).answer x ((y.1.1, y.1.2, g), y.2)
/-- The game with up to Q sessions. The state holds the next name, the session whose stores count, the state of the later game, and the
sessions in the order in which they came. -/
@[reducible] def many : Host α := { wire Λ T N C loads F with
  S := (Λ.Name × Option Λ.Name × F.S) × List (Λ.Name × Sitting Λ)
  Q := Among Λ F
  R := Among.Ans Λ F
  init := pure ((), (default, none, F.init), [])
  enter x u := pure (if u.2.length < Q ∧ u.2.lookup u.1.1 = none then (u.1, u.2 ++ [(u.1.1, (Sitting.first Λ).enter x)]) else u)
  answer
    | .pub z, u => .ask (.inl z) fun r => .ret (r, u)
    | .name s, u => pure ((), (s, u.1.2), u.2)
    | .later x, u => (fun r => (r.1, (u.1.1, u.1.2.1, r.2), u.2)) <$> (F.answer x u.1.2.2).via fun z => .ask (.inl (.inl (.inl z))) .ret
    | .within s x, u => match u.2.lookup s with
      | some y => if x.Fits s then (fun r => (some r.1,
          (u.1.1, if (∀ o ∈ u.1.2.1, o = s) ∧ ∃ i, (r.2.1.1.1 i).round = 32 then (some s, r.2.2) else u.1.2),
          u.2.map fun z => if z.1 = s then (s, r.2.1) else z)) <$> sit Λ T N C loads F x y u.1.2.2
        else pure (none, u)
      | none => pure (none, u)
  last a u := (fun w => u.1.2.1.isSome ∧ w ∨ Twice N C u.2) <$> (F.last a u.1.2.2).via fun z => .ask (.inl (.inl (.inl z))) .ret }

/-! ## The reduction -/
/-- Moves in the game with one session, and secret streams that the reduction draws itself. -/
abbrev Single := Prog ((Call Λ F ⊕ Names) ⊕ Λ.Secret Λ.Name Λ.Hist) (Two (Tamper.Named (Call.Ans Λ F) Names) (Tools.Secret.Ans Λ))
def outside : (z : Public ⊕ Λ.Secret Λ.Name Λ.Hist) → Single Λ F (Two Public.Ans (Tools.Secret.Ans Λ) z)
  | .inl (.inl z) => .ask (.inl (.inl (.inr (.inl z)))) .ret
  | .inl (.inr z) => .ask (.inl (.inl (.inr (.inr (.inl z))))) .ret
  | .inr z => .ask (.inr z) .ret
/-- Session number g has no state here, since the game runs it. -/
def guessing (g : ℕ) : (x : Among Λ F ⊕ Names) → Λ.Name × List (Λ.Name × Option (Sitting Λ)) →
    Single Λ F (Tamper.Named (Among.Ans Λ F) Names x × Λ.Name × List (Λ.Name × Option (Sitting Λ)))
  | .inr σ, u => if ¬ (u.2.length < Q ∧ u.2.lookup u.1 = none) then pure ((), u)
    else if u.2.length = g then .ask (.inl (.inr σ)) fun _ => .ret ((), u.1, u.2 ++ [(u.1, none)]) else
      (fun d => ((), u.1, u.2 ++ [(u.1, some ((Sitting.first Λ).enter (handed N C σ d.whole)))])) <$> sample Whole.Drawn.law
  | .inl (.pub z), u => (·, u) <$> outside Λ F (.inl z)
  | .inl (.name s), u => pure ((), s, u.2)
  | .inl (.later x), u => .ask (.inl (.inl (.inl x))) fun r => .ret (r, u)
  | .inl (.within s x), u => if ¬ x.Fits s then pure (none, u) else match u.2.lookup s with
    | some (some y) => (fun r => (some r.1, u.1, u.2.map fun z => if z.1 = s then (s, some r.2.1) else z)) <$>
        (sit Λ T N C loads F x y F.init).via (outside Λ F)
    | some none => .ask (.inl (.inl x)) fun r => .ret (some r, u)
    | none => pure (none, u)
variable {Λ T N C loads F Q}
/-- The adversary that bets on session number g. -/
def atRun (g : ℕ) (A : (many Λ T N C loads F Q).Adversary) : Adversary Λ T N C loads F := fun _ =>
  aside (Tools.Secret.dist Λ) (Prod.fst <$> (A ()).serve (guessing Λ T N C loads F Q g) (default, []))
/-- A mark on the calls of one session, read on the calls of this game. -/
def among' (c : Call Λ F ⊕ Names → Bool) : Among Λ F ⊕ Names → Bool
  | .inl (.pub (.inl z)) => c (.inl (.inr (.inl z))) | .inl (.pub (.inr z)) => c (.inl (.inr (.inr (.inl z)))) | .inl (.name _) => false
  | .inl (.within _ x) => c (.inl x) | .inl (.later x) => c (.inl (.inl x)) | .inr σ => c (.inr σ)

/-- **One key generation counts.** A store in a session in which an honest party did not go on takes a guess. -/
def Guess : Prop := ∀ Λ T N C loads (α : Type) (F : After Λ.Hist α) Q (A : (many Λ T N C loads F Q).Adversary) q M,
  T ≤ N → N ≤ 128 → #C < T → Law.Calls (among' isHash) (A ()) q → Law.Calls (among' isMessage) (A ()) M →
  everyChance (many Λ T N C loads F Q) N C A ≤ ∑ g ∈ range Q, ((wire Λ T N C loads F).chance N C (atRun g A) + guesses (q + 128 * M) M)
/-- **Calls of the reduction.** For a message in another session it calls the oracles 3 times and G 128 times at most. -/
def GuessCosts : Prop := ∀ Λ T N C loads (α : Type) (F : After Λ.Hist α) Q (A : (many Λ T N C loads F Q).Adversary) g qH q M,
  Law.Calls (among' isOracle) (A ()) qH → Law.Calls (among' isHash) (A ()) q → Law.Calls (among' isMessage) (A ()) M →
  Counted (atRun g A) (qH + 3 * M) (q + 128 * M) M
end Graupel.Keygen.Links.Joins
