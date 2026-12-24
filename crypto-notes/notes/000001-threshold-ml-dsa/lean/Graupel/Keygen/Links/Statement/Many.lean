import Graupel.Keygen.Links.Statement.Claim
import Graupel.Keygen.Program.Statement.Joined
/-! # Many key generations, and the guess among them (Game 2 of proofs/graupel-keygen.md)

Each session that passes round 22 goes on with rounds 23 to 32 and with signing under its own key, for up to Q sessions of one
committee. A session has a name, which its parties use, and no two sessions have one name. The adversary wins by a forgery under
the key of any session. Sessions share the public oracles and the secret hk of each party. A reduction guesses the session, passes
its moves on, and runs the others itself.

*More than the protocol gives.* The specification lets a party go on to round 24 in one run alone, and store one share. Here it may
do both in each session, and the caps of signing count for each key.
*Difference.* The streams of the coins do not read the name of the session. So two sessions that get one false coin read one matrix
here and two in the specification. That this does no harm is a guess. -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Whole
open Program (everyChance)
variable (Λ : Tools) (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (Q : ℕ)

/-- The adversary calls a public oracle, names the session that the next rows serve, or moves in a session. -/
inductive Among | pub (z : Public) | name (s : Λ.Name) | within (s : Λ.Name) (x : Call Λ T N F)
abbrev Among.Ans : Among Λ T N F → Type | pub z => z.Ans | name _ => Unit | within _ x => Option x.Ans
variable {Λ T N F} in
/-- A party begins on the name of its session alone. -/
def Call.Fits (s : Λ.Name) : Call Λ T N F → Prop | .inr (.inr (.inr (_, .begin name ..))) => name = s | _ => True
/-- The game with up to Q sessions. The state holds the next name and the sessions in the order in which they came. -/
@[reducible] def many : Host (Forgery types) := let H := wire Λ T N C loads F; { H with
  S := Λ.Name × List (Λ.Name × H.S)
  Q := Among Λ T N F
  R := Among.Ans Λ T N F
  init := pure ((), default, [])
  enter x u := if u.2.length < Q ∧ u.2.lookup u.1 = none then do pure (u.1, u.2 ++ [(u.1, ← H.enter x (← H.init).2)]) else pure u
  answer
    | .pub z, u => .ask (.inl z) fun r => .ret (r, u)
    | .name s, u => pure ((), s, u.2)
    | .within s x, u => match u.2.lookup s with
      | some y => if x.Fits s then (fun r => (some r.1, u.1, u.2.map fun z => if z.1 = s then (s, r.2) else z)) <$> H.answer x y
        else pure (none, u)
      | none => pure (none, u)
  last f u := (∃ ok ∈ ·, ok) <$> u.2.mapM fun y => H.last f y.2 }

/-! ## The reduction -/
/-- Moves in the game with one session, and secret streams that the reduction draws itself. -/
abbrev Single := Prog ((Call Λ T N F ⊕ Names) ⊕ Λ.Secret Λ.Name Λ.Hist) (Two (Tamper.Named (Call.Ans Λ T N F) Names) (Tools.Secret.Ans Λ))
def outside : (z : Public ⊕ Λ.Secret Λ.Name Λ.Hist) → Single Λ T N F (Two Public.Ans (Tools.Secret.Ans Λ) z)
  | .inl (.inl (.inl z)) => .ask (.inl (.inl (.inl (.oracle z)))) .ret
  | .inl (.inl (.inr z)) => .ask (.inl (.inl (.inr (.inl z)))) .ret
  | .inl (.inr z) => .ask (.inl (.inl (.inr (.inr (.inl z))))) .ret
  | .inr z => .ask (.inr z) .ret
/-- Session number g has no state here, since the game runs it. -/
def guessing (g : ℕ) : (x : Among Λ T N F ⊕ Names) → Λ.Name × List (Λ.Name × Option (wire Λ T N C loads F).S) →
    Single Λ T N F (Tamper.Named (Among.Ans Λ T N F) Names x × Λ.Name × List (Λ.Name × Option (wire Λ T N C loads F).S))
  | .inr σ, u => let H := wire Λ T N C loads F
    if ¬ (u.2.length < Q ∧ u.2.lookup u.1 = none) then pure ((), u)
    else if u.2.length = g then .ask (.inl (.inr σ)) fun _ => .ret ((), u.1, u.2 ++ [(u.1, none)]) else do
      let d ← sample Whole.Drawn.law
      let y ← (H.init >>= fun y => H.enter (handed N C σ d.whole) y.2).via (outside Λ T N F)
      pure ((), u.1, u.2 ++ [(u.1, some y)])
  | .inl (.pub z), u => (·, u) <$> outside Λ T N F (.inl z)
  | .inl (.name s), u => pure ((), s, u.2)
  | .inl (.within s x), u => if ¬ x.Fits s then pure (none, u) else match u.2.lookup s with
    | some (some y) => (fun r => (some r.1, u.1, u.2.map fun z => if z.1 = s then (s, some r.2) else z)) <$>
        ((wire Λ T N C loads F).answer x y).via (outside Λ T N F)
    | some none => .ask (.inl (.inl x)) fun r => .ret (some r, u)
    | none => pure (none, u)
variable {Λ T N C loads F Q}
/-- The adversary that bets on session number g. -/
def atRun (g : ℕ) (A : (many Λ T N C loads F Q).Adversary) : Adversary Λ T N C loads F := fun _ =>
  aside (Tools.Secret.dist Λ) (Prod.fst <$> (A ()).serve (guessing Λ T N C loads F Q g) (default, []))
/-- A mark on the calls of one session, read on the calls of this game. -/
def among' (c : Call Λ T N F ⊕ Names → Bool) : Among Λ T N F ⊕ Names → Bool
  | .inl (.pub (.inl (.inl z))) => c (.inl (.inl (.oracle z))) | .inl (.pub (.inl (.inr z))) => c (.inl (.inr (.inl z)))
  | .inl (.pub (.inr z)) => c (.inl (.inr (.inr (.inl z)))) | .inl (.name _) => false | .inl (.within _ x) => c (.inl x)
  | .inr σ => c (.inr σ)

/-- **One key generation counts.** The factor Q_kg of proofs/graupel-keygen.md is this sum. -/
def Guess : Prop := ∀ Λ T N C loads (E : Evaluator) (F : Primitives E) Q (A : (many Λ T N C loads F Q).Adversary),
  everyChance (many Λ T N C loads F Q) N C A ≤ ∑ g ∈ range Q, (wire Λ T N C loads F).chance N C (atRun g A)
/-- **Calls of the reduction.** For a message in another session it calls the oracles 8,960 times and G 128 times at most. -/
def GuessCosts : Prop := ∀ Λ T N C loads (E : Evaluator) (F : Primitives E) Q (A : (many Λ T N C loads F Q).Adversary) g qH q M,
  Law.Calls (among' isOracle) (A ()) qH → Law.Calls (among' isHash) (A ()) q → Law.Calls (among' isMessage) (A ()) M →
  Counted (atRun g A) (qH + 8960 * M) (q + 128 * M) M
end Graupel.Keygen.Links
