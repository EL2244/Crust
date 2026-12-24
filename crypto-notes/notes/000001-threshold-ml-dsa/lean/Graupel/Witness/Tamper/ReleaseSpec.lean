import Graupel.Witness.Release.UnlockedSpec
import Graupel.Witness.Tamper.GameSpec
/-! # Graupel after a tampered key generation: controls for the counts at a true release, after a change

The first two claims run the controls of Witness/Release/Spec after each fixed change, which may move the table, the
shares, the seed values and Γ. They do not ask the premise, and the evaluators of Counts lie outside it. The last three claims
run inside the wider premise, on evaluators that are no programs and with a PRF that is not secure. The forger has
unbounded time, and the coordinator of Unlocked is the written one of Witness/Release/UnlockedSpec.

The moves in Nudged are small, one unit each, and no claim shows a release after a larger move. No claim shows that an
attempt in the first two claims has a good challenge. -/
noncomputable section
namespace Graupel.Tamper.Control.After
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Player breaker stopped afterTrue Honestly Constant madeUp)
open Graupel.Release (Entry nearest padInputs)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}

/-- The run of A, with the record by Opens and the verdict win. -/
def played (A : Given E → Prog (Move (scheme F T N) ⊕ Change) (Named (Moves F T N) Change) α)
    (win : α → Config (scheme F T N) → List Entry → Prog Oracle Oracle.Ans Prop) : Prog Oracle Oracle.Ans Prop := do
  let y ← opening F T N C
  let r ← (A y.1).serve (Release.answer F T N C Release.Opens) ((false, y.2), [])
  (fun forged => r.2.1.1 ∧ Short r.2.1.2.1 ∧ forged) <$> win r.1 r.2.1.2.2 r.2.2
/-- The change with three signs. It moves one entry of Γ and one coefficient of a seed value by 1 or -1, with their rows,
and it adds 1 or -1 to one coefficient of the key row. -/
def nudge (y : Given E) (a b c : Bool) : Change :=
  let sign (b : Bool) : ℤ := if b then 1 else -1
  let g : Near := ⟨sign a • Pi.single 0 1, by cases a <;> simp [sign, Pi.single_apply]⟩
  let m : Fin 3 → Parts := sign b • Pi.single 0 (Pi.single 0 (Pi.single 0 1))
  { nothing C y with sk := payloadSk (0, m) 0 g, ok := (0, ringElement (sign c • Pi.single 0 1), 0, 0), seed := m, gamma := g }

/-- Let the ciphertexts be fixed. After each change a false value or a bit that rejects leaves the message unsigned, and a
true value with an accepting bit signs it once an attempt has a good challenge. -/
def Counts : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) →
  ∀ x y, Constant E x y → ∀ (v' : Fin P4) (d : Change),
  let opens := nearest P4 (coefficients x 0) = v' ∧ nearest P (coefficients y 0) = 0
  (¬ opens → Release.forge F T N C Release.Opens (fun i => after F T N d do
    let _ ← stopped F T N (fun _ => v') i.1.pk t I msg t.signers; breaker F T N i.1.pk msg) = passes d) ∧
  (opens → (Env.random Oracle.dist).Pr (played F T N C (fun i => after F T N d do
      let c ← stopped F T N (fun _ => v') i.1.pk t I msg t.signers; (c, ·) <$> breaker F T N i.1.pk msg)
    fun r g l => (· ∧ ∃ a, (r.1 a).isSome) <$> Graupel.Release.goal F T N l r.2 g) = 0)
/-- Let two builds never give the same input to the pad of the lock. After each change the forger's signature counts under
each test, Answered among them. At the last message it does not count once an attempt has a good challenge. -/
def Apart : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) →
  ∀ j ∈ t.signers, ∀ j' ∈ t.signers, (∀ p p' : Secrets, p.id = j → p'.id = j' → ∀ view a k k' v v',
    (padInputs F p view a k v).1 ≠ (padInputs F p' view a k' v').1) → ∀ lie (d : Change),
  (∀ test, Release.forge F T N C test (fun i => after F T N d do
    let _ ← stopped F T N lie i.1.pk t I msg t.signers; breaker F T N i.1.pk msg) = passes d) ∧
  (Env.random Oracle.dist).Pr (do
    let y ← opening F T N C
    let r ← (after F T N d do
      let c ← stopped F T N lie y.1.1.pk t I msg t.signers; (c, ·) <$> breaker F T N y.1.1.pk msg).serve (answer F T N C) (false, y.2)
    (· ∧ ∃ a, (r.1.1 a).isSome) <$> goal F T N .answered r.1.2 r.2.2.2) = 0
/-- The products decide, after the change that moves nothing. Two evaluators differ in their products alone. With alike
builds a true run of two signers is released with chance 1 / 50,001 or more, and with the other products it never is. -/
def Contrast : Prop := ∃ (E : Evaluator) (switch : _), let E' : Evaluator := { E with switch }
  Correct E (2 ^ (-990 : ℝ)) ∧ E.Alike ∧ Correct E' (2 ^ (-990 : ℝ)) ∧ ∀ msg, ∃ prf,
    let p (E) (F : Primitives E) := Release.forge F 2 2 ∅ Release.Opens (plain F 2 2 ∅ (afterTrue F 2 2 ⟨{0, 1}, 0⟩ {0} msg))
    p E ⟨madeUp E, prf⟩ ≤ 1 - 1 / 50001 ∧ 1 - 2 ^ (-993 : ℝ) ≤ p E' ⟨madeUp E', prf⟩
/-- A true run is released after a change that moves the table, a seed value and Γ. Each such change passes the test outside
a chance of 2 ^ (-993), and for some signs the run then excuses the forger's signature with chance 2 ^ (-20) or more. -/
def Nudged : Prop := (∀ E C (y : Given E) a b c, 1 - 2 ^ (-993 : ℝ) ≤ passes (nudge C y a b c)) ∧
  ∃ E : Evaluator, Correct E (2 ^ (-990 : ℝ)) ∧ E.Alike ∧ ∀ hash T N C t I msg, #C < T → T ≤ #t.signers → N ≤ 128 →
  (∀ j ∈ t.signers, j.val < N ∧ j ∉ C) → I.Nonempty → (∀ a ∈ I, t.Has a) → ∃ prf a b c,
  let F : Primitives E := ⟨hash, prf⟩
  Release.forge F T N C Release.Opens (fun y => after F T N (nudge C y a b c) (afterTrue F T N t I msg y)) ≤ 1 - 1 / 2 ^ 20
/-- The lock decides, after the change that moves nothing. With at most four signers and the lock cut, the coordinator that
reports v + 1 forges with chance 1 / 50,001 or more. With the lock in place and one attempt, its chance is 2 ^ (-25) at most. -/
def Unlocked : Prop := ∃ E : Evaluator, Correct E (2 ^ (-990 : ℝ)) ∧ E.Alike ∧ ∀ hash T N C t I msg, #C < T → T ≤ #t.signers →
  #t.signers ≤ 4 → N ≤ 128 → (∀ j ∈ t.signers, j.val < N ∧ j ∉ C) → I.Nonempty → (∀ a ∈ I, t.Has a) → ∃ prf,
  let F := Unlocked.calm (E := E) ⟨hash, prf⟩; let A := plain F T N C (Unlocked.liar F T N t I msg (· + 1))
  1 / 50001 ≤ Unlocked.inVariant (played F T N C A fun f g l => Graupel.Release.goal F T N l f g) ∧
  (#I = 1 → Release.forge F T N C Release.Opens A ≤ 2 ^ (-25 : ℝ))
def Claims : Prop := Counts ∧ Apart ∧ Contrast ∧ Nudged ∧ Unlocked
end Graupel.Tamper.Control.After
