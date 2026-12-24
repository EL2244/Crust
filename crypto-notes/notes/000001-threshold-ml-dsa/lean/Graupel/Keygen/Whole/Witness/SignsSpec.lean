import Graupel.Keygen.Whole.Witness.Spec
import Graupel.Statement.Liveness
/-! # Graupel with no dealer: the stored key signs

Any coordinator runs key generation over the ideal engine, and then the honest coordinator of Statement/Liveness asks T or more
honest parties that have stored to sign. The verifier of ML-DSA-65 accepts a signature under the stored key at least as often as
the store fits some keys, the evaluator is right on these keys and an attempt is lucky. A true store fits such keys, and Stores
bounds the chance of a store that is not true. If the table's seeds come from the engine's first coin, the premise on the evaluator
of Unforgeable takes the place of the test on the evaluator, at the price of its ε.

The claims give no rate of signing, and none shows that hope exceeds its price. Luck is positive in one example, after an honest
run of key generation. It is degenerate: the key, the matrix and all masks are 0, the checks read no value, the hash is constant
and the PRF gives no pads and no noise. -/
noncomputable section
namespace Graupel.Keygen.Whole.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Live (Record Scene firstRounds lastRound delivered)
variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)

/-! ## The game -/
abbrev Stage := Bool × (host T N C loads F).S
/-- The answers of Host.trial, for the sum w of all shares. -/
def replies (w : Held) : (x : Call T N F ⊕ Names) → Stage T N C loads F →
    Code (Tamper.Named (Call.Ans T N F) Names x × Stage T N C loads F)
  | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> (host T N C loads F).answer x s.2
  | .inr σ, s => if s.1 then pure ((), s) else ((), true, ·) <$> (host T N C loads F).enter (handed N C σ w) s.2
/-- Marks the steps of signing. -/
def isStep : Call T N F ⊕ Names → Bool | .inl (.inl (.step ..)) => true | _ => false
/-- A coordinator of signing, as moves of this game. -/
def onward {α : Type} (p : Graupel.Control.Player F T N α) : Player T N F α := p.via fun x => call (Sum.inl (Sum.inl x))
variable (A : Player T N F PK) (t : Task) (I : Finset Attempt) (msg : Bytes)
/-- Key generation under A, which returns a public key, and the first rounds of signing. The result holds both states. -/
def started : Code (Drawn × (PK × Stage T N C loads F) × Record × Stage T N C loads F) := do
  let d ← sample Drawn.law; let y ← (host T N C loads F).init
  let r ← A.serve (replies T N C loads F d.whole) (false, y.2)
  (d, r, ·) <$> (onward T N F (firstRounds F T N r.1 t I msg)).serve (replies T N C loads F d.whole) r.2
/-- The chance that the coordinator gets a valid signature under the key of the log. -/
def delivery : ℝ := (Env.random (host T N C loads F).ν).Pr do
  let (d, r, r') ← started T N C loads F A t I msg
  let z ← (onward T N F (lastRound F T N r.1 t r'.1)).serve (replies T N C loads F d.whole) r'.2
  onOracle (delivered F T N msg z.1 z.2.2.2.1)

/-! ## Luck -/
/-- The parties of S are honest and have stored shares of ok. The keys k have the table of the log and the
secrets κ, the key passes the key test, t is true, Γ is near its centre and all errors are short. -/
structure Serves (κ : Made) (s : Run) (g : Config (scheme F T N)) (S : Finset Party) (k : Keys) : Prop where
  keys : ∃ Γ w, k = ⟨g.log.pub, κ.s, Γ, κ.g, (κ.sk, w), κ.ok⟩
  tested : KeyTest κ.s
  right : g.log.pub.t = image g.log.pub.A κ.s
  near : ∑ i, (k.Γ i - gammaCentre k.s i) ^ 2 ≤ 12230 ^ 2
  short : Tamper.Short k
  stored : ∀ j ∈ S, j ∈ honest N C ∧ s.round j = 32
  shares : TrueShares T κ S fun j => (State.secrets (g.state j)).share
/-- Live.lucky, for some keys that meet P. -/
def luckyFor (P : Keys → Prop) (r : Record) (g : Config (scheme F T N)) (a : Attempt) : Prog Oracle Oracle.Ans Prop :=
  match r.picks a, r.values a with
  | some (w, k, ctilde, c), some v' => do
    let B ← each 5 fun j => call (Oracle.lockMatrix r.rid a ctilde (lockTag j v'))
    pure (∃ κ, P κ ∧ ∃ kept α view, let state (j : Party) : State E := g.state j
      let s : Scene E := ⟨κ, t.signers, fun j => (state j).secrets, kept, α, r.rid, view, F.hash (.values view r.values), a, w, k, c, v', B⟩
      (∀ j ∈ t.signers, (kept j).block = s.block ∧
        ∃ live, (state j).run 1 = .told t r.rid view live ∧ live a = some (kept j, ctilde, c)) ∧
      s.Accepted ∧ s.Quiet F ∧ s.Fits F)
  | _, _ => pure False
/-- The chance that A returns the key of the log, the signers' store fits keys that meet Q, and some attempt is lucky on these keys. -/
def lucks (Q : Drawn → Keys → Prop) : ℝ := (Env.random (host T N C loads F).ν).Pr do
  let (d, r, r') ← started T N C loads F A t I msg
  let P (k : Keys) := r.1 = r.2.2.2.1.log.pub.pk ∧ Serves T N C F d.made r.2.2.1 r.2.2.2.1 t.signers k ∧ Q d k
  onOracle ((fun ok => ∃ a, ok a) <$> each 56 (luckyFor T N F t P r'.1 r'.2.2.2.1))
/-- The evaluator is right on these keys, and each lock secret has 729 nonzero entries or fewer. -/
def luck : ℝ := lucks T N C loads F A t I msg fun _ k => E.Right k ∧ ∀ j, ∑ i, k.g j i ^ 2 ≤ 729
/-- The two seeds of the table are those of the engine's first coin. -/
def hope : ℝ := lucks T N C loads F A t I msg fun d k => k.table.ρ = (d.coin 0).bytes 10 ∧ k.table.seed = (d.coin 0).bytes 12

/-! ## Claims -/
/-- These are the answers of the game of Stores. -/
def Tied : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) (A : Adversary T N C loads F) test,
  (host T N C loads F).trial N C A test = (Env.random (host T N C loads F).ν).Pr do
    let d ← sample Drawn.law; let y ← (host T N C loads F).init
    (fun r => test d.made r.2.2) <$> (A y.1).serve (replies T N C loads F d.whole) (false, y.2)
/-- A true store fits some keys, for each set of parties that have stored. -/
def Fitting : Prop := ∀ T N C (E : Evaluator) (F : Primitives E) κ s g (S : Finset Party), TrueStore T N C F κ s g →
  (∀ j ∈ S, j ∈ honest N C ∧ s.round j = 32) → ∃ k, Serves T N C F κ s g S k
/-- **A lucky run after key generation gives a valid signature**, for each coordinator of key generation that makes no step of signing, if
all builds form the same ciphertexts, with the specification's products. -/
def Signs : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) A t I msg, N ≤ 128 → #C < T → T ≤ #t.signers → I.Nonempty →
  (∀ a ∈ I, t.Has a) → E.Alike → Law.Calls (isStep T N F) A 0 →
  luck T N C loads F A t I msg ≤ delivery T N C loads F A t I msg
/-- **The same under the premises of Unforgeable.** -/
def Priced : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) A t I msg (ε : ℝ), N ≤ 128 → #C < T → T ≤ #t.signers → I.Nonempty →
  (∀ a ∈ I, t.Has a) → E.Alike → Law.Calls (isStep T N F) A 0 → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε →
  hope T N C loads F A t I msg - ((1 + 2 ^ (-182 : ℝ)) * ε + 2 ^ (-195 : ℝ)) ≤ delivery T N C loads F A t I msg
/-- For some evaluator that meets the premises of Unforgeable, and some hash and PRF, the honest run of key generation is followed by a
valid signature with positive chance. -/
def Signed : Prop := ∃ (E : Evaluator) (F : Primitives E), IdealKeygen.Blind E ∧ IdealKeygen.Correct E (2 ^ (-256 : ℝ)) ∧ E.Alike ∧
  ∀ T N C t I msg, T ≤ N → N ≤ 128 → #C < T → (∀ c ∈ C, c.val < N) → T ≤ #t.signers → (∀ j ∈ t.signers, j ∈ honest N C) →
    I.Nonempty → (∀ a ∈ I, t.Has a) → let A := (·.table.pk) <$> relay T N C F honestly
    Law.Calls (isStep T N F) A 0 ∧ 0 < luck T N C (fun _ => True) F A t I msg ∧ 0 < hope T N C (fun _ => True) F A t I msg ∧
      0 < delivery T N C (fun _ => True) F A t I msg
def Signing : Prop := Tied ∧ Fitting ∧ Signs ∧ Priced ∧ Signed
end Graupel.Keygen.Whole.Control
