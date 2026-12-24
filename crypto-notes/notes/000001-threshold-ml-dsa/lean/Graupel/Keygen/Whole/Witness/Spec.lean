import Graupel.Keygen.Whole.Statement.Stored
import Graupel.Witness.RunSpec
/-! # Graupel with no dealer: key generation can end well, the game can be won, and new tests do work

The coordinator below is honest, it plays the corrupt parties with the share 0 and no masks, and no test on loading is run.
Its run stores the true t and true shares at all honest parties if both bits are 1 and the tests on sizes pass on the true
sums. Three controls cut one test each, and a coordinator that cheats then makes all honest parties store a false value as
often as an honest run is shown to store. For a false share this needs T honest parties. Without the masks on the secrets, a
forger reads the key and needs no search. The claim on the bits has no figure: its chance is about 0.7 percent by estimate,
it is not shown to pass 2 ^ (-130.5), and a positive chance alone also holds with all tests in place.

The tests K1 to K5 have their controls in Keygen/Checks. No control covers the three echoes, the pads, the errors or the
widths of the masks on projections and digit sums. No claim here shows that the stored key signs. -/
noncomputable section
namespace Graupel.Keygen.Whole.Control
open Classical Finset Function Common Common.Threshold
open Checks (Bits Weights lenSq)
variable (T N : ℕ) (C : Finset Party) {E : Evaluator} (F : Primitives E)

/-! ## The coordinator -/
abbrev Player := Prog (Call T N F ⊕ Names) (Tamper.Named (Call.Ans T N F) Names)
def asks {α : Type} (p : Code α) : Player T N F α := p.via fun
  | .inl z => call (Sum.inl (Sum.inl (Move.oracle z))) | .inr z => call (Sum.inl (Sum.inr (Sum.inl z)))
/-- Gives each party its reply to round ι, and takes the view that the reply to party 0 gives. -/
def deliver (ι : ℕ) (v : View) (r : Party → Reply) : Player T N F (View × (Party → Message)) := do
  let m ← each 128 fun i => call (Sum.inl (Sum.inr (Sum.inr (i, r i))))
  pure (← asks T N F ((v.take ι (r 0)).getD (pure v)), fun i => (m i).getD ⟨0, 0, 0, 0, 0⟩)
/-- The sum of the padded messages of round ι, with the share of 1 if party 0 is corrupt. -/
def total (ι : ℕ) (y : View × (Party → Message)) : Padded := ∑ i, (y.2 i).padded + if 0 ∈ C then y.1.share 0 0 1 ι else 0
/-- Key generation, where edit may change each reply. The result is the last view. -/
def relay (edit : ℕ → View → Reply → Party → Reply) : Player T N F View := do
  let go (ι : ℕ) (v : View) (r : Reply) := deliver T N F ι v (edit ι v r)
  let _ ← call (Sum.inr 0)
  let y ← go 22 .start .begin
  let y₄ ← go 23 y.1 (.opened (total C 23 y).1 (total C 23 y).2.1 0)
  let y ← go 24 y₄.1 (.sums (∑ i, (y₄.2 i).rows.1) (∑ i, (y₄.2 i).rows.2) 0)
  let y ← go 25 y.1 (.coin (total C 25 y).2.1)
  let y ← go 26 y.1 (.lengths (∑ i, (y.2 i).shown) (fun r => (total C 26 y).2.2.1 (.second r)) fun r => (total C 26 y).2.2.1 (.third r))
  let y ← go 27 y.1 (.coin (total C 27 y).2.1)
  let y ← go 28 y.1 (.digits fun d => (total C 28 y).2.2.1 (.digit d))
  let y ← go 29 y.1 (.lists (total C 29 y).2.1 fun j => if j ∈ C then y.1.list (∑ i, (y₄.2 i).points j) else (y.2 j).list)
  let y ← go 30 y.1 (.commits 0)
  Prod.fst <$> go 31 y.1 (.store 0 0)
def honestly : ℕ → View → Reply → Party → Reply := fun _ _ r _ => r
/-- A run that ends with some output. -/
def ending (p : Player T N F View) : Unit → Player T N F (Forgery types) := fun _ =>
  (fun v => ⟨⟨v.table.pk, committee T N⟩, [], ⟨[], 0, 0⟩⟩) <$> p
/-- A run, and then the forger with unbounded time of Witness.RunSpec. -/
def forging (msg : Bytes) : Unit → Player T N F (Forgery types) := fun _ => do
  let v ← relay T N C F honestly
  (Graupel.Control.breaker F T N v.table.pk msg).via fun x => call (Sum.inl (Sum.inl x))

/-! ## The tests on sizes -/
/-- The tests on the true sums over the integers, for the secrets κ and the draws f of the honest uploaders. -/
def Sizes (κ : Made) (f : Party → Draw) (P : Public) : Prop :=
  let U := {i ∈ honest N C | i.val < T}
  let o (p : Place) : ℤ := κ.value p - ∑ i ∈ U, (f i).mask p
  let γ := nearGamma (autoOf o)
  let z : Cell → ℤ := fun
    | .secret p => κ.value p | .bit _ => 0
    | .bare x => ∑ i ∈ U, (f i).own (.bare x) + match x with | .gamma k => γ k | _ => 0
  let form (x : Form) : ℤ := ∑ c, x.factor P.table P.bits P.weights c * z c
  let shown (b : Fin 55) := ∑ i ∈ U, (f i).projected P.bits b + if b = 54 then Projection.image P.bits (tie γ (autoOf o)) 0 else 0
  (∀ p, 2 * |o p| < Checks.P') ∧ (∀ i ∈ U, Fits ((f i).projected P.bits)) ∧
    (∀ b, 128 * lenSq (shown b) ≤ 88 * T * layout.boundSq b) ∧ 128 * lenSq (fun r => form (.second r)) ≤ 88 * T * 2 ^ 63 ∧
    128 * lenSq (fun r => form (.third r) - 116906 * entry P.bits r 0) ≤ 88 * T * 2 ^ 69 ∧
    ∀ d, form (.digit d) ^ 2 ≤ 183 * 2 ^ 70 * T
/-- The chance that these tests pass and that the secrets meet Q. -/
def rate (Q : Made → Prop) : ℝ := ((do
  let κ ← Made.law; let f ← indep fun _ : Party => Draw.law
  let P : Public := ⟨← unif _, ← unif _, ← unif _, ← unif _, ← unif _, ← unif _⟩
  pure (Q κ ∧ Sizes T N C κ f P) : PMF Prop) True).toReal

/-- The same chance for draws with no masks on the secrets, if both bits are 1. -/
def unmasked (f : Draw) : Draw := { f with mask := 0 }
def bareRate : ℝ := ((do
  let κ ← Made.law; let f ← indep fun _ : Party => Draw.law
  let P : Public := ⟨← unif _, ← unif _, ← unif _, ← unif _, ← unif _, ← unif _⟩
  pure (κ.bit = 1 ∧ Sizes T N C κ (unmasked ∘ f) P) : PMF Prop) True).toReal

/-! ## The game with other tests -/
abbrev Tests := Run → Party → View → View → ℕ → Prop
/-- Run.step and host, with the tests as a parameter and with a table that always loads. -/
def step (tests : Tests) (s : Run) (i : Party) (r : Reply) : Code (Option (Message ⊕ Secrets) × Run) :=
  let ι := s.round i; let v := s.view i
  match v.take ι r with
  | none => pure (none, s)
  | some p => do
    let v' ← p
    if ¬ tests s i v v' ι then pure (none, { s with round := update s.round i 0 }) else
    let s := s.note i r
    if ι = 31 then pure (some (.inr (s.secrets T N C i v')), { s with round := update s.round i 32 }) else
    (fun u => let y := s.send T N C i (ι + 1) v' u; (some (.inl y.1), y.2)) <$> sample (unif Padded)
def under (tests : Tests) : Host (Forgery types) := let H := host T N C (fun _ => True) F
  { H with answer := fun
    | .inr (.inr (i, r)), (s, g, l) => if i ∉ honest N C then pure (none, s, g, l) else
        (fun | (some (.inl m), s) => (some m, s, g, l)
             | (some (.inr p), s) => (none, s, ⟨{ g.log with pub := p.table },
                 update g.state i ⟨p, fun _ => .idle, fun _ => none⟩, ()⟩, l)
             | (none, s) => (none, s, g, l)) <$> step T N C tests s i r
    | x, u => H.answer x u }
/-- The parties' tests, with Q in place of those on the reply to round ι. -/
def cut (ι : ℕ) (Q : Run → Party → View → View → Prop) : Tests := fun s i v v' n =>
  if n = ι then Q s i v v' else s.Passes T N C (fun _ => True) i v v' n
/-- The chance that all honest parties store and that Q holds. -/
def reach (tests : Tests) (p : Player T N F View) (Q : Made → Config (scheme F T N) → Prop) : ℝ :=
  (under T N C F tests).trial N C (ending T N F p) fun κ s => (∀ i ∈ honest N C, s.1.round i = 32) ∧ Q κ s.2.1

/-- The game in which no party masks the secrets in round 23. -/
def bare : Host (Forgery types) := let H := host T N C (fun _ => True) F
  { H with init := (fun y => (y.1, { y.2.1 with draws := unmasked ∘ y.2.1.draws }, y.2.2)) <$> H.init }
/-- A run, and then a signature with the nonce 0 under the vector s₁ that round 23 opened. -/
def reading (msg : Bytes) : Unit → Player T N F (Forgery types) := fun _ => do
  let v ← relay T N C F honestly
  let H (x : Bytes) : Code Out := call (Sum.inl (Oracle.H x))
  asks T N F do
    let ct := take 48 (← H ((← digest H v.table.pk msg) ++ w1Encode 0))
    pure ⟨⟨v.table.pk, committee T N⟩, msg, ⟨ct, scale (sampleInBall (← H ct)) (modq (pairOf v.opened).1), fun _ => false⟩⟩

/-! ## Three ways to cheat -/
/-- Adds δ to t, and returns the digits of the totals as the digit sums of the claims on t. -/
def falseSums (δ : Vec 6 Fq) : ℕ → View → Reply → Party → Reply
  | _, _, .sums y t x, _ => .sums y (t + δ) x
  | _, v, .digits J, _ => .digits fun d => match d.1 with
      | .key c => Checks.digit (∑ r, v.weights.2.1 c r * v.table.t r).valMinAbs d.2 | _ => J d
  | _, _, r, _ => r
/-- Reads the weights w of the coin ω first, adds to t a vector that the claims on t do not see, and returns ω in round 27. -/
def falseCoin (ω : Coin) (w : Weights layout) : ℕ → View → Reply → Party → Reply
  | _, _, .sums y t x, _ => .sums y (t + epsilon fun δ => δ ≠ 0 ∧ ∀ c, ∑ r, w.2.1 c r * δ r = 0) x
  | 27, _, .coin _, _ => .coin ω
  | _, _, r, _ => r
/-- Adds x to the points of party j, and takes its part out of the list of j. -/
def falseList (j : Party) (x : Point) : ℕ → View → Reply → Party → Reply
  | _, _, .sums y t e, i => .sums y t (if i = j then x else e)
  | _, v, .lists ω y, _ => .lists ω (update y j (y j - v.list x))
  | _, _, r, _ => r

/-! ## Claims -/
/-- One statement for each committee. -/
def Each (p : ∀ (_ _ : ℕ) (_ : Finset Party) (E : Evaluator), Primitives E → Prop) : Prop :=
  ∀ T N C E F, T ≤ N → N ≤ 128 → #C < T → (∀ c ∈ C, c.val < N) → p T N C E F
/-- With the parties' own tests, this is the game of the claims. -/
def Same : Prop := ∀ T N C (E : Evaluator) (F : Primitives E),
  under T N C F (fun s i v v' n => s.Passes T N C (fun _ => True) i v v' n) = host T N C (fun _ => True) F
/-- An honest run stores at all honest parties at least as often as both bits are 1 and the sizes pass, and this chance is
positive. The run takes 1,281 messages and six calls. -/
def Ends : Prop := Each fun T N C _ F => let A := ending T N F (relay T N C F honestly)
  0 < rate T N C (·.bit = 1) ∧ Counted T N C (fun _ => True) F A 6 1281 ∧ rate T N C (·.bit = 1) ≤
    (host T N C (fun _ => True) F).trial N C A fun κ s => (∀ i ∈ honest N C, s.1.round i = 32) ∧
      s.2.1.log.pub.t = image s.2.1.log.pub.A κ.s ∧ TrueShares T κ (honest N C) fun i => (State.secrets (s.2.1.state i)).share
/-- This chance is 1/11 or more, with or without the masks on the secrets. -/
def Often : Prop := ∀ T N C, T ≤ N → N ≤ 128 → #C < T → 1 / 11 ≤ rate T N C (·.bit = 1) ∧ 1 / 11 ≤ bareRate T N C
/-- An honest run ends in a true store, with the bounds on all groups, with chance 1/12 or more. -/
def Truly : Prop := Each fun T N C _ F => 1 / 12 ≤ (host T N C (fun _ => True) F).trial N C (ending T N F (relay T N C F honestly))
  fun κ s => s.1.stored.isSome ∧ TrueStore T N C F κ s.1 s.2.1
/-- The forger with unbounded time wins after such a run. -/
def Won : Prop := Each fun T N C _ F => ∀ msg, Counted T N C (fun _ => True) F (forging T N C F msg) 10 1281 ∧
  rate T N C (·.bit = 1) ≤ forge T N C (fun _ => True) F (forging T N C F msg)
/-- Without the test on the bits, a key that fails the key test is stored as often as it is drawn and the sizes pass. -/
def NoBits : Prop := Each fun T N C _ F => 0 < rate T N C (¬ KeyTest ·.s) ∧ rate T N C (¬ KeyTest ·.s) ≤
  reach T N C F (cut T N C 23 fun _ _ _ _ => True) (relay T N C F honestly) fun κ _ => ¬ KeyTest κ.s
/-- Without K6, a false t is stored. -/
def NoCheck : Prop := Each fun T N C _ F => ∀ δ ≠ 0, rate T N C (·.bit = 1) ≤
  reach T N C F (cut T N C 31 fun s _ v _ => s.Echo N C 31 v) (relay T N C F (falseSums δ))
    fun κ g => g.log.pub.t ≠ image g.log.pub.A κ.s
/-- If K6 leaves out the small rows, which carry the coins, a false t is stored. -/
def NoCoins : Prop := Each fun T N C _ F => ∀ ω, rate T N C (·.bit = 1) ≤
  reach T N C F (cut T N C 31 fun s _ v _ => s.Echo N C 31 v ∧
      ∑ j ∈ honest N C, v.check ((s.held j).1, (s.held j).2.1, 0, 0) + ∑ c ∈ C with c.val < N, v.commits c = 0)
    (do relay T N C F (falseCoin ω (← asks T N F (call (Sum.inr (Stream.claims ω))))))
    fun κ g => g.log.pub.t ≠ image g.log.pub.A κ.s
/-- Without the test that a party's own list stands at its place, a false share is stored. -/
def NoOwnList : Prop := Each fun T N C _ F => T ≤ #(honest N C) → ∀ j ∈ honest N C, ∀ x : Point, x.1 ≠ 0 → rate T N C (·.bit = 1) ≤
  reach T N C F (cut T N C 29 fun _ _ _ v' => v'.K5 T N) (relay T N C F (falseList j x))
    fun κ g => ¬ TrueShares T κ (honest N C) fun i => (State.secrets (g.state i)).share
/-- With more than T honest parties, no secrets at all then make the store true. -/
def NoSecrets : Prop := Each fun T N C _ F => T < #(honest N C) → ∀ j ∈ honest N C, ∀ x : Point, x.1 ≠ 0 → rate T N C (·.bit = 1) ≤
  (under T N C F (cut T N C 29 fun _ _ _ v' => v'.K5 T N)).trial N C (ending T N F (relay T N C F (falseList j x)))
    fun _ s => s.1.stored.isSome ∧ ∀ κ ∈ Made.law.support, ¬ TrueStore T N C F κ s.1 s.2.1
/-- Without the masks on the secrets, a forger with ten calls and no search wins. -/
def NoMasks : Prop := Each fun T N C _ F => ∀ msg, Counted T N C (fun _ => True) F (reading T N C F msg) 10 1281 ∧
  bareRate T N C ≤ (bare T N C F).chance N C (reading T N C F msg)
def Witnesses : Prop := Same ∧ Ends ∧ Often ∧ Truly ∧ Won
def Controls : Prop := Often ∧ NoCheck ∧ NoCoins ∧ NoOwnList ∧ NoSecrets ∧ NoMasks ∧ NoBits
end Graupel.Keygen.Whole.Control
