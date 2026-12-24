import Ml87.Glaze.Centred.Game.Statement.Shifted
import Ml87.Glaze.Centred.Game.Proof.Plan
import Ml87.Glaze.Common.Tools.Same
-- A copy of `Glaze.Centred.Game.Proof.Generated.ShiftPlan` at the constants of ML-DSA-87.
/-! # The parts of the proof under a shifted key -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α : Type}

/-! ## The layers -/
section Layers
variable {O : Type} {RO : O → Type} {S : Scheme (types Γ) O RO}
/-- The game under a shifted key, for any layer. The parts of `V` are shown before the shift. -/
def lateGame (M : Model S) (C : Finset (Party Γ.ρ)) (start : Drawn Γ.ρ → Pair → (types Γ).Pub × (Party Γ.ρ → S.State) × S.Shared)
    (win : Goal S α) (pass : Deal Γ.ρ → Prop) (V : Finset (Party Γ.ρ)) (A : Shifter S α) : Prog O RO Prop := do
  let x ← sample (drawing (deal Γ.ρ))
  let (f, g) ← (A (early V C x)).serve (shifting M C (start x)) none
  g.elim (pure False) fun g => do pure ((← win f g) ∧ pass x.2.1)
/-- At most `q` oracle calls and `m` other moves. -/
def Moving (q m : ℕ) (A : Shifter S α) : Prop :=
  ∀ e, Law.Calls (Late.isOracle S) (A e) q ∧ Law.Calls (! Late.isOracle S ·) (A e) m
end Layers
def begun₂ (x : Drawn Γ.ρ) (w : Pair) : (types Γ).Pub × (Party Γ.ρ → (scheme₂ Γ).State) × Ideal Γ :=
  ((begun x w).1, fun i => ((begun x w).2 i, fun _ => none), {})
def begun₁ (x : Drawn Γ.ρ) (w : Pair) : (types Γ).Pub × (Party Γ.ρ → (scheme Γ).State) × (scheme Γ).Shared :=
  ((begun x w).1, (begun x w).2, fun _ => none)
variable (pass : Deal Γ.ρ → Prop) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ)
def late₃ (V : Finset (Party Γ.ρ)) (A : Shifter (scheme₃ Γ) (Forgery (types Γ))) : ℝ := let M := model₃ Γ n.Qa n.Qs Qr
  (world₃ Γ).Pr (lateGame M C begun₃ (M.unapproved 0) pass V A)
def late₂ (V : Finset (Party Γ.ρ)) (A : Shifter (scheme₂ Γ) (Forgery (types Γ))) : ℝ := let M := model₂ Γ n.Qa n.Qs Qr
  (world₂ Γ).Pr (lateGame M C begun₂ (M.unapproved 0) pass V A)
def late₁ (V : Finset (Party Γ.ρ)) (A : Shifter (scheme Γ) (Forgery (types Γ))) : ℝ := let M := model Γ n.Qa n.Qs
  (world Γ).Pr (lateGame M C begun₁ (M.unapproved 0) pass V A)
def latePlain (A : Shifter (scheme Γ) (Forgery (types Γ))) : ℝ :=
  (world Γ).Pr (lateGame (model Γ n.Qa n.Qs) C begun₁ plainWin pass C A)
/-- At most `q` oracle calls and `qM` steps. -/
def Stepping (A : Shifter (scheme Γ) α) : Prop :=
  ∀ e, Law.Calls (Late.isOracle _) (A e) n.q ∧ Law.Calls (· matches .inl (.step ..)) (A e) n.qM

/-! ## The game on attempts under a shifted key -/
section Core
variable (T : JointTest.Test)
abbrev CoreCall := T.Call ⊕ Pair
abbrev CoreReply : CoreCall T → Type := Two T.Reply fun _ => Option Public
abbrev OnLate := Prog (Bytes ⊕ CoreCall T) (Two (fun _ => Out) (CoreReply T))
/-- The adversary gets the matrix and the open values. It calls the hash and the game, and names the shift once. -/
abbrev Mover (α : Type) := Rho × Mat → T.Open → OnLate T α
def refusal : (x : T.Call) → T.Reply x | .inl _ => 0 | .inr x => x.2.refuse
abbrev CoreSt := ((ℕ → Option T.Slot) × ℕ) × List Bytes
variable (move : T.Known → Pair → T.Known) (move' : T.Open → Pair → T.Open) (N : JointTest.Test.Counts)
def coreHost (a : Rho × Mat) (d : T.Known × Pair) : (x : Bytes ⊕ CoreCall T) → Option Pair × CoreSt T →
    P (Two (fun _ => Out) (CoreReply T) x × Option Pair × CoreSt T)
  | .inl x, s => (·, s) <$> call x
  | .inr (.inl c), (none, s) => pure (refusal T c, none, s)
  | .inr (.inl c), (some w, s) => let κ := move d.1 w; let k : Key := (a, d.2 - w)
    (fun r => (r.1, some w, r.2)) <$> hostAll (T.signer κ (T.seen κ) N (pure k)) ⟨N.a, 64, 0⟩ k (.inr c) s
  | .inr (.inr w), (none, s) => pure (some (a, image a.2 (d.2 - w)), some w, s)
  | .inr (.inr _), (some w, s) => pure (none, some w, s)
def playLate (deal : PMF (T.Known × Pair)) (A : Mover T α) : P (α × (Rho × Mat) × (T.Known × Pair) × Option Pair × CoreSt T) := do
  let a ← sample (Common.unif (Rho × Mat)); let d ← sample deal
  let r ← (A a (T.seen d.1)).serve (coreHost T move N a d) (none, (fun _ => none, 0), [])
  pure (r.1, a, d, r.2)
def forgeryLate (deal : PMF (T.Known × Pair)) (pass : T.Known × Pair → Prop) (A : Mover T (Bytes × Sig)) : ℝ := Pr do
  let ((msg, s), a, d, w, st) ← playLate T move N deal A
  w.elim (pure False) fun w => do pure ((← accepts call 75 (Key.pub (a, d.2 - w)).pk msg s) ∧ msg ∉ st.2 ∧ pass d)
def failedLate (deal : PMF (T.Known × Pair)) (pass : T.Known × Pair → Prop) (A : Mover T α) : ℝ := Pr do
  let r ← playLate T move N deal A
  pure ((∃ a z, r.2.2.2.2.1.1 a = some z ∧ z.FailedAtPick) ∧ pass r.2.2.1)
abbrev SimSt := ((ℕ → Option T.Plan) × ℕ) × List Bytes × KeyOnly.Table
def simLate (o : T.Open) (a : Rho × Mat) (key : Pair → Common.Vec 8 Fq) : (x : Bytes ⊕ CoreCall T) → Option (Public × T.Open) × SimSt T →
    P (Two (fun _ => Out) (CoreReply T) x × Option (Public × T.Open) × SimSt T)
  | .inl x, s => (·, s) <$> read s.2.2.2 x
  | .inr (.inl c), (none, s) => pure (refusal T c, none, s)
  | .inr (.inl c), (some y, s) => (fun r => (r.1, some y, r.2)) <$> simHost (T.bare y.2 N) y.1 (.inr c) s
  | .inr (.inr w), (none, s) => pure (some (a, key w), some ((a, key w), move' o w), s)
  | .inr (.inr _), (some y, s) => pure (none, some y, s)
def forgerLate (A : Mover T (Bytes × Sig)) (o : T.Open) (a : Rho × Mat) (key : Pair → Common.Vec 8 Fq) : P (Option Public × Bytes × Sig) :=
  (fun r => (r.2.1.map (·.1), r.1)) <$> (A a o).serve (simLate T move' N o a key) (none, (fun _ => none, 0), [], fun _ => none)
variable {T} in
def Mover.Calls (A : Mover T α) (q m : ℕ) : Prop := ∀ a o, Law.Calls Sum.isLeft (A a o) q ∧ Law.Calls Sum.isRight (A a o) m
end Core
/-- Forgery under the shifted key, beside the simulator. -/
def keyOnlyLate {K : Type} (deal : PMF (K × Pair)) (B : K → Rho × Mat → (Pair → Common.Vec 8 Fq) → P (Option Public × Bytes × Sig)) : ℝ := Pr do
  let a ← sample (Common.unif (Rho × Mat)); let d ← sample deal
  let (k, msg, s) ← B d.1 a fun w => image a.2 (d.2 - w)
  k.elim (pure False) fun k => accepts call 75 k.pk msg s
variable (U : PieceSet Γ.ρ) (j : Party Γ.ρ)
def simulatingLate (o : Deal Γ.ρ) (K : PairKeys Γ.ρ) : (x : Late (scheme Γ)) →
    Option (Public × Deal Γ.ρ) × Log (scheme Γ) × (Party Γ.ρ → Ledger Γ) × Sim Γ →
    OnLate (Γ.test U n.Z) (Late.Reply _ x × Option (Public × Deal Γ.ρ) × Log (scheme Γ) × (Party Γ.ρ → Ledger Γ) × Sim Γ) :=
  let run (y : Public × Deal Γ.ρ) (x : Move (scheme Γ)) (s) : OnLate (Γ.test U n.Z) _ := (simulating U n.Z j n.Qa n.Qs y.1 y.2 K x s).via fun
    | .inl z => call (R := Two (fun _ => Out) (CoreReply (Γ.test U n.Z))) (.inl z)
    | .inr c => call (R := Two (fun _ => Out) (CoreReply (Γ.test U n.Z))) (.inr (.inl c))
  fun
  | .inl x, (none, s) => idle (fun z => (fun r => (r.1, none, r.2)) <$> run (0, o) (.oracle z) s) (none, s) x
  | .inl x, (some y, s) => (fun r => (r.1, some y, r.2)) <$> run y x s
  | .inr w, (none, s) => do
    let k : Public := (← call (R := Two (fun _ => Out) (CoreReply (Γ.test U n.Z))) (.inr (.inr w))).getD 0
    let o := shift o w; let pub := (k, o.estimate ∅)
    pure (some (pub, fun i => if i ∈ U.1 then some (dealt k o K i) else none), some (k, o), ⟨pub, U.1.toList.map .corrupt⟩, s.2)
  | .inr _, g => pure (none, g)
/-- The adversary of the game on attempts, from one that has corrupted `U`. -/
def simulateLate (A : Shifter (scheme Γ) (Forgery (types Γ))) : Mover (Γ.test U n.Z) (Bytes × Sig) := fun a o => do
  let K ← sample (Common.unif _)
  let (f, _) ← (A (early U.1 U.1 (a, o, K))).serve (simulatingLate n U j o K) (none, ⟨0, []⟩, fun _ => {}, {})
  pure (f.msg, f.sig)

/-! ## The parts -/
/-- The figures bound what they name. -/
structure Fitting (Γ : Setting) (n : Numbers) : Prop where
  row : Γ.ρ ∈ rows
  sized : Γ.Δ.OnRows
  chances : ∀ t, Chances (Γ.row t) Γ.R n.Z n.tail n.fail n.long
  covers : Γ.Covered n.Z n.spill
  order : 2 ≤ n.α ∧ n.α ≤ 2 ^ 28 ∧ 0 < n.L
/-- **The argument realizes the board.** -/
def ArguesLate : Prop := ∀ (Γ : Setting) pass (C : Finset (Party Γ.ρ)) (n : Numbers) Qr V A, Γ.ρ ∈ rows → Γ.Δ.OnRows → Γ.R.Tame → Moving n.q n.qM A →
  late₃ pass C n Qr V A ≤ late₂ pass C n Qr V (extracting' C n Qr A) + proofLoss n Γ.ρ.N ∧
  Moving n.extracted.q n.extracted.qM (extracting' C n Qr A)
/-- **The pool realizes the check.** -/
def RealizesLate : Prop := ∀ (Γ : Setting) pass (C : Finset (Party Γ.ρ)) (n : Numbers) Qr V A, Γ.ρ ∈ rows → Γ.Δ.OnRows → #C < Γ.ρ.T → Moving n.q n.qM A →
  late₂ pass C n Qr V A ≤ late₁ pass C n V (realize' C n Qr A) + poolLoss n Qr Γ.ρ.N ∧ Stepping n.realized (realize' C n Qr A)
def EachLate (claim : ∀ (Γ : Setting) (_ : Deal Γ.ρ → Prop) (_ : Numbers) (_ : Finset (Party Γ.ρ)) (_ : PieceSet Γ.ρ) (_ : Party Γ.ρ)
    (_ : Shifter (scheme Γ) (Forgery (types Γ))), Prop) : Prop :=
  ∀ Γ pass n C U j A, Fitting Γ n → C ⊆ U.1 → Stepping n A → claim Γ pass n C U j A
/-- **The parties of `U` outside `C` may be run by the adversary.** -/
def FilledLate : Prop := EachLate fun _ pass n C U _ A => late₁ pass C n U.1 A ≤ latePlain pass U.1 n (fill' C n A)
/-- **The calls of the simulator of sessions**, and the forger as the simulator of attempts around it. -/
def CallingLate : Prop := EachLate fun Γ _ n C U j A => (simulateLate n U j (fill' C n A)).Calls n.calls n.moves ∧
  ∀ o a key, (forger' C n U j A o a key).Same (forgerLate (Γ.test U n.Z) shift n.counts (simulateLate n U j (fill' C n A)) o a key) ∧
    Law.Calls (fun _ => true) (forger' C n U j A o a key) (n.calls + (64 * (n.L + 1) + 2) * n.Qa)
/-- **Sessions reduce to the game on attempts.** -/
def SessionsLate : Prop := EachLate fun Γ pass n C U j A =>
  let B := fill' C n A; let T := Γ.test U n.Z
  latePlain pass U.1 n B ≤
    3 * n.calls ^ 2 / 2 ^ 513 + (Γ.ρ.m + 1 + Γ.ρ.m.choose 2) * n.calls / 2 ^ 256 + n.Qa * (Γ.ρ.m * n.long) +
    forgeryLate T shift n.counts (keyed Γ.ρ) (pass ·.1) (simulateLate n U j B) +
    ∑ l ∈ U.1ᶜ, failedLate T shift n.counts (keyed Γ.ρ) (pass ·.1) (simulateLate n U l B)
/-- The premises on the shift: all but a part `β` of the matrices make each passing deal good, under each shift. -/
structure Moves (T : JointTest.Test) (move : T.Known → Pair → T.Known) (move' : T.Open → Pair → T.Open) (good : T.Known → Key → Prop)
    (deal : PMF (T.Known × Pair)) (pass : T.Known × Pair → Prop) (β : ℝ) : Prop where
  seen : ∀ κ w, T.seen (move κ w) = move' (T.seen κ) w
  good : ∃ even : Rho × Mat → Prop, (mean (Common.unif _) fun a => ind ¬ even a).toReal ≤ β ∧
    ∀ a, ∀ d ∈ deal.support, ∀ w, even a → pass d → good (move d.1 w) (a, d.2 - w)
/-- **Forgery on attempts reduces to forgery beside the simulator.** -/
def ForgesLate : Prop := ∀ (T : JointTest.Test) move move' (t : T.Team → T.Entries → Chal → PMF (T.Toss × ℤ)) (s β : ℝ) (good : T.Known → Key → Prop)
  (n : Figures) (N : JointTest.Test.Counts) (deal : PMF (T.Known × Pair)) (pass : T.Known × Pair → Prop) (A : Mover T (Bytes × Sig)) (q m : ℕ),
  JointTest.Test.Meets { T with tilted := t } good n → 0 ≤ s → (∀ B e c, Fit c → statDist (t B e c) (T.tilted B e c) ≤ s) → 0 < N.L →
  Moves T move move' good deal pass β → A.Calls q m →
  forgeryLate T move N deal pass A ≤ β + freshTerm n N q m + N.a * n.k ^ n.h * n.tail +
    (n.Z * n.k ^ n.h) ^ N.a * n.M ^ (N.s / n.α) * (loopFactor n N.L ^ N.a *
      (keyOnlyLate (deal.map fun d => (T.seen d.1, d.2)) (forgerLate T move' N A) + N.a * s +
        (q + 2 ^ 8 * (N.L + 2) * m + 4) ^ 2 / 2 ^ 513)) ^ (1 - 1 / n.α)
/-- **Failure at the pick.** -/
def FailsLate : Prop := ∀ (T : JointTest.Test) move move' (t : T.Team → T.Entries → Chal → PMF (T.Toss × ℤ)) (β : ℝ) (good : T.Known → Key → Prop)
  (n : Figures) (N : JointTest.Test.Counts) (deal : PMF (T.Known × Pair)) (pass : T.Known × Pair → Prop) (α : Type) (A : Mover T α) (q m : ℕ) (ε : ℝ),
  JointTest.Test.Meets { T with tilted := t } good n → Moves T move move' good deal pass β → A.Calls q m → 0 ≤ ε →
  (∀ κ k, good κ k → ∀ A, ∃ φ : T.Twist → Chal → ℝ≥0∞, ∀ c, Fit c →
    (∀ tw w, T.failing κ k A (T.watched A) tw c w ≤ .ofReal n.k * inside w * φ tw c) ∧
    mean (T.toss A) (fun ω => φ (T.twist A ω) c) ≤ .ofReal ε) →
  failedLate T move N deal pass A ≤ β + freshTerm n N q m + N.a * n.k ^ 2 * ε
/-- **The end.** -/
def EndsLate : Prop := ∀ (Γ : Setting) (U : PieceSet Γ.ρ) (Z : ℝ) N (A : Mover (Γ.test U Z) (Bytes × Sig)) (B : Forger Γ),
  Γ.ρ ∈ rows → Γ.ρ.T < Γ.ρ.N → (∀ o a key, (B o a key).Same (forgerLate (Γ.test U Z) shift N A o a key)) →
  keyOnlyLate (shownDeal U) B ≤ lattices U B
/-- **The parts give the claim.** This also holds the premises of the core for the rests of hidden parties alone, and the figures. -/
def ShiftJoin : Prop := ArguesLate → RealizesLate → FilledLate → CallingLate → SessionsLate → ForgesLate → FailsLate → EndsLate → Shifted

end Glaze.Game.Generated
