import Ml87.Glaze.Joined.Proof.Session.Tie
-- A copy of `Glaze.Joined.Proof.Session.Plan` at the constants of ML-DSA-87.
/-! # Sessions: the steps -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting}

/-- On each path that can occur, the calls cost at most `n`. -/
def Costs {Q α : Type} {R : Q → Type} (c : Q → ℕ) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, n => ∀ b ∈ p.support, Costs c (k b) n
  | .ask x k, n => c x ≤ n ∧ ∀ r, Costs c (k r) (n - c x)
/-- The new points of typed oracles that a call can add to a table in the open. -/
def Inner.cost : Inner Γ → ℕ
  | .ora _ | .act _ (.ora _) | .act _ (.commit ..) => 1
  | .act _ (.respond ..) => Γ.ρ.N
  | _ => 0
abbrev Result (Γ : Setting) := Forgery (types Γ) × Top Γ
/-- No run approved the message for the key. -/
def Unsigned (k : Public) (r : Result Γ) : Prop := ∀ i run x, r.2.1.Started i run (.sign x) → x.share = holding k → x.msg ≠ r.1.msg
variable (n : Numbers) (U : PieceSet Γ.ρ) (B : Adversary (scheme Γ) (Forgery (types Γ)))
abbrev passing (Γ : Setting) : PMF (Deal Γ.ρ) := given (deal Γ.ρ) Γ.Δ.pass
abbrev Keys (Γ : Setting) := Party Γ.ρ → Party Γ.ρ → B32
/-- The real run with its watch. -/
def watchedRun : OnHashes Γ (Result Γ × Watch Γ × Public) := do
  let a ← sample (Common.unif (Rho × Mat)); let d ← sample (passing Γ); let K ← sample (Common.unif (Keys Γ))
  let k := (keyOf d a).pub
  let r ← (outer U n.Qa n.Qs k B d K).serve (watched U k) (real₀ k d K, watch₀ U K)
  pure (r.1, r.2.2, k)
def cleanWin : ℝ := (world Γ).Pr do
  let r ← watchedRun n U B
  pure ((← accepts (world Γ).hash 75 r.2.2.pk r.1.1.msg r.1.1.sig) ∧ Unsigned r.2.2 r.1 ∧ r.2.1.stop = none)
def stopped (c : Cause Γ) : ℝ := (world Γ).Pr ((·.2.1.stop = some c) <$> watchedRun n U B)
variable (g : Bytes → Out) (j : Party Γ.ρ)
/-- The mean over matrix, deal and keys. -/
def overKeys (φ : Deal Γ.ρ → Rho × Mat → Keys Γ → ℝ≥0∞) : ℝ≥0∞ :=
  mean (Common.unif (Rho × Mat)) fun a => mean (passing Γ) fun d => mean (Common.unif (Keys Γ)) fun K => φ d a K
def leftRun (d : Deal Γ.ρ) (a : Rho × Mat) (K : Keys Γ) : PMF (Result Γ × LeftSt Γ) :=
  lawWith (leftHost U g d a j) (outer U n.Qa n.Qs (keyOf d a).pub B d K) (left₀ U d a K)
def nowRun (d : Deal Γ.ρ) (a : Rho × Mat) (K : Keys Γ) : PMF (Result Γ × NowSt U n.Z) :=
  lawWith (nowHost U n.Z g n.counts d a j K) (outer U n.Qa n.Qs (keyOf d a).pub B ((Γ.test U n.Z).seen d) K) (now₀ U n.Z)
def plainRun (d : Deal Γ.ρ) (a : Rho × Mat) (K : Keys Γ) : PMF (Result Γ × PlainSt U n.Z) :=
  lawWith (plainHost U n.Z g n.counts d a j K) (outer U n.Qa n.Qs (keyOf d a).pub B ((Γ.test U n.Z).seen d) K) (plain₀ U n.Z)
def LeftWin (k : Public) (r : Result Γ × LeftSt Γ) : Prop :=
  acc g k.pk r.1.1.msg r.1.1.sig ∧ Unsigned k r.1 ∧ r.2.1.1.2.stop = none
def CoreWin {Z : ℝ} (k : Public) (f : Forgery (types Γ)) (c : Core U Z) : Prop := acc g k.pk f.msg f.sig ∧ f.msg ∉ c.2
/-- The two games on blocks, as programs. -/
def forging : P Prop := do
  let ((msg, s), k, _, l) ← (Γ.test U n.Z).play n.counts (given (keyed Γ.ρ) (Passed Γ)) (simulate U n.Z j n.Qa n.Qs B)
  pure ((← accepts call 75 k.pub.pk msg s) ∧ msg ∉ l)
def failing : P Prop := do
  let r ← (Γ.test U n.Z).play n.counts (given (keyed Γ.ρ) (Passed Γ)) (simulate U n.Z j n.Qa n.Qs B)
  pure (∃ b p z m, r.2.2.1.blocks b = some (p, z) ∧ (Γ.test U n.Z).FailedAtPick p m (z m))

/-- A step for all settings on rows of the table, sets `U` and adversaries. -/
def All (claim : ∀ (Γ : Setting) (_ : Numbers) (_ : PieceSet Γ.ρ) (_ : Adversary (scheme Γ) (Forgery (types Γ))), Prop) : Prop :=
  ∀ Γ n U B, Γ.Fits n → claim Γ n U B
/-- The adversary under the control layer adds at most `calls` points. -/
def Cheap : Prop := ∀ k d K, Costs Inner.cost (outer U n.Qa n.Qs k B d K) n.calls

/-- A win comes with no stop, or after one of the causes. -/
def Split : Prop := All fun Γ n U B => (model Γ n.Qa n.Qs).adv (world Γ).env U.1 plainWin B ≤ cleanWin n U B +
  stopped n U B .coll + stopped n U B .off + stopped n U B .hit + ∑ l ∈ U.1ᶜ, stopped n U B (.fail l)
/-- A bound under each function in place of the hash, with early reads and an explicit table, bounds the real chance. -/
def Lift : Prop := All fun _ n U B => ∀ j (p : P Prop) (e : ℝ), 0 ≤ e →
  ((∀ g, overKeys (fun d a K => mean (leftRun n U B g j d a K) fun r => ind (LeftWin g (keyOf d a).pub r)) ≤
    fixed (V := fun _ => Out) g p True + .ofReal e) → cleanWin n U B ≤ Pr p + e) ∧
  ∀ c, (∀ g, overKeys (fun d a K => mean (leftRun n U B g j d a K) fun r => ind (r.2.1.1.2.stop = some c)) ≤
    fixed (V := fun _ => Out) g p True + .ofReal e) → stopped n U B c ≤ Pr p + e
def Collides : Prop := All fun _ n U B => Cheap n U B → stopped n U B .coll ≤ n.calls ^ 2 / 2 ^ 508
/-- A false total rarely fits the link. -/
def Offs : Prop := All fun _ n U B => stopped n U B .off ≤ n.Qa / (prime : ℝ) ^ 4
def Counting : Prop := Each fun Γ n C U _ A => Cheap n U (fill (model Γ n.Qa n.Qs) C A)
/-- The kinds of moves. -/
def kind : Move (scheme Γ) → ℕ
  | .oracle _ | .corrupt _ | .step _ _ (.inl _) | .step _ _ (.inr (.ready _)) => 0
  | .ideal .. => 1 | .step _ _ (.inr (.join ..)) => 2 | .step _ _ (.inr (.commit ..)) => 3 | .step _ _ (.inr (.reveal ..)) => 4
  | .step _ _ (.inr (.score ..)) => 5 | .step _ _ (.inr (.prove ..)) => 6 | .step _ _ (.inr (.answer ..)) => 7
/-- The moves of one kind keep an invariant. -/
def SaneAt (m : ℕ) : Prop := ∀ (Γ : Setting), Γ.OnLines →
  ∀ (U : PieceSet Γ.ρ) Z j g N d a K x, kind x = m → KeepsSane U Z j g N d a K x
def TieAt (m : ℕ) : Prop := ∀ (Γ : Setting), Γ.OnLines →
  ∀ (U : PieceSet Γ.ρ) Z j g N d a K K' x, kind x = m → KeepsTie U Z j g N d a K K' x
/-- From the real run to the simulator over cells that are drawn at once. -/
def Middle : Prop := All fun Γ n U B => ∀ g j d a K K',
  mean (leftRun n U B g j d a (mixed U K K')) (fun r => ind (LeftWin g (keyOf d a).pub r)) ≤
    mean (nowRun n U B g j d a K) (fun r => ind (CoreWin U g (keyOf d a).pub r.1.1 r.2.2.1.1)) ∧
  mean (leftRun n U B g j d a (mixed U K K')) (fun r => ind (r.2.1.1.2.stop = some (.fail j))) ≤
    mean (nowRun n U B g j d a K) (fun r => ind (Failed r.2.2.1.1)) ∧
  mean (leftRun n U B g j d a (mixed U K K')) (fun r => ind (r.2.1.1.2.stop = some .hit)) ≤
    mean (nowRun n U B g j d a K) (fun r => ind (Hit U n.Z K' r.2)) + ind ¬ Lone U (mixed U K K')
/-- Cells may be drawn when they are read. -/
def Late : Prop := All fun Γ n U B => ∀ g j d a K (φ : Result Γ → Core U n.Z → ℝ≥0∞),
  mean (nowRun n U B g j d a K) (fun r => φ r.1 r.2.2.1.1) = mean (plainRun n U B g j d a K) fun r => φ r.1 r.2.2.1
/-- Hidden seeds and keys are rarely met. -/
def Hidden : Prop := All fun Γ n U B => Cheap n U B → ∀ g j d a K,
  mean (Common.unif (Keys Γ)) (fun K' => mean (nowRun n U B g j d a K) (fun r => ind (Hit U n.Z K' r.2)) + ind ¬ Lone U (mixed U K K')) ≤
    .ofReal ((Γ.ρ.m + 1 + Γ.ρ.m.choose 2) * n.calls / 2 ^ 256)
/-- The middle layer on plain draws is the simulator of the statement, over the game on blocks. -/
def Plain : Prop := All fun _ n U B => ∀ g j,
  overKeys (fun d a K => mean (plainRun n U B g j d a K) fun r => ind (CoreWin U g (keyOf d a).pub r.1.1 r.2.2.1)) =
    fixed (V := fun _ => Out) g (forging n U B j) True ∧
  overKeys (fun d a K => mean (plainRun n U B g j d a K) fun r => ind (Failed r.2.2.1)) =
    fixed (V := fun _ => Out) g (failing n U B j) True

end Glaze.Game.Joined.Sess
