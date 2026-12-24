import RobustTables.Statement.Verified
import RobustTables.Proof.Rate.Plan
import MoulinTables.Proof.Honest.Often

/-! # Signatures but for the count of hints: the plan

A pass counts only if `c t₀` lies near the nonce on its grid, which a second gauge reads. On a sound end such a pass verifies, unless its attempt is not clean or the noise of honest code
on it is too wide. The number of attempts with wide noise is bounded in the run itself, since the keys of an attempt are drawn after its points are named. -/
noncomputable section
namespace RobustTables.Rate
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal bits)
open MoulinTables.Rate (Brief)
open scoped ENNReal
variable {p : Profile}

/-! ## The second gauge -/
def gain' (p : Profile) (key : Key) (x : Pair) (c : Chal) : ℝ≥0∞ := gain p key.2 x c * ind (NearLow key x c)
def worth' (p : Profile) (key : Key) (x : Pair) : ℝ≥0∞ := mean (given ballLaw Admitted) (gain' p key x)
/-- The walk adds the worths of the live positions, and 1 unless one passes with `c t₀` near the nonce. -/
def walk' (key : Key) (l : Listing p) (κ : Toss) (mu : Bytes) : List Position → ℕ → Reader p ℝ≥0∞
  | [], _ => pure 1
  | x :: rest, i => do
    let n : Nonce p.seeds ← see (.nonce x.attempt)
    (← pickAt key.1.2 l κ mu i x.commit).elim (pure 1) fun c => do
      let φ : Kit p.seeds ← see (.kit x.kit)
      if φ.Passes .three (index p.seeds (statistic key.2 n c + φ.mask)) then pure (worth' p key n.x + ind (¬ NearLow key n.x c))
      else (worth' p key n.x + ·) <$> walk' key l κ mu rest (i + 1)
/-- The rate. -/
def rate (key : Key) : ℝ≥0∞ := .ofReal (0.56 - lowMiss key)
def signGauge (p : Profile) (key : Key) (N : ℕ) : Gauge p :=
  ⟨fun x => 1 - worth' p key x, 1 - rate key, fun l => onList key l fun κ mu => walk' key l κ mu l.positions 0, 1 + stale N⟩
/-- The lists with no event whose pass has `c t₀` near the nonce. -/
def nearPassed (H : Bytes → Out) (key : Key) (V : Vault p) (B : Books p) : ℕ := B.lists.countP fun y => decide (∃ i,
  ((∃ k σ, y.2.2 = .signed i k σ) ∨ ∃ k, y.2.2 = .missed i k) ∧ ∃ x z j, Picked H key V y.1 i x z j ∧ NearLow key (V.nonces x.attempt).x (chalAt H key y.1 x z j))

/-! ## Noise -/
/-- The second part of the noise lies near the nonce on its grid, modulo `q`. -/
def Tight (x Y : Pair) : Prop := ∀ i, ∃ M : ℤ, |((Y.2 i - q * M : ℤ) : ℝ) - Row.three.step₂ * x.2 i| < 55600
/-- The sums of the noises over the panels. -/
def panelSum (a : Name) (y : p.Party → Pair) : Pair := (∑ j ∈ p.wide a 0, (y j).1, ∑ j ∈ p.narrow a 0, (y j).2)
/-- The sum `e` and the commitment come from noise that is not too wide. -/
def Shapely (X : Firm p) (A : Mat) (y : Stock) (n : Nonce p.seeds) : Prop := ∃ (Y : Pair) (d : List (Vec 6 Fq)), y.e = modq Y.1 - n.mask ∧ d.length = p.T₂ ∧
  d.sum = modq Y.2 + A.app n.mask ∧ y.w = committed X.digits A y.e d ∧ Brief Y ∧ Tight n.x Y
/-- The attempts given for lists on which the Commits `m` of honest code have wide noise. -/
def rough (X : Firm p) (key : Key) (V : Vault p) (B : Books p) (m : Name → p.Party → Sent) : ℕ :=
  B.given.countP fun y => decide (¬ Shapely X key.1.2 (X.stocked key.1.2 y.attempt (m y.attempt)) (V.nonces y.attempt))
/-- The attempts given for lists that are not clean. -/
def foul {X : Firm p} {σ : Type} (C : Finset p.Party) (N : X.Net σ) (B : Books p) (m : Name → p.Party → Sent) : ℕ :=
  B.given.countP fun y => decide (¬ Clean C N y.attempt (m y.attempt))

/-! ## The steps -/
def SignOk : Prop := ∀ (p : Profile) (key : Key) (N : ℕ), p.Ok → Usable key → KeyTest key.2 → stale N ≤ 1 → (signGauge p key N).Ok key N
/-- On a sound end the counts lie under the sum of the second gauge. -/
def BeneathSigns : Prop := ∀ (p : Profile) (C : Finset p.Party) (Q β n₁ N : ℕ) (H : Bytes → Out) (key : Key) (B : Books p) (K : Book p) (V : Vault p),
  Tidy Q β n₁ B → Ledger C Q β B K → (∀ y ∈ B.lists, y.2.2.Sound C H key V y.1 y.2.1) → B.events ≤ p.f → ∀ t ∈ (signGauge p key N).values C Q H K V,
    let r := rate key
    r * B.count Ending.tested + (1 - r + 1) * Q ≤ t + (nearPassed H key V B + (1 - r) * (p.f * max β n₁ + B.attempts.length + B.count Ending.skipped)) ∧
    r * B.count Ending.spent + (1 - r + 1) * Q ≤ t + (nearPassed H key V B + (1 - r) * B.attempts.length + p.f * max ((1 - r) * β) n₁ + B.count Ending.skipped)
/-- On a sound end such a pass verifies, unless its attempt is not clean or its noise is wide. -/
def Verifying : Prop := ∀ (p : Profile) (X : Firm p) (C : Finset p.Party) (σ : Type) (Q β n₁ : ℕ) (next : Books p → Turn p) (H : Bytes → Out) (key : Key) (B : Books p)
  (N : X.Net σ) (s : X.State) (m : Name → p.Party → Sent), Usable key → digitError X.digits p.T₂ ≤ 36000 → Tidy Q β n₁ B → Sound C next H key B N s m →
  ∀ k ∈ (fixed (V := fun _ => Out) H (B.verified key s.2.2)).support, nearPassed H key s.2.2 B ≤ k + foul C N B m + rough X key s.2.2 B m
/-- The noise of all members is rarely wide. The bound for a nonce holds for all named points. -/
def NoiseTails : Prop := ∀ (p : Profile) (X : Firm p) (ε F : ℝ) (C' : Finset p.Party) (ν : Shares → PMF Pair), X.Ok ε → #C' = p.f → X.Capped ν F →
  ∃ τ : Pair → ℝ≥0∞, mean Row.three.table τ ≤ .ofReal (wideLoss p * F ^ p.N) ∧ ∀ (m : Named X.R) (a : Name) (x : Pair),
    mean (each p.N fun j => ν (fun i => some (m.share₁ C' a x.1 j i).val, fun i => some (m.share₂ C' a x.2 j i).val))
      (fun y => ind ¬ (Brief (panelSum a y) ∧ Tight x (panelSum a y))) ≤ τ x
/-- A move that reads the keys of an attempt for the adversary or for an account comes after the points of the attempt are named. -/
def KeysLate {X : Firm p} (F : X.Front) : Bytes ⊕ X.Move → Prop
  | .inr (.keys a) | .inr (.judge _ (.sums a ..)) | .inr (.judge _ (.keys a _)) => F.names (some (.attempt a)) ≠ none | _ => True
/-- A run with a flag that holds while all such moves came late enough. -/
def flagged {X : Firm p} {α : Type} (C C' : Finset p.Party) (Q : ℕ) (key : Key) (A : X.Player α) : X.Whole (α × X.State × Prop) :=
  A.serve (fun x s => (fun r => (r.1, r.2, s.2 ∧ KeysLate s.1.1 x)) <$> (match x with
    | .inl z => (·, s.1) <$> lift (lift (call (R := Two (fun _ => Out) Table.Val) (.inl z))) | .inr x => move C C' Q key x s.1 :
      X.Whole (Two (fun _ => Out) Firm.Move.Reply x × X.State))) (({}, {}, {}), True)
/-- In the run of the coordinator the flag holds, the attempts given for lists are named, and the attempts that were made lie under the count of the books and the cap. -/
def InGoodTime : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ε : ℝ) (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key)
  (next : Books p → Turn p) (n : ℕ), X.Fine C C' ε → ∀ r ∈ (fixed (V := fun _ => Out) H (closed ν (flagged C C' Q key (together C Z Q next n)))).support,
    r.2.2 ∧ (∀ y ∈ r.1.1.given, r.2.1.1.names (some (.attempt y.attempt)) ≠ none) ∧ (r.1.1.given.map (·.attempt)).Nodup ∧
    {a | .attempt a ∈ r.2.1.2.1.desk.book.made}.encard ≤ r.1.1.tries ∧ r.1.1.tries ≤ Q
/-- Few attempts with wide noise are given for lists. -/
def FewRough : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ε F : ℝ) (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key)
  (next : Books p → Turn p) (n h h' m : ℕ), X.Fine C C' ε → (together C Z Q next n).Calls h h' m → X.Capped ν F →
  let μ := ends C Z C' Q H ν key next n
  mean μ (fun r => rough X key r.2.1.2.2 r.1.1 r.2.2) ≤ ENNReal.ofReal (wideLoss p * F ^ p.N) * mean μ (fun r => r.1.1.tries) + min (Q : ℝ≥0∞) (.ofReal (h' * ε))

end RobustTables.Rate
