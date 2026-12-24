import Graupel.Keygen.Joins.Statement.Engine
import Graupel.Keygen.Whole.Proof.Plan
/-! # Key generation before any later game: the runs, and the steps of the proof -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins
open Classical Finset Function Common _root_.Graupel.Keygen.Joins
open Checks (P')
open Tamper (away Short)
open scoped ENNReal

/-! ## A run on fixed draws -/
variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {D α : Type} (F : After D α)
abbrev Stage := Option Names × Run × Rest F
/-- noted, with the value a added to the share. -/
def raisedNote (a : RQ) (i : Party) (ι : ℕ) (d : D) (y : Option (Message ⊕ Secrets) × Run) (u : Rest F) : Rest F := match y.1 with
  | some (.inl _) => if ι = 28 then (update u.1 i (some ((y.2.secrets T N C i (y.2.view i)).share + a)), u.2) else u
  | some (.inr p) => (u.1, u.2.1.getD d, F.store ⟨inside N { p with share := p.share + a }, u.1, u.2.1.getD d⟩ u.2.2)
  | none => u
def fixed (w : Held) (lift : Party → RQ) : (x : Call F ⊕ Names) → Stage F → Code (Tamper.Named (Call.Ans F) Names x × Stage F)
  | .inr σ, (n, s, g) => pure ((), if n.isSome then (n, s, g) else (some σ, { s with round := fun _ => 22 }, g))
  | .inl (.inr (.inr (i, r, d))), (n, s, g) => if i ∉ honest N C then pure (none, n, s, g) else
      (fun y => (y.1.bind Sum.getLeft?, n, { y.2 with held := 0 }, raisedNote T N C F (lift i) i (s.round i) d y g)) <$>
        (s.holding N C n w).step T N C loads i r
  | .inl x, (n, u) => (fun r => (r.1, n, r.2)) <$> (host T N C loads F).answer x u
def firstRest : Rest F := (fun _ => none, none, F.init)
variable (A : Adversary T N C loads F)
/-- Whether A wins, and the last state with the shares in it. -/
def program (w : Held) (s : Run) (lift : Party → RQ) : Code (Prop × Run) := do
  let r ← (A ()).serve (fixed T N C loads F w lift) (none, s, firstRest F)
  pure (← (host T N C loads F).last r.1 r.2.2, r.2.2.1.holding N C r.2.1 w)
def outcome (t : Answers) (L : Lead) (ω : Fin 4 → Coin) (R : Others) (lift : Party → RQ) : PMF (Prop × Run) :=
  (lawWith (ro dist) (program T N C loads F A (L.whole ω R) (L.start N C R) lift) t).map Prod.fst
/-- The mean of φ over all draws and the real run. -/
def overall (φ : Made → Draw → (Fin 4 → Coin) → Others → Prop × Run → ℝ≥0∞) : ℝ≥0∞ :=
  mean Made.law fun κ => mean Draw.law fun f => mean (unif (Fin 4 → Coin)) fun ω => mean Others.law fun R =>
    mean (outcome T N C loads F A (fun _ => none) (real κ f) ω R 0) (φ κ f ω R)
/-- The order holds at the start and after each answer, and so at the end, and it gives Settled. -/
def Orders : Prop := ∀ T N C loads (D α : Type) (F : After D α), Fit T N C →
  (∀ (L : Lead) R w t, Orderly T N C loads ((L.start N C R).holding N C none w) t) ∧
  (∀ w lift x (u : Stage F × Answers), Orderly T N C loads (u.1.2.1.holding N C u.1.1 w) u.2 →
    (u.1.1 = none → ∀ j, u.1.2.1.round j = 21) → ∀ r ∈ (under (ro dist) (fixed T N C loads F w lift) x u).support,
      Orderly T N C loads (r.2.1.2.1.holding N C r.2.1.1 w) r.2.2 ∧ (r.2.1.1 = none → ∀ j, r.2.1.2.1.round j = 21) ∧
      ∀ z a, u.2 z = some a → r.2.2 z = some a) ∧
  (∀ A (L : Lead) ω R lift t, ∀ r ∈ (lawWith (ro dist) (program T N C loads F A (L.whole ω R) (L.start N C R) lift) t).support,
    Orderly T N C loads r.1.2 r.2 ∧ (r.1.1 → r.1.2.stored.isSome) ∧ (∀ z a, t z = some a → r.2 z = some a) ∧
    r.1.2.draws = (L.start N C R).draws ∧ r.1.2.streams = (L.start N C R).streams ∧ ∃ σ, r.1.2.held = handed N C σ (L.whole ω R)) ∧
  ∀ s t, Orderly T N C loads s t → s.stored.isSome → Settled T N C s t (s.at N C 31)

/-! ## The run on stand-ins -/
/-- The shares on the view of round 31, with lift added. -/
def sharesAt (lift : Party → RQ) (s : Run) (j : Party) : RQ := (s.secrets T N C j (s.at N C 31)).share + lift j
/-- The shares x of each T honest parties give the opening key. -/
def Opening (κ : Made) (x : Party → RQ) : Prop := ∀ U ⊆ honest N C, #U = T → ∑ j ∈ U, lagrange U j • x j = ringElement κ.ok
/-- The chance of a win on stand-ins with a fine table and true shares. -/
def worth (P : Public) (κ : Made) (X : Tuple) : ℝ≥0∞ := mean Others.law fun R =>
  mean (outcome T N C loads F A P.planted (standing P κ X) P.coin R (lifted C κ)) fun r =>
    ind (r.1 ∧ Fine P κ X R (r.2.at N C 31) ∧ Opening T N C κ (sharesAt T N C (lifted C κ) r.2))

/-! ## The ideal game after the choice -/
/-- The ideal game answers the reduction's calls, and the private streams go to the table. -/
def below (K : Party × Party → Key) : (x : Ideal.Call F ⊕ Stream) → Ideal.Stage D × F.S →
    Code (Two (Ideal.Call.Ans F) Stream.Ans x × Ideal.Stage D × F.S)
  | .inl x, u => onOracle (Ideal.answer T N C F call K x u)
  | .inr z, u => (·, u) <$> call (Sum.inr z)
/-- The chance of a win from the state after the choice, for the keys K of pairs. -/
def afterChoice (P : Public) (κ : Made) (I : Whole.Ideal) (R : Others) (K : Party × Party → Key) : ℝ≥0∞ :=
  let kit := chosenKit P κ I R
  mean (lawWith (ro dist) (do
    let r ← ((A ()).serve (toIdeal T N C loads F).host (kit, false, kit.lead.start N C R)).serve (below T N C F K)
      (.naming (chosenKeys P κ I), F.init)
    (r.2.1.Passes T N C ∧ ·) <$> onOracle (F.last r.1.1 r.2.2)) P.opened) fun r => ind r.1

/-! ## The steps -/
/-- A makes at most n calls of any kind. -/
def Within (n : ℕ) : Prop := Law.Calls (fun _ => true) (A ()) n
def Front : Prop := ∀ T N C loads (D α : Type) (F : After D α) A, Fit T N C →
  .ofReal (forge T N C loads F A) = overall T N C loads F A fun _ _ _ _ r => ind r.1
def Plants : Prop := ∀ T N C loads (D α : Type) (F : After D α) A φ, overall T N C loads F A φ =
  mean Public.law fun P => mean Made.law fun κ => mean Draw.law fun f => mean Others.law fun R =>
    mean (outcome T N C loads F A P.planted (real κ f) P.coin R 0) (φ κ f P.coin R)
def MacCheck : Prop := ∀ T N C loads (D α : Type) (F : After D α) A, Fit T N C →
  overall T N C loads F A (fun κ f ω R r => ind (FalseRow N C (real κ f) ω R r.2)) ≤ .ofReal (1 / P' ^ 3)
def FormCheck : Prop := ∀ T N C loads (D α : Type) (F : After D α) A n, Fit T N C → Within T N C loads F A n →
  overall T N C loads F A (fun κ f ω R r => ind (FalseForm N C (real κ f) ω R r.2)) ≤ .ofReal (1 / P' ^ 3 + n / P' ^ 12)
def ItemCheck : Prop := ∀ T N C loads (D α : Type) (F : After D α) A n, Fit T N C → Within T N C loads F A n →
  overall T N C loads F A (fun κ f ω R r => ind (FalseItem T N C (real κ f) ω R r.2)) ≤
    .ofReal (2 ^ (-136.26 : ℝ) + 2 ^ (-133.88 : ℝ) + 2 * n / P' ^ 12)
/-- A true upload gives shares that give the opening key. -/
def Opens : Prop := ∀ T N C (κ : Made) f ω R s, Fit T N C → ¬ (uploaded T N C (real κ f) ω R s (s.at N C 31)).False T →
  Opening T N C κ (sharesAt T N C 0 s)
def Mirrors : Prop := ∀ T N C loads (D α : Type) (F : After D α) A (P : Public) (κ : Made) f R (G : View → (Party → RQ) → Prop),
  Fit T N C → κ.bit = 1 →
  mean (outcome T N C loads F A P.planted (real κ f) P.coin R 0)
      (fun r => ind (r.1 ∧ (r.2.at N C 31).coin = P.coin ∧ G (r.2.at N C 31) (sharesAt T N C 0 r.2))) ≤
    mean (outcome T N C loads F A P.planted (standing P κ (tuple P κ.value f)) P.coin R (lifted C κ))
      fun r => ind (r.1 ∧ G (r.2.at N C 31) (sharesAt T N C (lifted C κ) r.2))
def IdealRun : Prop := ∀ T N C loads (D α : Type) (F : After D α) A P κ (I : Whole.Ideal), Fit T N C →
  (∀ k, |I.prepared.centre k| ≤ 1 / 2) → I.Close κ.value → (∀ g : Group, g.Seed → I.prepared.rests g = 0 ∧ I.hard g = 0) →
  worth T N C loads F A P κ I.tuple ≤
    mean Others.law fun R => mean (unif (Party × Party → Key)) fun K => afterChoice T N C loads F A P κ I R K
/-- A uniform coin against a uniform ρ, the seed of seeds, and the coin given both. -/
def Spreads : Prop := ∀ G : Key → Key → Coin → ℝ≥0∞,
  mean (unif Coin) (fun ω => G (ω.bytes 10) (ω.bytes 12) ω) ≤ .ofReal (1 + 2 ^ (-160 : ℝ)) * mean (unif Key) fun ρ =>
    mean (Keygen.Joins.seeds ρ) fun s => mean (given (unif Coin) fun ω => ω.bytes 10 = ρ ∧ ω.bytes 12 = s) (G ρ s)
def IdealStart : Prop := ∀ T N C loads (D α : Type) (F : After D α) A (φ : Public → Made → Whole.Ideal → ℝ≥0∞),
  (∀ P κ, ∀ I ∈ (ideal P κ.value).support, φ P κ I ≤
    mean Others.law fun R => mean (unif (Party × Party → Key)) fun K => afterChoice T N C loads F A P κ I R K) →
  (mean Public.law fun P => mean Made.law fun κ => ind (KeyTest κ.s) * mean (ideal P κ.value) (φ P κ)) ≤
    .ofReal ((1 + 2 ^ (-160 : ℝ)) * Keygen.Joins.Ideal.chance T N C F (tied T N C loads F A))
end Graupel.Keygen.Whole.Joins
