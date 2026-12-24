import Refine.NunatakCores.Statement.Armed
import Refine.NunatakCores.Statement.BatchSafe
/-! # Holders and the coordinator, with their batches

Party and Coordinator take the calls of a batch as they return. Here these calls are those of Batch, on the states that a holder and the
coordinator reach from new. -/
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.party (Party)
open nunatak_cores.coordinator (Coordinator)
open Refine.SeedEngine.Batch (Aligns)
open Common (Bytes)
variable [X : nunatak_cores.Ext]

/-- The batch in work holds the state y, which the machine reaches on the share of P and the order of the batch. -/
def InWork (aes : Cipher) (P : Party) (y : Prep.State) : Prop :=
  ∃ B, P.work = some ⟨some B, y.order⟩ ∧ Prep.Prepares P.share B y ∧ Prep.Reaches aes P.share y
def Running (aes : Cipher) (P : Party) : Prop := FitParty P ∧ (P.work = none ∨ ∃ y, InWork aes P y)

/-- **A holder runs on.** All calls that make or change a holder but sign_and_tell, which is not named, return on all bytes and keep Running, unless a stream holds too few good strings. step and verdict
answer as the machine does, and verdict refuses with Used a last digest that memory or the request still names. -/
def RunsOn : Prop := Words64 → ∀ aes, Aes X.toExt aes → Aligns X.toExt →
  (∀ share keys, FitShare share → Either keys → Party.new share keys ⦃ r => ∀ P, r = .Ok P → Running aes P ⦄) ∧
  ∀ P, Running aes P → Party.abandon P ⦃ Running aes ⦄ ∧ Party.discard P ⦃ Running aes ⦄ ∧ Party.withdraw P ⦃ Running aes ⦄ ∧
    (∀ sets, Party.admit_sets P sets ⦃ Running aes ⦄) ∧
    Party.waits_for_verdict P ⦃ r => (r = true ↔ ∃ y, InWork aes P y ∧ y.x.stage = .Verdict) ⦄ ∧ ∀ b : Slice U8,
    (∀ fresh, Party.impl.salt P fresh b ⦃ _ P' => Running aes P' ⦄) ∧
    (∀ fresh, P.joined.val + 64 < 2 ^ 64 → Party.join P fresh b ⦃ _ P' => Running aes P' ⦄) ∧
    (∀ A, (Signer.signs P A (bytes b.val)).isSome → Party.sign P A b ⦃ _ P' => Running aes P' ⦄) ∧
    ∀ y, InWork aes P y → let p := P.share.group.profile; let m := memory id P.pool
      (let next := Prep.step P.share p (matrix P.share.group) y aes P.keys (bytes b.val)
       next ≠ .error .dry → ∃ e, next = .ok e ∧ Party.step P b ⦃ r P' => Matches (fun a c => Sent a c.1) r e ∧ Running aes P' ⦄) ∧
      (let last := Prep.finish p y (bytes b.val)
       last ≠ .error .dry → m.items.length < 2 ^ 29 → m.attempts.length < 2 ^ 29 → ∃ e, last = .ok e ∧ Party.verdict P b ⦃ r P' =>
        Matches (fun _ _ => True) r (e.bind fun x => need (New m y.order x.1) .Used) ∧ P'.work = none ∧ Running aes P' ⦄)

/-- The coordinator fits and is tracked, and its watch holds a state that is reached on the order in work, with g under 8. -/
def Leading (c : Coordinator) : Prop := FitCoordinator c ∧ Tracked c (board c) ∧ ∀ w ∈ c.work, ∀ v ∈ w.watch,
  ∃ y, Prep.Watches c.group.profile v y ∧ Prep.Sees c.group y ∧ y.order = w.order ∧ ∀ a ∈ y.g, a < 8

/-- **The coordinator leads on.** All calls return on all bytes and keep Leading. -/
def LeadsOn : Prop := Words64 → ∀ aes, Aes X.toExt aes → Aligns X.toExt →
  (∀ g terms setup S P A, FitGroup g → Coordinator.new g terms setup S P A ⦃ r => ∀ c, r = .Ok c → Leading c ⦄) ∧
  ∀ c, Leading c → Room (board c) →
    Coordinator.ask c ⦃ _ c' => Leading c' ⦄ ∧ Coordinator.fail c ⦃ Leading ⦄ ∧ Coordinator.discard c ⦃ Leading ⦄ ∧
    Coordinator.resume c ⦃ _ c' => Leading c' ⦄ ∧ (∀ ctx M, Coordinator.begin c ctx M ⦃ _ c' => Leading c' ⦄) ∧
    ∀ m, Coordinator.impl.approved c m ⦃ _ c' => Leading c' ⦄ ∧ Coordinator.round c m ⦃ _ c' => Leading c' ⦄ ∧
      (∀ n, Coordinator.request c n m ⦃ _ c' => Leading c' ⦄) ∧
      Coordinator.batch c m ⦃ _ c' => Leading c' ⦄

def Joined : Prop := RunsOn ∧ LeadsOn

end Refine.NunatakCores
