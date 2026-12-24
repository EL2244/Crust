import Seed.Statement.Epoch
/-! # A schedule of erasures: a process erases its tails, then its party is corrupted

In the protocol a process erases its tails a round before the phase's key. From the start of the phase on, the game
therefore takes the second erasure of a process of the run's attempt only once its party is wiped in the phase, and it
starts the phase only if no listed process has made that erasure. Control: once the party is wiped in the phase, the
erasure is taken. -/
noncomputable section
namespace Seed.Witness.EpochErase
open Classical Seed.Epoch Seed.Epoch.Frame
variable {S U V P Pr K G Col Y R K' G' Col' I Root C Lb : Type} {A : Session.Kinds} {A' : Phase.Kinds} {k k' f : ℕ}
  {p : Setup Keys.Zp S U V P} {w : Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C} [Fintype Pr] [Fintype R]
  [Fintype Col'] (z : w.seed.Draws Y) (σ : w.State Lb) {π : Pr} {n : w.seed.τ.Run × R × Left R}

/-- After the start, the second erasure of a listed process whose party the phase has not wiped is refused. -/
theorem erase_refused (hn : σ.named = some n) (ha : w.seed.attempt π = n.1.1) (hw : w.seed.point π ∉ σ.keys.wiped)
    (real : Bool) : onSeed z σ real (.erase π true) = (none, σ) :=
  if_pos (.inr ⟨π, rfl, n, hn, ha, hw⟩)
/-- Control: once the phase has wiped the party, the erasure is taken. -/
theorem erase_taken (hn : σ.named = some n) (ha : w.seed.attempt π = n.1.1) (hw : w.seed.point π ∈ σ.keys.wiped)
    (real : Bool) : (onSeed z σ real (.erase π true)).1.isSome := by
  unfold onSeed
  rw [if_neg]
  · rfl
  rintro (h | ⟨π', e, n', hn', -, h⟩)
  · cases h
  · cases e
    rw [hn] at hn'
    cases hn'
    exact h hw
/-- Before the start, a listed process that has made its second erasure keeps the phase from starting. -/
theorem start_refused {b : w.seed.Book} {r : w.seed.τ.Run} (hc : π ∈ b.cleared) (ha : w.seed.attempt π = r.1)
    (hd : w.seed.point π ∈ Session.dom (p := p) r.1 r.2) : ¬ Owned b r := fun h => h.2 π hc ha hd
end Seed.Witness.EpochErase
