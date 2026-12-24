import Common.Threshold.Faults
import Common.Threshold.Resources
import Common.Threshold.Statement.Lists
/-! # What faults and ideal resources give away: statements -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common

/-- **The store answers honest machines alone.** Under repeated coins an honest machine gets the coins of an earlier step of
any machine, itself or a clone, and under restores it gets its own backups; a corrupt caller gets nothing. This departs
from the rule on ideal resources in `Threshold`: a machine that is corrupt from the start does not get the coins that it
shares with an honest clone, so a claim under repeated coins says nothing of such a clone. What an adaptive adversary
reads by corrupting a machine after it used repeated coins depends on the scheme and is not studied here. A corruption
does show a backup that the network put back before it (`BackupBreaks`). -/
def StoreStaysHidden : Prop := ∀ {τ : Types} {O : Type} {RO : O → Type} (S : Scheme τ O RO) (bad : τ.Id → Prop) (i j : τ.Id)
  (n : ℕ),
  (¬ bad i → (∀ f keeps z h, (S.restoring f keeps).ideal bad (some i) (.inr (.get i n)) (z, h) = .ret ((h i)[n]?, z, h)) ∧
    ∀ t z h, (S.repeating t).ideal bad (some i) (.inr (.get j n)) (z, h) = .ret ((h j)[n]?, z, h)) ∧
  (bad i → (∀ f keeps z h, (S.restoring f keeps).ideal bad (some i) (.inr (.get j n)) (z, h) = .ret (none, z, h)) ∧
    ∀ t z h, (S.repeating t).ideal bad (some i) (.inr (.get j n)) (z, h) = .ret (none, z, h))

/-- **The premise of the faults on coins reaches the underlying signer.** If the list meets `Scheme.Tossed`, which those
faults take as a premise, then `Γ` draws nothing when it signs a coded statement with a signer. -/
def TossedListDrawsNothing : Prop := ∀ {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} (code : Statement N → Bytes),
  (list (Γ := Γ) code).Tossed → ∀ sk (st : Statement N), st.2.1.Nonempty → NoDraw (Γ.sign sk (code st))

/-- From each state of the resource, an honest caller's answer and its effect do not depend on who else is corrupt. -/
def Discreet {Id O : Type} {RO : O → Type} (ρ : Resource Id O RO) : Prop :=
  ∀ (bad bad' : Id → Prop) (i : Id) (x : ρ.Ask) (s : ρ.Shared), ¬ bad i → ¬ bad' i → ρ.serve bad (some i) x s = ρ.serve bad' (some i) x s
/-- **From each state the resources answer each machine without regard to who is corrupt.** So they tell an honest machine
nothing about it. This checks the second part of the rule on ideal resources. What the adversary gains by calls in its own
name, and the power of the network to delay, are not checked here. No claim on forgery in these files takes the rule
as a premise. An abort of a computation still shows that a party of the session is corrupt, and names it if `named` holds. -/
def ResourcesAreFair : Prop := ∀ {Id O M X Y : Type} {RO : O → Type} [Inhabited X] (hide named : Bool) (parties : ℕ → Finset Id)
  (f : ℕ → (Id → X) → Id → Y),
  let Impartial (ρ : Resource Id O RO) := Discreet ρ ∧ ∀ bad bad' i x s, ρ.serve bad (some i) x s = ρ.serve bad' (some i) x s
  Impartial (.channels (M := M) hide) ∧ Impartial (.log (M := M)) ∧ Impartial (.compute parties f named)
/-- **The faults on coins and the claims on history do not reach ML-DSA.** The list over ML-DSA-65 of `Common.Hardness`
is not `Scheme.Tossed`, since its signer draws its nonce itself; deterministic signing is not modelled. So the claims that
take `Tossed` as a premise (repeated or chosen coins, no erasure, and `AdaptiveHistory`) say nothing of it. -/
def ListOverMldsaNotTossed : Prop := ∀ (full : Bool) (χ : PMF Pair) (L ω N : ℕ) (code : Statement (N + 1) → Bytes),
  ¬ (list (Γ := World.rom.mldsa full χ (L + 1) ω) code).Tossed

/-- **Restores and repeated coins use ideal calls.** Each of the two faults adds a store that the machines call, so the
adaptive lifts, which ask for a scheme with no ideal resource, do not reach a scheme under either fault. -/
def FaultsCallTheStore : Prop := ∀ {τ : Types} [Nonempty τ.Id] {O : Type} {RO : O → Type} (S : Scheme τ O RO) f keeps (t : S.Tossed),
  ¬ IsEmpty (S.restoring f keeps).Ask ∧ ¬ IsEmpty (S.repeating t).Ask
end Common.Threshold.Witness
