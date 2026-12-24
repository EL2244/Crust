import Pingo.Statement.Engine
import Pingo.Engine.Statement.Lemmas

/-! # Pingo: an honest run passes the engine

A coordinator that follows the protocol takes one pool of `whole` through Name, Coins, the rounds of the engine and Roots. All signers
are honest, and the run is the first one of the game. The oracles are random.

**Claims.** If no entry of the chain that the run asks for at a level has a node as its coin, each signer ends with one common digest and
the true masked coins, and it sends its roots exactly if each of its masked `κ` fits (`EnginePasses`). The run fails to pass with chance
at most `2⁻²⁴²` (`EngineChance`), and if the dealt parts pass the key check, all signers send their roots but for the chance `2⁻³⁸`
(`EngineRoots`). The true masked coins are those of the functionality in `Statement/Protocol`, at fair bits that are uniform (`CoinsAgree`).

**Limits.** The counts in the two bounds are those of all calls, where the signers of an honest run ask for the same entries, so
the bounds are not tight. The run ends at Roots. Only the witnesses of `Witness/Signs` follow a block of `whole`, and `Statement/Completes` takes its coins from the
functionality. Corrupt signers that follow the protocol are covered by `Engine.Passes`, in the game of the engine alone. -/
noncomputable section
namespace Pingo
open Classical Finset Function
open Common Common.Threshold
open Engine.Setting
variable {Γ : Family} (κ : Arith Γ) (L : Layout Γ)

/-- One message to each signer in run 0, with the replies. -/
def Arith.round (x : Place Γ → Command (types Γ) ⊕ Inbound κ) :
    Prog (Move (whole κ)) Move.Reply (Place Γ → Option (Said Γ) × κ.Sent) :=
  each _ fun j => (·.elim (none, none) (·.1)) <$> call (R := Move.Reply) (Move.step (S := whole κ) (L.S j) 0 (x j))
/-- Rounds of the engine: the reply is the sum of all messages. -/
def Arith.rounds : ℕ → (Place Γ → κ.Sent) → Prog (Move (whole κ)) Move.Reply (Place Γ → κ.Sent)
  | 0, o => pure o
  | n + 1, o => do
    let r ← κ.round L fun _ => .inr (.reply (∑ j, ((o j).bind Sum.getLeft?).getD 0))
    rounds n fun j => (r j).2
/-- The bytes in a message of step 1. -/
def bytesIn : Option (Said Γ) → Salt | some (.fresh x) => x | _ => 0
/-- The run. It returns the list of step 2 and the messages of Roots. -/
def Arith.pool : Adversary (whole κ) ((Place Γ → Salt) × (Place Γ → Option (Said Γ))) := fun _ => do
  let a ← κ.round L fun _ => .inl (.other (some L))
  let list j := bytesIn (a j).1
  let o ← κ.round L fun _ => .inr (.old (.coins list))
  let v ← κ.rounds L (last (G := κ.own) (κ.lay L)) fun j => (o j).2
  let r ← κ.round L fun w => .inr (.verdict (∑ j ∈ univ.erase w, ((v j).bind Sum.getRight?).getD 0 w))
  pure (list, fun j => (r j).1)
/-- The masked coins that tapes and pages define: each coin from the sums of the pieces of its fair bits, plus the masks. -/
def Arith.coins (z : Tapes Γ × κ.Pages) (pid : Dig) : Coins :=
  let t := κ.table ∅ z.2 fun pid A a s l => z.1 A (.bit pid a.1 a.2 (κ.seat a.1 s) l)
  curry (Pool.masked ⟨κ.lay L, coinsOf (κ.lay L) (t.fair pid), ∅, none⟩ (t.bits pid))

/-- The fair bits that the pages define: each is the sum of its pieces over all sets. -/
def Arith.fair (S : κ.Pages) : Fair Γ := fun pid b k => Engine.coinBits fun i => value fun U => (S (L.group U) pid).1.fair (b, k) i
/-- The input that names the pool. -/
def Arith.name (list : Place Γ → Salt) : κ.Ora := .inl (.other (.digest (.pool L list)))
/-- One of the masked `κ` of place `j` does not fit. -/
def Unfit (T : Tapes Γ) (part : Finset (Party Γ) → Part) (pid : Dig) (j : Place Γ) : Prop :=
  ∃ n t, L.Uses n ∧ Γ.Active n j ∧ ¬ Relation.Fits (Relation.kappaSize + Γ.row.extra)
    ((part (L.team n)).kappa t + value (without j (piecesAt T L (.kappa pid n (L.S j) t))))
/-- The view of each signer holds the name, all replies, one common digest and the true masked coins. A signer is silent if one of
its masked `κ` does not fit. Otherwise it has sent its roots, and its pool holds these values. -/
def Arith.Passed (said : Place Γ → Option (Said Γ)) (c : Config (whole κ)) (pid : Dig) : Prop := ∃ dg, ∀ j,
  let s := c.state (L.S j); let v := s.view 0
  v.pid = pid ∧ v.len = last (G := κ.own) (κ.lay L) ∧ v.now = dg ∧ curry (shownCoins v.seen) = κ.coins L c.shared pid ∧
  if Unfit L c.shared.1 s.state.part pid j then said j = none else
    ∃ b m, said j = some (.roots m) ∧ s.state.desk.pool 0 = some ⟨L, j, .rooted ⟨pid, dg, κ.coins L c.shared pid, b⟩ m⟩
/-- The run does not pass. -/
def Arith.halted : Goal (whole κ) ((Place Γ → Salt) × (Place Γ → Option (Said Γ))) := fun r c =>
  (¬ κ.Passed L r.2 c ·) <$> call (κ.name L r.1)
/-- The run does not pass, or some signer is silent. -/
def Arith.unrooted : Goal (whole κ) ((Place Γ → Salt) × (Place Γ → Option (Said Γ))) := fun r c =>
  (¬ κ.Passed L r.2 c · ∨ ∃ j, r.2 j = none) <$> call (κ.name L r.1)
/-- The family lies on a row, the field fits, all signers are honest, and the pool has 1 to `2^16` attempts. -/
def Arith.Runs (C : Finset (Party Γ)) : Prop :=
  Γ.row ∈ Coin.rows ∧ κ.Fit ∧ (∀ j, L.S j ∉ C) ∧ 0 < L.blocks.val * L.size ∧ L.blocks.val * L.size ≤ 2 ^ 16

/-- **An honest run passes the engine**, if no entry that it asks for at a level has a node as its coin. Here `r.2` is the table of all
entries that were asked for. -/
def EnginePasses : Prop := ∀ (Γ : Family) (κ : Arith Γ) (C : Finset (Party Γ)) (L : Layout Γ), κ.Runs L C →
  ∀ r ∈ (lawWith κ.rom.answer ((Model.static fun _ => Γ.row.f : Model (whole κ)).play C (κ.pool L)) fun _ => none).support,
    (∀ z, ∀ v ∈ r.2 (.inr z), IsLevel (G := κ.own) (κ.lay L) z.1 → ¬ Engine.IsNode κ.node (v.2 none)) →
    ∃ pid ∈ r.2 (κ.name L r.1.1.1), κ.Passed L r.1.1.2 r.1.2 pid
/-- **Its chance.** Each of the `T` signers calls the chain once in each round, and there are at most 35 rounds. -/
def EngineChance : Prop := ∀ (Γ : Family) (κ : Arith Γ) (C : Finset (Party Γ)) (L : Layout Γ), κ.Runs L C →
  let n := last (G := κ.own) (κ.lay L)
  (Model.static fun _ => Γ.row.f : Model (whole κ)).adv κ.rom C (κ.halted L) (κ.pool L) ≤ Γ.row.T * n * 15 / 2 ^ 256 ∧
  n ≤ 35 ∧ (Γ.row.T * n * 15 / 2 ^ 256 : ℝ) ≤ 1 / 2 ^ 242
/-- **All signers send their roots**, but for a small chance, if each dealt part of an active signer passes the key check. -/
def EngineRoots : Prop := ∀ (Γ : Family) (κ : Arith Γ) (C : Finset (Party Γ)) (L : Layout Γ), κ.Runs L C →
  (∀ d ∈ Γ.deal.support, ∀ n j, Γ.Active n j → (d.2.2 (L.S j) (L.team n)).Passes Γ.row) →
  (Model.static fun _ => Γ.row.f : Model (whole κ)).adv κ.rom C (κ.unrooted L) (κ.pool L) ≤ 1 / 2 ^ 38
/-- **The coins are those of the functionality**, at the fair bits that the pages define. These bits are uniform for uniform pages. -/
def CoinsAgree : Prop := ∀ (Γ : Family) (κ : Arith Γ) (L : Layout Γ), Γ.row.f ≤ Γ.row.T →
  (∀ (z : Ideal Γ) S pid, z.fair = κ.fair L S → κ.coins L (z.tapes, S) pid = z.coins pid L) ∧
  (unif κ.Pages).map (κ.fair L) = unif (Fair Γ)
/-- **The premises can be met.** On each row there are a field with points, nodes and a map to bits, and a table with no node. -/
def ArithExists : Prop := ∀ Γ : Family, Γ.row ∈ Coin.rows →
  ∃ κ : Arith Γ, κ.Fit ∧ ∃ g : (z : κ.Ora) → κ.Ans z, ∀ z, ¬ Engine.IsNode κ.node ((g (.inr z)).2 none)
end Pingo
