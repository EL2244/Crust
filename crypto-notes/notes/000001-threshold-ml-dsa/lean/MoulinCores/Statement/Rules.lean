import MoulinCores.Statement.Signers

/-! # Serac: the rules of use that the proof needs

`Seen` is the record of the calls to the vault and of its replies, and `Seen.Allows` lists the calls that the record allows. A block is
read at most once, by one attempt under one challenge or by a spoil. A kit masks one number, and a nonce is tested once. An attempt
may start on any block and nonce, also on one that was read or tested. `OneReader` says that honest signers make no other call, whatever
the adversary does and whatever the replies are. It is what the proof reads of Lemma 1 of proofs/cores.md and of the paragraph on items in
section 5 of proofs/serac.md. -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical
variable (p : Profile)

/-- The record of calls and replies. -/
structure Seen where
  covers : Name → Option Cover := fun _ => none
  pools : Name → Option (Pieces Fp) := fun _ => none
  births : Block p → Option p.Named := fun _ => none
  plans : Name → Option (Plan p) := fun _ => none
  entered : Name → Finset p.Party := fun _ => ∅
  /-- `e = ∑ d_j - R - Γ J`, as far as its terms stand. -/
  error : Name → Vec 6 Fq := fun _ => 0
  /-- The sum of the moves `δ` so far. -/
  moves : Name → Vec 5 ℝ := fun _ => 0
  /-- `υ`, from the rounding on. -/
  turn : Name → Option High := fun _ => none
  /-- The attempts whose dither a spoil has shown, those with a call after the message, and those that are settled. -/
  (bared begun settled : Set Name := ∅)
  tops : Name → Finset p.Slot := fun _ => ∅
  /-- Who has read a block: a spoil, or an attempt under a challenge. -/
  reader : Block p → Option (Option (Name × Chal)) := fun _ => none
  lows : Name → Vec 6 Fq := fun _ => 0
  /-- The kit, the challenge and the value `D` of a Mask. -/
  masks : Name → Option (Name × Chal × Fp) := fun _ => none
  /-- The view of a Release with true values. -/
  agreed : Name → Option View := fun _ => none
  /-- The kits that have masked a number, and the nonces that were tested. -/
  (spentKits tested : Set Name := ∅)
  (tries tests : ℕ := 0)

namespace Seen
variable {p} (s : Seen p)
/-- The plan of an attempt, or an empty plan. -/
def plan (a : Name) : Plan p := (s.plans a).getD ⟨∅, 0, ⟨0, 0⟩, 0⟩
/-- The record after a call with its reply. -/
def note : (x : Ask p) → x.Reply → Seen p
  | .key, _ | .check .., _ => s
  | .nonce n known, e => { s with covers := update s.covers n (some ⟨known, e⟩) }
  | .kit κ known, _ => { s with pools := update s.pools κ (some known) }
  | .block b v, _ => { s with births := update s.births b (some v) }
  | .start a π, _ => { s with plans := update s.plans a (some π), tries := s.tries + 1 }
  | .enter a j R δ, d => let E := insert j (s.entered a)
    { s with
      entered := update s.entered a E, moves := update s.moves a (s.moves a + δ)
      error := update s.error a (s.error a + d - if E = (s.plan a).honest then R else 0) }
  | .round a J υ _, _ => { s with error := update s.error a (s.error a - p.moved J), turn := update s.turn a (some υ) }
  | .spoilBlock b, _ => { s with reader := update s.reader b (some none) }
  | .spoilDither a, _ => { s with bared := insert a s.bared }
  | .top a slots, _ => { s with begun := insert a s.begun, tops := update s.tops a (s.tops a ∪ slots) }
  | .settle a _, _ => { s with begun := insert a s.begun, settled := insert a s.settled }
  | .low a slots c, ψ => { s with
      begun := insert a s.begun, lows := update s.lows a fun i => if p.slot i ∈ slots then ψ i else s.lows a i
      reader := fun b => if b.2 ∈ slots ∧ b.1 = (s.plan a).born b.2 then some (some (a, c)) else s.reader b }
  | .mask a v, D => { s with begun := insert a s.begun, masks := update s.masks a (some (v.kit, v.chal, D)), spentKits := insert v.kit s.spentKits }
  | .truth a v, t => if t then { s with agreed := update s.agreed a (some v) } else s
  | .verdict a _, _ => { s with tested := insert (s.plan a).nonce s.tested, tests := s.tests + 1 }
/-- The attempt is rounded, and no spoil has shown its dither. -/
def Ready (a : Name) : Prop := s.turn a ≠ none ∧ a ∉ s.bared
/-- The attempt is settled, and has read all its blocks under the challenge `c`. -/
def ReadAll (a : Name) (c : Chal) : Prop := a ∈ s.settled ∧ Fit c ∧ ∀ b, s.reader ((s.plan a).born b, b) = some (some (a, c))
/-- The calls that the record allows. -/
def Allows (N : Counts) : Ask p → Prop
  | .key => True
  | .nonce n _ => s.covers n = none
  | .kit κ _ => s.pools κ = none
  | .block b _ => s.births b = none
  | .start a π => s.plans a = none ∧ s.tries < N.tries ∧ s.covers π.nonce ≠ none ∧ (∀ b, s.births (π.born b, b) ≠ none) ∧
      p.sure ≤ #π.honest ∧ #π.honest ≤ 256 ∧ ∑ j ∈ π.honest, π.split.unit j = 1
  | .enter a j .. => j ∈ (s.plan a).honest ∧ j ∉ s.entered a
  | .round a J .. => s.plans a ≠ none ∧ s.entered a = (s.plan a).honest ∧ s.turn a = none ∧ p.OnGrid J
  | .spoilBlock b => s.births b ≠ none ∧ s.reader b = none
  | .spoilDither a => s.plans a ≠ none ∧ a ∉ s.bared ∧ a ∉ s.begun
  | .top a _ => s.Ready a
  | .settle a _ => s.Ready a ∧ a ∉ s.settled ∧ 768 ≤ #{i | p.slot i ∉ s.tops a}
  | .low a slots c => s.Ready a ∧ Fit c ∧ ∀ b ∈ slots, s.reader ((s.plan a).born b, b) = none
  | .mask a v => s.Ready a ∧ Fit v.chal ∧ s.pools v.kit ≠ none ∧ v.kit ∉ s.spentKits ∧ s.masks a = none
  | .check a v => s.ReadAll a v.chal
  | .truth a v => s.ReadAll a v.chal ∧ ∃ D, s.masks a = some (v.kit, v.chal, D)
  | .verdict a v => s.agreed a = some v ∧ Fit v.chal ∧ (∀ i, p.Inside i (v.low i)) ∧ (s.plan a).nonce ∉ s.tested ∧ s.tests < N.tests
end Seen

variable {p}
/-- From the record `s` on, each call of the code to the vault is allowed, under all draws and all replies. -/
def Obeys {α : Type} (N : Counts) : Code p α → Seen p → Prop
  | .ret _, _ => True
  | .draw _ k, s => ∀ b, Obeys N (k b) s
  | .ask (.inl _) k, s => ∀ r, Obeys N (k r) s
  | .ask (.inr x) k, s => s.Allows N x ∧ ∀ r, Obeys N (k r) (s.note x r)

/-- **One reader.** With at most `f` corrupt parties, the honest signers around any adversary keep the rules. -/
def OneReader : Prop := ∀ (p : Profile) (C : Finset p.Party) (N : Counts) (α : Type) (A : Adversary p α), p.Ok → #C ≤ p.f →
  Obeys N (around C N A) {}

end MoulinCores
