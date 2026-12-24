import SpongeEnd.Kit
import SpongeEnd.Sound
import SpongeEnd.Place
import MoulinBinary.End
/-! The binaries run over each permutation that holds the pair of cSHAKE256. -/
namespace Threshold.Moulin.Perm
open Lang Processor
open Small (Data held_on kf)

noncomputable def showsOn : Bool → Entry → Processor.Place → List Nat → Tr
  | false => MoulinX64.data.lift Small.X64.full fun e => MoulinX64.data.shows5 MoulinX64.keeps Small.srcMoulin (moulinK false) (JCode.entry e)
  | true => MoulinA64.data.lift Small.A64.view fun e => MoulinA64.data.shows5 MoulinA64.keeps Small.srcMoulin (moulinK true) (JCode.entry e)
theorem keccak : Small.srcMoulin.core.H.lookup kf = some Kp.keccak_f := by kernel_rfl
theorem full : Small.srcMoulin.fullOk = true := by decide +kernel
theorem keyedX : MoulinX64.data.Keyed Small.srcMoulin (moulinK false) ∧ ∀ x ∈ MoulinX64.keeps, MoulinX64.data.off x.2.part ≠ moulinK false :=
  ⟨⟨Data.permOk_of keccak (by decide +kernel), by decide +kernel⟩, by decide +kernel⟩
theorem keyedA : MoulinA64.data.Keyed Small.srcMoulin (moulinK true) ∧ ∀ x ∈ MoulinA64.keeps, MoulinA64.data.off x.2.part ≠ moulinK true :=
  ⟨⟨Data.permOk_of keccak (by decide +kernel), by decide +kernel⟩, by decide +kernel⟩
theorem both : ∀ i, InPlaceOn (moulinK i) (moulin JCode.entry i) JCode.entry (· = .make) (showsOn i) ∧
    PermutesIn (moulinK i) (moulin JCode.entry i) JCode.entry (· = .make)
  | false => held_on Small.MoulinSrc.ok Small.MoulinSrc.sha full MoulinX64.ok (by decide +kernel) keyedX MoulinX64.kept MoulinX64.places On.entry_mem On.entry_store
      (On.ends_or MoulinX64.ending On.entry_mem fun e => by cases e <;> decide) (fun e => Small.MoulinSrc.sound (On.entry_mem e)) On.sideX
      Small.X64.full (.inl ⟨Small.X64.fast_eq, rfl⟩)
  | true => held_on Small.MoulinSrc.ok Small.MoulinSrc.sha full MoulinA64.ok (by decide +kernel) keyedA MoulinA64.kept MoulinA64.places On.entry_mem On.entry_store
      (On.ends_or MoulinA64.ending On.entry_mem fun e => by cases e <;> decide) (fun e => Small.MoulinSrc.sound (On.entry_mem e)) On.sideA
      Small.A64.view (.inr ⟨Small.A64.fast_eq, rfl⟩)
theorem carried (i : Bool) : InPlaceOn (moulinK i) (moulin JCode.entry i) JCode.entry (· = .make) (showsOn i) := (both i).1
theorem permutes (i : Bool) : PermutesIn (moulinK i) (moulin JCode.entry i) JCode.entry (· = .make) := (both i).2
/-- Over Keccak-f, the program in which ML-KEM asks oracles has the reveals, commits, replies and faults of the program. -/
theorem same_marks (e : Entry) (ins : List Bytes) :
    marks (Sponge.Five.sponge Sponge.keccakF) (KCode.Ora.asking (JCode.entry e)) ins = marks keccakOracle (JCode.entry e) ins :=
  (asking_marks (Small.MoulinSrc.sound (On.entry_mem e)) ins).2
end Threshold.Moulin.Perm
