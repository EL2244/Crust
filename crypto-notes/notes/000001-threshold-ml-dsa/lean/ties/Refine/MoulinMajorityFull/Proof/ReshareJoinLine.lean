import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.CoordinatorLocal
import Refine.MoulinMajorityFull.Proof.DealTakeFinal
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.GreetCaps
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.KeyOpenAt
import Refine.MoulinMajorityFull.Proof.KeyRunBase
import Refine.MoulinMajorityFull.Proof.KeyRunLine
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.OpenFit
import Refine.MoulinMajorityFull.Proof.OpenSpecEntry
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.QuorumOf
import Refine.MoulinMajorityFull.Proof.Slots
import Refine.MoulinMajorityFull.Proof.WireReaders
import Refine.MoulinMajorityFull.Proof.WireRounds
import MoulinMajority.Proof.PostPlan
open Common _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup} [X : MoulinMajority.Rust.Ext]

omit X in
theorem shortLine_onHost {l : Line} (h : ShortLine l) (is : Answer → Bool) (make : Host → Answer × Host) :
    ShortLine (l.onHost is make).2 := by
  unfold Line.onHost
  split
  · exact h
  · rename_i hs
    rcases hp : l.past with _ | ⟨a, rest⟩
    · simp only [hp]
      rcases l.host with _ | hh
      · intro c p n hm; exact h c p n (by simpa using hm)
      · intro c p n hm; exact h c p n (by simpa using hm)
    · simp only [hp]
      split
      · intro c p n hm; exact h c p n (by rw [hp]; exact List.mem_cons_of_mem _ hm)
      · intro c p n hm; exact h c p n (by simpa [hp] using hm)

omit X in
theorem shortLine_lacks {l : Line} (h : ShortLine l) (a : Dig) : ShortLine (l.lacks a).2 := shortLine_onHost h _ _
omit X in
theorem shortLine_create {l : Line} (h : ShortLine l) (a : Dig) (x : Bytes) : ShortLine (l.create a x).2 :=
  shortLine_onHost h _ _

omit X in
theorem meets_line {T L β : Type} {Y : Tables} {line : L → Line} {kind : T → Halt → Prop} {c : Result (T × L)}
    {p : Prg β} {l : Line} {R : T → L → β → Prop} {P : Line → Prop} (m : Meets Y line kind c p l R)
    (h : ∀ v l', exec Y p.run l = (.ok (.ok v), l') → P l') : Meets Y line kind c p l fun t L v => R t L v ∧ P (line L) :=
  fun hg => by
    have m := m hg
    rcases he : exec Y p.run l with ⟨(e | v) | _ | _, l'⟩ <;> rw [he] at m
    · exact m
    · obtain ⟨t, L', h1, h2, h3⟩ := m; exact ⟨t, L', h1, h2, h3, h2 ▸ h v l' he⟩
    · exact m
    · trivial

omit X in
theorem store_short (Y : Tables) (d : Duty G) (key : KeyInfo) (share : Vals) (H : Here G) {l : Line} (hl : ShortLine l) :
    ∀ v l', exec Y ((store d key share).run H).run l = (.ok (.ok v), l') → ShortLine l' := by
  intro v l' he
  rw [store_exec] at he
  dsimp only at he
  rcases h1 : l.lacks (fix 64 (storedAt Y d key share H).rh) with ⟨_ | (_ | _ | b | _ | _ | _), l₁⟩ <;>
    rw [h1] at he <;> try cases he
  cases b
  · simp at he
  · simp only [if_true] at he
    have s1 : ShortLine l₁ := by
      have := shortLine_lacks hl (fix 64 (storedAt Y d key share H).rh)
      rw [h1] at this
      exact this
    rcases h2 : l₁.create (fix 64 (storedAt Y d key share H).rh) (storedAt Y d key share H).keyShare with
      ⟨_ | (_ | _ | _ | c | _ | _), l₂⟩ <;> rw [h2] at he <;> try cases he
    cases c
    · simp at he
    · simp only [if_true, Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      have := shortLine_create s1 (fix 64 (storedAt Y d key share H).rh) (storedAt Y d key share H).keyShare
      rw [h2] at this
      exact this

theorem meets_not_bare {T L β : Type} {line : L → Line} {kind : T → Halt → Prop} {c : Result (T × L)} {p : Prg β}
    {l : Line} {R : T → L → β → Prop} (m : Meets X.toTables line kind c p l R) (hb : link.line.Line.bare l = false) :
    Meets X.toTables line kind c p l fun t L v => R t L v ∧ link.line.Line.bare (line L) = false :=
  meets_line (P := fun l' => link.line.Line.bare l' = false) m fun v l' he => by
    have := exec_not_bare X.toTables p.run l hb
    rw [he] at this
    exact this

end Refine.MoulinMajorityFull
