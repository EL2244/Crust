import Seed.Statement.Epoch
import Seed.Proof.KeyLayout
import Seed.Witness.Phase
import Seed.Witness.SessionControls
/-! # An epoch's premises can be met

Four parties over Z_3329, f = 1 and T = 3, one keyed view with the maps of Varve keys, and Hankel checks
of 36 rows on the 8,268 values of the view.
ML-KEM's parts are any. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Epoch
open Classical Finset Common Seed.Phase Seed.Keys Seed.Witness.Session
local instance (priority := high) : DecidableEq Zp := fun a b => propDecidable (a = b)

def inValues : KeyV Unit ↪ Fin 8268 := choice (Function.Embedding.nonempty_of_card_le (by simp))
def inList : (Fin 4 × Fin 256) ⊕ Fin 205 ↪ Fin 8224 := choice (Function.Embedding.nonempty_of_card_le (by simp))
def slots : KeySlots Unit (Fin 8224) 1 where
  sq := ⟨fun q => (0, q.2), fun _ _ e => Prod.ext rfl (congrArg Prod.snd e :)⟩
  out := ⟨fun q => (0, inList q.2), fun _ _ e => Prod.ext rfl (inList.injective (congrArg Prod.snd e :))⟩
abbrev Sl := Fin 2 × Fin 8224 → Zp
abbrev Leaf := Sl × (Unit × Fin 44 → Zp) × Sl
variable {C : Type} (m : Timelock.Kem C)
def core : KeyCore Phase.kinds Bool (Fin 8304 → Zp) (Fin 8224) (Fin 8268) Leaf Unit 36 1 where
  base :=
    { committee := pts 4, T := 3, timely := true, name := Prod.mk, run := Prod.mk, part := id
      junk := fun r i _ => (r, i, fun _ => none, 0), junky := (· = none), blank := ()
      id := fun r i d => (r, i, d), counted := Prod.mk, slice := id, read := Prod.mk, go := Prod.mk
      root := fun a b c => (a, b, c), kem := ⟨fun _ => (false, ()), fun _ c => (c, c), fun _ c => c⟩
      check := fun _ _ g => hankel 36 g
      streamed := fun M d i => Session.pick d (M.erase i)
      place := fun _ v => (inValues v, 0), mask := fun _ s => (s.2.castLE (by norm_num), s.1.val)
      square := Function.extend slots.sq (fun q => some (q.1, .inl q.2)) fun _ => none
      digit := fun l => (l.1, .inr l.2), lin := fun y ω => keyLin m y ω (slotted _ _ _ slots)
      const := fun y ω => keyForms slots.layout m y ω 0
      decDigits := Phase.pick 1, decCol := fun _ => Phase.pick 1 }
  seed _ _ := ()
  kemSeed _ _ _ := ()
  coins _ _ _ _ := false
  limit := 1
  solve := keySolve slots.layout
  cover := keyCoverL slots.layout m
theorem core_laid : Laid slots.layout m (core m) :=
  ⟨rfl, rfl, fun _ _ => rfl, fun y ω => keyLin_add m y ω (slotted _ _ _ slots), rfl, fun _ _ _ => rfl⟩
theorem core_maps : Keyish slots.sq m (core m) := (core_laid m).keyish
theorem core_holds : Holds slots.layout m (core m) := (core_laid m).holds (slotted _ _ _ slots)

abbrev setup : Setup Zp Unit Unit Unit Zp := sized 4 1 3 id fun _ => True
/-- The frame: the session of four parties, and the phase with the maps of Varve keys. -/
abbrev frame : Epoch.Frame setup (pts 4 × Fin 1) (plainKinds Key) Key (Weights setup 36) (Fin (cols setup)) 36
    Phase.kinds Bool (Fin 8304 → Zp) (Fin 8224) (Fin 8268) Leaf Unit 36 1 C :=
  ⟨four id fun _ => True, core m, id, slots.sq, m⟩

variable (θ : Epoch.Frame.Left Unit)
instance : Fact (∀ r i j s s', ((frame m).game θ).Opens r i j s s') := ⟨fun _ _ _ _ _ => .inr rfl⟩
theorem zero_off : (0 : Zp) ∉ pts 4 := fun h => zero_notMem_pts (pts_mono (by norm_num) h)
theorem streamed (M : Finset Zp) (d : ℕ) (i : Zp) (hi : i ∈ M) (h : d < #M) :
    (core m).base.streamed M d i ⊆ M.erase i ∧ #((core m).base.streamed M d i) = d := by
  have := pick_spec (n := d) (M := M.erase i) (by rw [card_erase_of_mem hi]; omega)
  exact this
theorem live (h : Low 1 θ.2.1) : ((frame m).game θ).Live :=
  ⟨⟨(card_pts (by norm_num)).ge, Nat.succ_pos 2, zero_off⟩, fun M d i hi h => (streamed m M d i hi h).2,
    fun _ _ _ => .inr rfl, ⟨Phase.pick_sound 1, fun _ => Phase.pick_sound 1⟩, h, Phase.pick_finds 1,
    fun _ => Phase.pick_finds 1⟩
theorem game_ok (h : Low 1 θ.2.1) : ((frame m).game θ).Ok 4 5 (1 / 3329 ^ 36) where
  sizes := ⟨(card_pts (by norm_num)).ge, (card_pts (by norm_num)).le,
    by change #(pts 4) + 1 < 6; rw [card_pts (by norm_num)]; norm_num, zero_off, le_rfl, by decide, by decide⟩
  check := ⟨by positivity, fun M κ d y h => le_of_eq (by
    have := hankelUniversal Zp 36 8304 8268 (by norm_num) d y (by rintro rfl; cases κ <;> simp at h)
    rwa [ZMod.card, Nat.cast_ofNat] at this)⟩
  streamed := streamed m
  layout M h := ⟨fun _ _ e => inValues.injective (congrArg Prod.fst e), fun _ => by change 0 < _; omega,
    fun _ _ _ _ e => Prod.ext (Fin.ext (congrArg Prod.snd e :)) (Fin.castLE_injective (by norm_num) (congrArg Prod.fst
        e :)),
    fun s => by have : s.1.val < 2 := s.1.2; change s.1.val < _; omega⟩
  slots := Phase.slots
  sound := (live m θ h).sound
  finds := Phase.pick_finds 1
  solve := ((core_laid m).solves (slotted _ _ _ slots)).1
  cover := ((core_laid m).solves (slotted _ _ _ slots)).2
  tail := h
/-- The frame meets the epoch's premises. -/
theorem frame_ok : (frame m).Ok 4 4 5 (1 / 3329 ^ 21) (1 / 3329 ^ 36) (1 / 3329 ^ 36) :=
  ⟨small_ok 1 _ _, game_ok m, core_maps m, rfl, Function.injective_id, fun _ => by simp [sized, text]⟩
end Seed.Witness.Epoch
