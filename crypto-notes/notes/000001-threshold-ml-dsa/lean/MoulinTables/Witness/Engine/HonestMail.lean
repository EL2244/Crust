import MoulinTables.Witness.Engine.Honest
import MoulinTables.Witness.Engine.Honest.MailSigns

/-! # An honest run on the messages of the engine -/
noncomputable section
namespace MoulinTables.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame
open MoulinCores (bits)
open MoulinCores.Run (Words)
open MoulinCores.Run.Witness (Packer Tower exists_tower)
open MoulinCores.Run.Witness.Nine (Small Big card_small card_big embed fifteen)
open MoulinCores.Wire.Witness (first first_up)
open MoulinTables.Witness (large rows_ok)
open MoulinTables.Wire.Witness (AsInText inv_card)

/-- The frame on nine slots, in which the first items lie in the first slot. -/
theorem nine_first (g : Gates) : ∃ F : Frame large, (F.wide = g.wide ∧ F.narrow = g.narrow ∧ F.kit = g.kit) ∧ Sized F ∧ Fintype.card F.R.Slot = 9 ∧
    (F.nonceSlot 0 = default ∧ F.kitSlot 0 = default) ∧
    ∀ (C : Finset large.Party) (C' : Sets large.Party large.f), C ⊆ C'.1 → ∀ read, ∃ layout,
      Joined (F := F) (C := C) (C' := C') ⟨layout, read⟩ (2 ^ 256) (bits 256) ∧ ∀ o : F.Order, let P := o.program (layout o)
        (∀ x, o.Has x.item → P.Checked x ∧ (P.bundle x).isSome) ∧
        ∃ back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V, ∀ x b, P.bundle x = some b →
          ∀ τ : F.Values, back x b (P.joined b (fun y => (F.kind _).up (τ y)) (P.maskSlot x)) = τ x := by
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (resize (frame 8 g) t a) := ⟨_, _, roomy_resize _⟩
  let F := resize (frame 8 g) t a
  let n := Fintype.card (Tag F) + F.depth + 1
  have z := sized 8 g t a
  have room' : Roomy (nine g t a n) := ⟨room.pairs, room.levels⟩
  refine ⟨nine g t a n, ⟨rfl, rfl, rfl⟩, ⟨z.most, z.hash, z.fields, z.strings⟩, Fintype.card_fin 9, ⟨rfl, rfl⟩,
    fun C C' h read => ?_⟩
  obtain ⟨e⟩ := exists_pairs room' C C'
  refine ⟨fun o => packed e (bundles o), ⟨rows_ok.1, rings_ok 8, nine_ok g t a n,
    packed_ok e (nine_ok g t a n).preparers room' bundles read fun o x b hx =>
      ⟨spare _ _ _ _ _ rfl, (checked_iff x).2 (bundle_spec hx).1, round_bundle hx⟩,
    ⟨(by decide : 1 ≤ 8), h⟩, Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2.2.ge⟩,
    fun o => ⟨fun x hx => ⟨(checked_iff x).2 hx, all_packed (F := F) g.ok.1.1 g.ok.2.1.1 g.ok.2.2.layered.1 g.ok.2.2.layered.2 (by omega) (by omega)
      ((checked_iff x).2 hx)⟩,
    reads_back (bits_packs g t a).choose_spec fun m => (tower.packs (small 8) fifteen card_small m).choose_spec⟩⟩

end MoulinTables.Run.Witness

namespace MoulinTables.Run.Honest
open Common Finset Classical SeedEngine SeedEngine.Setting Frame MoulinTables.Witness

/-- **A run on the messages of the engine can sign.** -/
theorem run_signs_on_engine : SignsOnEngine := signsOnEngine (verdict coinTail knownErrors) knownErrors shifts
/-- **On the row 17 of 25 beside 8, on nine slots with packed places, counted circuits and batches of up to 128, an honest run with all steps on messages can
sign,** for each set of 17 signers and each message, under a reader that reads each message. -/
theorem row_signs_on_engine : ∃ F : Frame large, F.most = 128 ∧ Fintype.card F.R.Slot = 9 ∧
    (F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted) ∧ ∀ C' d, ∃ (X : F.Rules ∅ C') (write back : _),
      Joined X (2 ^ 256) (MoulinCores.bits 256) ∧ (∀ P r y, X.read P r (write r y) = some y) ∧
      (∀ (o : F.Order) x, o.Has x.item → ((o.program (X.layout o)).bundle x).isSome) ∧ ∀ S : Finset large.Party, #S = 17 → ∀ lead msg,
        0 < (real X.profile).Pr (signingOn 1 (F.mailPorts ∅ C') (mailCoordinator X write lead back 1 11 S d msg) msg) := by
  obtain ⟨F, a, sz, nine, sl, h⟩ := Run.Witness.nine_first Run.Witness.counted
  obtain ⟨e⟩ := sz.strings
  refine ⟨F, sz.most, nine, by
    rw [a.1, a.2.1, a.2.2]; exact ⟨circuitsCounted.1.choose_spec.2, circuitsCounted.2.1.choose_spec.2, circuitsCounted.2.2.choose_spec.2⟩, fun C' d => ?_⟩
  let M := (F.setting ∅ C').Msg
  obtain ⟨layout, J, pk⟩ := h ∅ C' (empty_subset _) fun _ _ s => if h : e s < Fintype.card M then some ((Fintype.equivFin M).symm ⟨e s, h⟩) else none
  let plain (o : F.Order) : F.Order := { o with salt := fun _ => d }
  let X : F.Rules ∅ C' := ⟨fun o => layout (plain o), fun _ _ s => if h : e s < Fintype.card M then some ((Fintype.equivFin M).symm ⟨e s, h⟩) else none⟩
  have J' : Joined X (2 ^ 256) (MoulinCores.bits 256) := ⟨J.profile, J.rings, J.frame, fun o ho => J.rules (plain o) ho, J.sets, J.fields⟩
  have rd (P r) (y : M) : X.read P r (e.symm (Fintype.equivFin M y)) = some y := by
    simp only [X, Equiv.apply_symm_apply, Fin.is_lt, dif_pos, Fin.eta, Equiv.symm_apply_apply]
  obtain ⟨back, bk⟩ := (pk (order fun _ => d)).2
  exact ⟨X, fun _ y => e.symm (Fintype.equivFin M y), back, J', rd, fun o x hx => ((pk (plain o)).1 x hx).2, fun S hS lead msg =>
    run_signs_on_engine _ F C' X _ 1 11 _ S d msg _ lead back J' (le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 4 ≤ 256 by norm_num)))
      (sz.most ▸ by norm_num) sl.1 sl.2 (subset_univ _) hS le_rfl (by rw [large, row]) le_rfl (by decide) (fun _ => rfl) (fun P r y _ => rd P r y) bk⟩

end MoulinTables.Run.Honest
