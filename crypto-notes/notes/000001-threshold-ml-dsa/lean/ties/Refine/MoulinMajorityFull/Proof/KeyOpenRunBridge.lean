import Refine.MoulinMajorityFull.Proof.CheckCut
import Refine.MoulinMajorityFull.Proof.CheckField
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.Landed
import Refine.MoulinMajorityFull.Proof.LinkSend
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup}

theorem sum_cut_whole {l : Link G} {b : Bool} {common private' : Bytes} {x : Cut G} {s : List (Party G)} {φ : Form}
    (hf : l.fields = [.sum s φ]) (h : cutAt b l common private' = some x) :
    MoulinMajority.pack φ (MoulinMajority.unpack φ common) = common ∧ φ.size = common.length := by
  have e := cut_common_forms l.task [.sum s φ]
  simp only [cutAt, hf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨p, hp, q, -, rfl⟩ := h
  rw [e] at hp
  unfold cutBy at hp
  dsimp only at hp
  split_ifs at hp with c
  simp [formsOf, Field.common, pieces] at c
  obtain ⟨h1, h2, h3⟩ := c
  have hl : φ.size = common.length := le_antisymm h2 h1
  have ht : common.take φ.size = common := by rw [hl, List.take_length]
  rw [ht, ht] at h3
  exact ⟨h3, hl⟩

theorem summed_common {H' : Here G} {y : Landing G} {fs : alloc.vec.Vec wire.Field} {ld : link.received.Received}
    {s : List (Party G)} {φ : Form} (hO : SendOut fs ld H' y) (hf : ({ H'.l with n := y.n } : Link G).fields = [.sum s φ])
    (hr : ∃ w a c, y.r = H'.l.common y.x w a c) :
    ld.common 0#usize ⦃ c => Rust.bytes c.val = MoulinMajority.pack φ y.r.sum ⦄ := by
  obtain ⟨kept, common, private', hL, -, -, hcut⟩ := hO
  obtain ⟨hpk, hsz⟩ := sum_cut_whole hf hcut
  rw [hf] at hL
  have hc : CommonFits H'.l.task [.sum s φ] common := by
    simp [CommonFits, formsOf, Field.common, formsSize, hsz]
  refine spec_mono (landed_common_spec hL hc 0#usize (by simp)) fun c hc' => ?_
  obtain ⟨w, a, cc, hr⟩ := hr
  rw [hr, Check.sum_one hf hcut H'.l w a cc, hpk, hc']
  simp [bytesOf, formsOf, fieldForms, formsSize, Field.common, hsz]

end Refine.MoulinMajorityFull
