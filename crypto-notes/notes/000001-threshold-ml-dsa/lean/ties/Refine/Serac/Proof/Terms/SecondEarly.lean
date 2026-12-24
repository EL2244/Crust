import Refine.Serac.Proof.Terms.Own
/-! # Top, stages and Mask in the second kind -/
noncomputable section
namespace Refine.Serac.Terms.Proof
open Aeneas.Std Rust serac Refine.SeedEngine Classical Finset
open Refine.NunatakCores (block deg slotE slotOf bar)
open Refine.SeedEngine.Batch (listed)
open Refine.Serac.Terms.Second
open Common (Bytes Vec scale)
open Refine.Mldsa (read)
open _root_.SeedEngine (signed)
open _root_.MoulinCores (Name View Place)
open _root_.MoulinCores.Wire (Table Setting Last Tested Label Rings)
open _root_.MoulinCores.Run (ownSend ownTerm)
variable {π : Model} {sh : key.Share} {M : Tools sh.group.profile π} {layer : List Bytes} {S : ℕ} {d : Bytes} {j : π.Party}
  {T : (z : Table (R sh M)) → z.Val} {C' : Finset π.Party} {σ : Setting (R sh M)} {a : attempts.Attempt} {x : Vec 6 Fq} {u : List Fp}
  {κ : items.Kit} {α : Name} {y : Vec 5 Fq}

theorem second_top (h : At π sh σ.crew S j) (hs : InSlots sh M elevens σ.holds κ) (msg : Bytes)
    (hp : Padded σ.crew j (T (.pads (.top α msg))) (TopPad sh layer S d)) :
    ∃ m, Returns T (ownSend ∅ C' σ (points sh M elevens a x u κ) y j (.top α msg)) m ∧ topMessage sh layer S d a = writeTop sh S m := by
  refine ⟨_, fun H => rfl, ?_⟩
  rw [top_core layer d h M a _ hp]
  congr 1
  funext e
  simp only [Label.gather, ownTerm, Rings.Outputs.zip, points, sdiff_empty, Pi.add_apply, Finset.sum_apply, hs.1 e]
  split_ifs
  · congr 1
    exact sum_congr rfl fun l _ => by unfold signed; split_ifs <;> rfl
  · rfl

theorem second_stage (h : At π sh σ.crew S j) (hs : InSlots sh M elevens σ.holds κ) (μ : Vec 6 Fq) (v : View) (point : Fp)
    (hm : (points sh M elevens a x u κ).masked v.chal = inSix point) (s : ℕ) (rest : List Fq) (hs' : s < stages sh.group.profile)
    (hr : rest.length = block sh.group.profile.cores)
    (hl : ∀ i : Place, i.val / block sh.group.profile.cores = s →
      (points sh M elevens a x u κ).low v.chal i = inF (rest[i.val % block sh.group.profile.cores]! + μ i))
    (hp : Padded σ.crew j (T (.pads (.stage α s v))) fun l y => StagePad sh layer S d s l y.1 ∧
      (s + 1 = stages sh.group.profile → MaskPad sh layer S d l y.2)) :
    ∃ m, Returns T (ownSend ∅ C' σ (points sh M elevens a x u κ) y j (.stage α s v)) m ∧
      stageMessage sh layer S d s rest = some (writeStage sh S s (m.1 - weighted sh S μ)) ∧
      (s + 1 = stages sh.group.profile → maskMessage sh layer S d point = some (pBytes [m.2])) := by
  have row := h.share.group.row
  refine ⟨_, fun H => rfl, ?_, fun last => ?_⟩
  · refine stage_core layer d h s hs' rest hr (fun z => (T (.pads (.stage α s v)) z).1) (fun l hl ne => (hp l hl ne).1) _ fun i hi hj => ?_
    have st : π.stage (π.slot i) = s := (h.models.places i).1.trans hi
    have w := weightF M (is_openers row h.models h.crew i) j
    simp only [Label.gather, term_stage _ _ _ _ _ _ _ _ (lies_of hs), st, hj, and_self, if_true, sdiff_empty, Pi.sub_apply, Prod.fst_add,
      Pi.add_apply, Prod.fst_sum, Finset.sum_apply, signed_fst, signed_apply, weighted, hl i hi]
    change M.prF (M.ptsF.weight (inF (-((0 : ℕ) : Fq))) _ j * _) + _ - _ = _
    rw [w, show ∀ a b, inF a * inF b = inF (a * b) from fun a b => (map_mul _ a b).symm, M.back.2.1, h.me]
    ring
  · have w := weightSix M (is_signers row h.models h.crew) j
    have e : s = π.last := by have := h.models.sizes.2.2.2.2.1; omega
    rw [mask_core layer d h point (fun z => (T (.pads (.stage α s v)) z).2) fun l hl ne => (hp l hl ne).2 last]
    refine congrArg (fun z => some (pBytes [z])) ?_
    simp only [Label.gather, term_stage _ _ _ _ _ _ _ _ (lies_of hs), if_pos e, sdiff_empty, Prod.snd_add, Prod.snd_sum, signed_snd, hm]
    change _ = M.prSix (M.ptsSix.weight (inSix (-((0 : ℕ) : Fp))) _ j * _) + _
    rw [w, show ∀ a b, inSix a * inSix b = inSix (a * b) from fun a b => (map_mul _ a b).symm, M.back.2.2, h.me]
    rfl

end Refine.Serac.Terms.Proof
