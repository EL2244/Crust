import MoulinCores.Statement.Engine.First.Translator
import MoulinCores.Proof.Engine.Wired.Truth
import Common.Threshold.Proof.Fixed

/-! # Controls for the first kind on the engine -/
noncomputable section
namespace MoulinCores.Run.First.Controls
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire.First Wired
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named turn Home Ports Turn
variable {p : Profile} {F : Frame p} {panel : p.Crew → Finset p.Party} {C : Finset p.Party} {C' : Sets p.Party p.f}

/-! ## Tags -/
section Tags
variable {o : F.Order} {L : F.Layout C C'} (h : (F.setting C C').Hand) (x) (e : F.Values) {a a' : F.Index} {v : p.Party}
theorem truth_low (ok : F.Ok) (ha : o.Tags a v) {χ} (hk : ∀ m, h.las .low (v, m) = F.keyLow χ m) : (o.program' L).truth h x e (.tagLow a v) =
    ∑ i, F.weighLow χ i * F.embQ (coreValue o h.t h.car a i) - tot h.t (·.2 (.tagLow a v)) := by
  rw [truth_tagLow (hx := ha)]
  simp only [hk, (ok.tags ha.1).1, mul_sum, sum_mul, mul_assoc]
  exact congrArg (· - _) sum_comm
/-- **Control.** If one mask serves the tags of two attempts, the difference of the two shown values is the tag of the difference of the cores. -/
theorem shared_mask (ok : F.Ok) (ha : o.Tags a v) (ha' : o.Tags a' v) {χ} (hk : ∀ m, h.las .low (v, m) = F.keyLow χ m)
    (same : ∀ U, (h.t U).2 (.tagLow a v) = (h.t U).2 (.tagLow a' v)) :
    (o.program' L).truth h x e (.tagLow a v) - (o.program' L).truth h x e (.tagLow a' v) =
      ∑ i, F.weighLow χ i * F.embQ (coreValue o h.t h.car a i - coreValue o h.t h.car a' i) := by
  rw [truth_low h x e ok ha hk, truth_low h x e ok ha' hk, show tot h.t (·.2 (.tagLow a v)) = tot h.t (·.2 (.tagLow a' v)) from
    sum_congr rfl fun U _ => same U, sub_sub_sub_cancel_right, ← sum_sub_distrib]
  simp only [map_sub, mul_sub]
/-- **Control.** With no mask the shown value is the tag itself. -/
theorem no_mask (ok : F.Ok) (ha : o.Tags a v) {χ} (hk : ∀ m, h.las .low (v, m) = F.keyLow χ m) (none' : ∀ U, (h.t U).2 (.tagLow a v) = 0) :
    (o.program' L).truth h x e (.tagLow a v) = ∑ i, F.weighLow χ i * F.embQ (coreValue o h.t h.car a i) := by
  rw [truth_low h x e ok ha hk, show tot h.t (·.2 (.tagLow a v)) = 0 from sum_eq_zero fun U _ => none' U, sub_zero]
end Tags
/-- **Control.** Whoever knows the key of a signer turns a reply that passes Check into one that passes on a low part that is false by `δ`. -/
theorem known_key (χ : F.Weights) (reply kept got : Tag F.rings) (W) (ψ mv δ : Vec 6 Fq)
    (h : reply + kept + got = tagOf χ W fun i => F.embQ (ψ i - mv i)) :
    (reply + tagOf χ 0 fun i => F.embQ (δ i)) + kept + got = tagOf χ W fun i => F.embQ ((ψ + δ) i - mv i) := by
  rw [add_right_comm reply, add_right_comm (reply + kept), h]
  refine Prod.ext ?_ (by simp [tagOf])
  simp only [tagOf, Prod.fst_add, ← sum_add_distrib, ← mul_add, ← map_add, Pi.add_apply, sub_add_eq_add_sub]
/-- **Control.** A false private reply is an error that Check sees: the same reply then fails. -/
theorem false_private {R : Wire.Rings p} (reply kept got d t : Tag R) (h : reply + kept + got = t) (ne : d ≠ 0) : reply + kept + (got + d) ≠ t :=
  fun z => ne (by rw [← add_assoc, h] at z; simpa using z)

/-! ## Deposits -/
/-- **Control.** If the hand pads of one kit serve a second kit, the difference of the two deposits holds no pad. -/
theorem reused_pads {R : Wire.Rings p} (C C' : Finset p.Party) (g : (z : Bytes ⊕ Table R) → Two (fun _ => Out) Table.Val z) (c m m' x x' κ κ' j)
    (same : g (.inr (.hands (.kit κ))) = g (.inr (.hands (.kit κ')))) :
    let s (κ : Name) : Hidden R := ⟨g (.inr .tagKeys), g (.inr (.blinds κ.1)), (g (.inr (.screens κ))).1, (g (.inr (.screens κ))).2⟩
    ∃ d d', fixed g (ownGive panel C C' c m x κ j (.kit κ)) = .pure d ∧ fixed g (ownGive panel C C' c m' x' κ' j (.kit κ')) = .pure d' ∧
      d - d' = (ownProducts C' (panel c) m (s κ) x j).part (.kit κ) - (ownProducts C' (panel c) m' (s κ') x' j).part (.kit κ') :=
  ⟨_, _, rfl, rfl, by rw [same]; exact add_sub_add_right_eq_sub ..⟩

/-! ## Refusals -/
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type} (N : Counts) (ν) (E : First.Ports F C C' Q A Z β B) (key : Key) (s : First.Home F C C')
/-- **Control.** A helper deposits once for each lot. -/
theorem deposit_twice {j y} (named) (h : (j, y) ∈ s.more.deposited) : turn panel N ν E key (.deposit j y named) s = pure (none, s) :=
  dif_neg fun ⟨_, z⟩ => z.2.1 h
/-- **Control.** A helper that has not passed the batch deposits nothing. -/
theorem deposit_early {j y} (named) (h : (j, Lot.batch y) ∉ s.more.taken) : turn panel N ν E key (.deposit j y named) s = pure (none, s) :=
  dif_neg fun ⟨_, z⟩ => h z.2.2.1
/-- **Control.** A signer refuses a batch of nonces whose pool it has not passed. -/
theorem other_pool {j} {o : F.Order} (ho : o.program = .nonces) (hj : j ∈ p.signers o.crew)
    (h : ∀ n, poolOf s.base.toFront o = some n → s.base.desk.book.status j n ≠ .passed) :
    turn panel N ν E key (.start j (.inl o)) s = pure (none, s) :=
  if_neg fun z => let ⟨n, _, a, _, _, _, b⟩ := z o rfl ho hj; h n a b
/-- **Control.** A signer opens in Release only after a true Check. -/
theorem unchecked {n i j} (reply) (h : ((n, i), j) ∉ s.more.checked) :
    turn panel N ν E key (.late (.act n (.release i j)) reply) s = pure ((none, none, False), s) :=
  if_neg fun z => h z.2.1
/-- **Control.** A signer answers once for each attempt. -/
theorem answer_twice {a j} (e) (h : (a, j) ∈ s.more.answered) : turn panel N ν E key (.answer a j e) s = pure (none, s) := by
  rw [turn]; split
  exacts [if_pos h, rfl]
/-- **Control.** On a frame with tags a batch of attempts is refused while an element of a tag key was not stored at the party's salt. -/
theorem no_tag_key (tg : F.tagged) {o : F.Order} (ho : o.program = .attempts) (L : F.Layout C C') {t : (F.setting C C').Store} {l}
    (h : t .low l = none) (j salt x address) : ¬ (o.request L).Fits j salt x address t := fun z => by
  have := z.2.2.2.1 .low l ⟨tg, ho⟩
  rw [h] at this; cases this

end MoulinCores.Run.First.Controls
