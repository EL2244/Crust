import Refine.MoulinMajorityFull.Proof.LinkFormLength
import Refine.MoulinMajorityFull.Proof.LinkFormSize
import Refine.MoulinMajorityFull.Proof.LinkRoute
open MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup}

def chunkLen (l : Link G) (j : Party G) (bare : Bool) (f : MoulinMajority.Field G) : ℕ :=
  if j ∈ f.senders l.task then entrySize l j f + (if bare then 0 else 32 * tagCount l.task j f) else 0

theorem tagsIn_eq {t : MoulinMajority.Task G} (ht : t.Ok) {n : ℕ} {kept : Bool} {c : wire.Field} {f : MoulinMajority.Field G} (hf : FieldIs t n kept c f)
    {p : ℕ} (hp : p < (allParties t).length) :
    (if (∃ w, routeOf c = .Echo w ∨ routeOf c = .Spread w) ∧ inSide t c.from p
      then 32 * ((targetParties t c.to).length - if inTarget t c.to p then 1 else 0) else 0) =
      if (allParties t)[p] ∈ f.senders t then 32 * tagCount t (allParties t)[p] f else 0 := by
  have hfrom : inSide t c.from p ↔ (allParties t)[p] ∈ f.senders t := by rw [inSide_iff ht _ hp, hf.1]
  have hk := hf.2.2
  cases f with
  | echo w s to' x more =>
    obtain ⟨k2, -, -, -, hto, -⟩ := hk
    have hr : routeOf c = .Echo c.name := by rw [routeOf_kind k2 (by norm_num)]; rfl
    rw [others_targets ht _ hp, hto]
    by_cases hs : (allParties t)[p] ∈ (Field.echo w s to' x more : MoulinMajority.Field G).senders t
    · rw [if_pos ⟨⟨c.name, .inl hr⟩, hfrom.2 hs⟩, if_pos hs]; rfl
    · rw [if_neg (fun h => hs (hfrom.1 h.2)), if_neg hs]
  | batched w x =>
    obtain ⟨k8, -, -, -, hto, -, z⟩ := hk
    have hr : routeOf c = .Spread c.name := routeOf_eight (by omega)
    rw [others_targets ht _ hp, targetParties_zero z, hto]
    by_cases hs : (allParties t)[p] ∈ (Field.batched w x : MoulinMajority.Field G).senders t
    · rw [if_pos ⟨⟨c.name, .inr hr⟩, hfrom.2 hs⟩, if_pos hs]; rfl
    · rw [if_neg (fun h => hs (hfrom.1 h.2)), if_neg hs]
  | _ =>
    have hno : ¬ ∃ w, routeOf c = .Echo w ∨ routeOf c = .Spread w := by
      rintro ⟨w, h | h⟩
      · obtain ⟨_, _, _, _, _, e⟩ := hf.of_echo h; cases e
      · obtain ⟨_, _, e⟩ := hf.of_spread h; cases e
    rw [if_neg (fun h => hno h.1)]; split_ifs <;> simp [tagCount]

theorem chunkStep_spec {t : MoulinMajority.Task G} {cr : quorum.Quorum} (hc : QuorumIs cr t) (hs : Small t) (ht : t.Ok)
    (hb : 32 * (allParties t).length ≤ Usize.max) (lk : link.Link) (hp : lk.place.val < (allParties t).length) (mode : U64)
    (bare : Bool) (hm : mode = link.REPLAYS ↔ bare = true) (fields : Slice wire.Field) (k : Usize)
    (hk : k.val < fields.val.length) {n : ℕ} {kept : Bool} {f : MoulinMajority.Field G} (hf : FieldIs t n kept (fields.val[k.val]) f)
    (l : Link G) (hl : l.task = t)
    (hsent : (fields.val[k.val]).sent_in cr lk.place ⦃ r => Bits.lenAll r.val =
      (if (allParties t)[lk.place.val] ∈ f.senders t then entrySize l (allParties t)[lk.place.val] f + 32 * tagCount t (allParties t)[lk.place.val] f else 0) ∧
      (∀ v ∈ r.val, v.count.val * v.bits.val ≤ Usize.max) ∧ Bits.lenAll r.val ≤ Usize.max ⦄) :
    chunkStep lk mode fields cr k ⦃ r => r.val = chunkLen l (allParties t)[lk.place.val] bare f ⦄ := by
  have e := tagsIn_eq ht hf hp
  subst hl
  unfold chunkStep chunkLen
  by_cases hr : mode = link.REPLAYS
  · have hbare : bare = true := hm.1 hr
    rw [if_pos hr]
    step as ⟨x', hx'⟩
    subst hx'
    refine spec_bind (Loops.tags_in_spec' hc hs hb _ lk.place) fun u hu => ?_
    rw [e] at hu
    step as ⟨f', hf'⟩
    subst hf'
    refine spec_bind hsent fun v ⟨hv, hv1, hv2⟩ => ?_
    have dv : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
    refine spec_bind (Bits.wire_len_spec _ (dv ▸ hv1) (dv ▸ hv2)) fun i3 hi3 => ?_
    rw [dv, hv] at hi3
    simp only [hbare, if_true, Nat.add_zero]
    split_ifs at hu hi3 ⊢ with hsd
    · step*
    · step*
  · have hbare : bare = false := by cases bare <;> simp_all
    rw [if_neg hr]
    simp only [bind_tc_ok]
    step as ⟨f', hf'⟩
    subst hf'
    refine spec_bind hsent fun v ⟨hv, hv1, hv2⟩ => ?_
    have dv : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
    refine spec_bind (Bits.wire_len_spec _ (dv ▸ hv1) (dv ▸ hv2)) fun i3 hi3 => ?_
    rw [dv, hv] at hi3
    simp only [hbare, Bool.false_eq_true, if_false]
    split_ifs at hi3 ⊢ with hsd
    · step*
    · step*

theorem sizeOf'_tags' {β : Type} (l : List β) (k : ℕ) : sizeOf' (l.map fun _ => (([] : Form), k)) = k * l.length := by
  induction l with
  | nil => simp [sizeOf']
  | cons a l ih => rw [List.map_cons, sizeOf'_cons, ih]; simp [Form.size]; ring

theorem bits_le_lenOf (v : wire.Vector) : v.count.val * v.bits.val ≤ 8 * Bits.lenOf v := by
  unfold Bits.lenOf; omega

theorem sent_in_len (gok : G.Ok) {t : MoulinMajority.Task G} {cr : quorum.Quorum} (hc : QuorumIs cr t) (hs : Small t) (ht : t.Ok) {n : ℕ}
    {kept : Bool} {c : wire.Field} {f : MoulinMajority.Field G} (hf : FieldIs t n kept c f) (l : Link G) (hl : l.task = t) (hn : l.n = n)
    (hoct : (∀ s, f ≠ .octets s) ∨ t.receivers = ∅)
    (hb : (allParties t).length * (c.entry.val.length + c.other_entry.val.length + 33) ≤ Usize.max) (p : Usize)
    (hp : p.val < (allParties t).length)
    (hbig : 8 * (if (allParties t)[p.val] ∈ f.senders t then entrySize l (allParties t)[p.val] f + 32 * tagCount t (allParties t)[p.val] f
      else 0) ≤ Usize.max) :
    c.sent_in cr p ⦃ r => Bits.lenAll r.val =
      (if (allParties t)[p.val] ∈ f.senders t then entrySize l (allParties t)[p.val] f + 32 * tagCount t (allParties t)[p.val] f else 0) ∧
      (∀ v ∈ r.val, v.count.val * v.bits.val ≤ Usize.max) ∧ Bits.lenAll r.val ≤ Usize.max ⦄ := by
  have hfrom : inSide t c.from p.val ↔ (allParties t)[p.val] ∈ f.senders t := by rw [inSide_iff ht _ hp, hf.1]
  suffices h : c.sent_in cr p ⦃ r => Bits.lenAll r.val =
      (if (allParties t)[p.val] ∈ f.senders t then entrySize l (allParties t)[p.val] f + 32 * tagCount t (allParties t)[p.val] f else 0) ⦄ by
    refine spec_mono h fun r hr => ⟨hr, fun v hv => ?_, by omega⟩
    have := bits_le_lenOf v; have := lenOf_le_lenAll hv; omega
  cases f with
  | ciphertexts by' to' =>
    refine spec_mono (Loops.sent_in_caps_spec' hc hs ht hf p hp) fun r hr => ?_
    rw [hr.lenAll]
    by_cases hsd : (allParties t)[p.val] ∈ (Field.ciphertexts by' to' : MoulinMajority.Field G).senders t
    · rw [if_pos (hfrom.2 hsd), if_pos hsd, sizeOf'_tags']; simp [entrySize, tagCount, hl]
    · rw [if_neg (fun h => hsd (hfrom.1 h)), if_neg hsd]; rfl
  | _ =>
    refine spec_mono (field_sent_in_spec gok hc hs ht hf (by simp) l hl hn hoct hb p hp) fun r hr => ?_
    rw [(formsAre_self hr.1).lenAll, hr.2.1]
    split_ifs with hsd
    · subst hl
      refine sentForm_size l _ _ hsd ?_
      intro a b h; cases h
    · unfold ByteBlame.sentForm; rw [if_pos (by rw [hl]; exact hsd)]; rfl
end Refine.MoulinMajorityFull
