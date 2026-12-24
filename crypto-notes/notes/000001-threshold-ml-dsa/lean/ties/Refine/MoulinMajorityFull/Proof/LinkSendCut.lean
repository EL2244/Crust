import Refine.MoulinMajorityFull.Proof.Landed
import Refine.MoulinMajorityFull.Proof.LinkKeys
open Common _root_.Rust MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def replyFields (bare : Bool) (fs : List (MoulinMajority.Field G)) : List (MoulinMajority.Field G) :=
  if bare then fs.filter (fun f => !(f matches .echo ..)) else fs

def echoField : MoulinMajority.Field G → Bool | .echo .. => true | _ => false

omit X in
theorem cutAt_isSome_iff (bare : Bool) (l : Link G) (common private' : Bytes) :
    (cutAt bare l common private').isSome ↔ (cutBy (formsOf (·.common l.task) l.fields) common).isSome ∧
      (cutBy (formsOf (privateForms l.task l.party) (replyFields bare l.fields)) private').isSome := by
  unfold cutAt replyFields
  simp only [Option.pure_def, Option.bind_eq_bind, cut_common_forms, cut_private_forms]
  cases h1 : cutBy (formsOf (·.common l.task) l.fields) common <;>
    cases h2 : cutBy (formsOf (privateForms l.task l.party) (if bare then l.fields.filter (fun f => !(f matches .echo ..)) else l.fields)) private' <;>
    simp_all

omit X in
theorem fits_cut_spec (vs : Slice wire.Vector) (l : List (Form × ℕ)) (h : Shaped vs.val l)
    (hl : 8 * sizeOf' l + 64 ≤ Usize.max) (b : Slice U8) :
    wire.fits vs b ⦃ r => (r = true ↔ (cutBy l (bytes b.val)).isSome) ⦄ := by
  have hall := h.lenAll
  have hsane : ∀ v ∈ vs.val, Bits.Sane v := by
    intro v hv
    have hle : Bits.lenOf v ≤ Bits.lenAll vs.val := lenOf_le_lenAll hv
    rcases h.plain v hv with ⟨x, hx⟩ | ⟨n, a, b, c⟩
    · refine Bits.sane_form hx ?_
      rw [← Bits.lenOf_form hx]; omega
    · have e : v.count.val * v.bits.val = 8 * n := by rw [a, b]; ring
      unfold Bits.lenOf at hle
      rw [e] at hle
      refine ⟨by rw [b]; omega, fun h0 => absurd c h0, by rw [e]; omega⟩
  refine spec_mono (Bits.fits_spec vs b hsane (by omega)) fun r hr => ?_
  rw [hr, h.fits]

omit X in
private theorem cut_extend_spec {T : Type} (c : core.clone.Clone T) (hc : ∀ x, c.clone x = ok x) (v : alloc.vec.Vec T)
    (s : Slice T) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice c v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := c.clone) (s := s) fun _ _ => hc _)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split
  · rename_i h'; rw [Result.match.isOk, e, Result.ok.injEq] at h'; subst h'; simp
  all_goals simp_all

omit X in
theorem replyFields_take_drop (bare : Bool) (fs : List (MoulinMajority.Field G)) (k : ℕ) :
    replyFields bare fs = replyFields bare (fs.take k) ++ replyFields bare (fs.drop k) := by
  unfold replyFields
  split
  · rw [← List.filter_append, List.take_append_drop]
  · rw [List.take_append_drop]

omit X in
theorem replyFields_take_succ (bare : Bool) (fs : List (MoulinMajority.Field G)) (k : ℕ) (hk : k < fs.length) :
    replyFields bare (fs.take (k + 1)) = replyFields bare (fs.take k) ++
      (if bare = true ∧ echoField fs[k] = true then [] else [fs[k]]) := by
  unfold replyFields
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  split
  · rename_i hb; rw [List.filter_append]; simp only [hb, true_and]; split <;> (rename_i e; cases h : fs[k] <;> simp_all [echoField])
  · rename_i hb; simp_all

omit X in
theorem echo_route_iff {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {c : wire.Field} {f : MoulinMajority.Field G} (h : FieldIs t n kept c f) :
    (routeOf c matches .Echo _) = echoField f := by
  obtain ⟨-, -, h⟩ := h
  have key (k : ℕ) (hk : c.kind.val = k) (h8 : k < 8) : (routeOf c matches .Echo _) = decide (k = 2) := by
    rw [routeOf_kind hk h8]; interval_cases k <;> (try rfl)
  cases f with
  | batched w x => rw [routeOf_eight (by rw [h.1])]; rfl
  | toCoordinator w x =>
    rw [key _ h.1 (by split <;> norm_num)]
    split <;> (try rfl)
  | echo => rw [key _ h.1 (by norm_num)]; (try rfl)
  | clear _ => exact h.elim
  | packed m =>
    have e := h.1
    split at e
    · rw [routeOf_nine e]; rfl
    · rw [routeOf_ten e]; rfl
  | _ => rw [key _ h.1 (by norm_num)]; (try rfl)

omit X in
theorem link.Link.trade_loop0_spec (gok : G.Ok) {cr : quorum.Quorum} {t : MoulinMajority.Task G} (hc : QuorumIs cr t) (hs : Small t) (ok : t.Ok)
    (x : link.Link) (bare : Bool) (hmode : x.mode.val = 2 ↔ bare = true)
    (fields : alloc.vec.Vec wire.Field) {n : ℕ} {kept : Bool} (fs : List (MoulinMajority.Field G))
    (hf : List.Forall₂ (FieldIs t n kept) fields.val fs) (me : Usize) (hme : me.val < (allParties t).length)
    (hb : ∀ c ∈ fields.val, (allParties t).length * (c.entry.val.length + 32) ≤ Usize.max)
    (hroom : Loops.piecesCount (formsOf (privateForms t (allParties t)[me.val]) (replyFields bare fs)) ≤ Usize.max)
    (priv : alloc.vec.Vec wire.Vector) (i : Usize) (hi : i.val ≤ fields.val.length)
    (hp : FormedAs priv.val (formsOf (privateForms t (allParties t)[me.val]) (replyFields bare (fs.take i.val)))) :
    link.Link.trade_loop0 x fields me cr priv i ⦃ r => r.1 = x ∧
      FormedAs r.2.val (formsOf (privateForms t (allParties t)[me.val]) (replyFields bare fs)) ⦄ := by
  set φ := privateForms t (allParties t)[me.val] with hφ
  have hlen := hf.length_eq
  have hpre (k : ℕ) : Loops.piecesCount (formsOf φ (replyFields bare (fs.take k))) ≤ Usize.max := by
    have e : formsOf φ (replyFields bare fs) =
        formsOf φ (replyFields bare (fs.take k)) ++ formsOf φ (replyFields bare (fs.drop k)) := by
      rw [replyFields_take_drop bare fs k]; simp [formsOf, List.flatMap_append]
    have := Loops.piecesCount_append (formsOf φ (replyFields bare (fs.take k))) (formsOf φ (replyFields bare (fs.drop k)))
    rw [← e] at this
    omega
  have hform (k : ℕ) (hk : k < fs.length) (add : Bool) (hadd : add = true ↔ ¬ (bare = true ∧ echoField fs[k] = true)) :
      formsOf φ (replyFields bare (fs.take (k + 1))) =
        formsOf φ (replyFields bare (fs.take k)) ++ (if add then φ fs[k] else []) := by
    rw [replyFields_take_succ bare fs k hk]
    unfold formsOf
    rw [List.flatMap_append]
    congr 1
    by_cases hc' : bare = true ∧ echoField fs[k] = true
    · rw [if_pos hc', if_neg (fun ha => (hadd.1 ha) hc')]; rfl
    · rw [if_neg hc', if_pos (hadd.2 hc')]; simp
  unfold link.Link.trade_loop0
  refine loop.spec_decr_nat (fun y => fields.val.length - y.2.val)
    (fun y => y.2.val ≤ fields.val.length ∧ FormedAs y.1.val (formsOf φ (replyFields bare (fs.take y.2.val))))
    _ _ _ ?_ ⟨hi, hp⟩
  rintro ⟨pv, j⟩ ⟨a1, a2⟩
  unfold link.Link.trade_loop0.body
  dsimp only at *
  split
  · rename_i lt
    have hj : j.val < fields.val.length := by scalar_tac
    have hjf : j.val < fs.length := hlen ▸ hj
    have hF : FieldIs t n kept fields.val[j.val] fs[j.val] := hf.get (by simpa using hj) hjf
    have hbj := hb _ (List.getElem_mem hj)
    have add_one (pv' v : alloc.vec.Vec wire.Vector) (hpv : FormedAs pv'.val (formsOf φ (replyFields bare (fs.take j.val))))
        (hv : FormedAs v.val (φ fs[j.val]))
        (hadd : ¬ (bare = true ∧ echoField fs[j.val] = true)) :
        pv'.val.length + v.val.length ≤ Usize.max ∧
          FormedAs (pv'.val ++ v.val) (formsOf φ (replyFields bare (fs.take (j.val + 1)))) := by
      have hfo := hform j.val hjf true ⟨fun _ => hadd, fun _ => rfl⟩
      simp only [if_true] at hfo
      have h1 := (hpv.append hv).2
      have h2 := hpre (j.val + 1)
      rw [hfo] at h2
      simp only [List.length_append] at h1
      exact ⟨by omega, by rw [hfo]; exact hpv.append hv⟩
    have hr2 : (link.REPLAYS).val = 2 := by unfold link.REPLAYS; rfl
    split
    · rename_i hne
      have hbare : bare = false := by
        cases hb2 : bare
        · rfl
        · exact absurd (hmode.2 hb2) (by rw [← hr2]; simpa using hne)
      step as ⟨f, hfv⟩
      rw [hfv] at *
      step with field_private_in_spec gok hc hs ok hF me hme hbj as ⟨v, hv⟩
      obtain ⟨hroom', hforms⟩ := add_one pv v a2 hv (by simp [hbare])
      step with cut_extend_spec wire.Vector.Insts.CoreCloneClone (fun _ => rfl) pv (alloc.vec.Vec.deref v)
        (by simpa [alloc.vec.Vec.deref] using hroom') as ⟨w, hw⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, by rw [hj', hw]; simpa [alloc.vec.Vec.deref] using hforms, by scalar_tac⟩
    · rename_i heq
      have hbare : bare = true := hmode.1 (by rw [← hr2]; simpa using heq)
      step as ⟨f, hfv⟩
      step as ⟨r, hr⟩
      step as ⟨b, hb'⟩
      have hbe : b = echoField fs[j.val] := by
        rw [hb', hr, hfv]; exact echo_route_iff hF
      split
      · rename_i hbt
        have he : echoField fs[j.val] = true := by rw [← hbe]; exact hbt
        step as ⟨j', hj'⟩
        refine ⟨by rw [hj']; omega, ?_, by rw [hj']; omega⟩
        rw [hj', hform j.val hjf false ⟨fun h => absurd h (by simp), fun h => absurd ⟨hbare, he⟩ h⟩]
        simpa using a2
      · rename_i hbf
        have he : echoField fs[j.val] = false := by rw [← hbe]; simpa using hbf
        step as ⟨f1, hfv1⟩
        rw [hfv1] at *
        step with field_private_in_spec gok hc hs ok hF me hme hbj as ⟨v, hv⟩
        obtain ⟨hroom', hforms⟩ := add_one pv v a2 hv (by simp [he])
        step with cut_extend_spec wire.Vector.Insts.CoreCloneClone (fun _ => rfl) pv (alloc.vec.Vec.deref v)
          (by simpa [alloc.vec.Vec.deref] using hroom') as ⟨w, hw⟩
        step as ⟨j', hj'⟩
        refine ⟨by rw [hj']; omega, by rw [hj', hw]; simpa [alloc.vec.Vec.deref] using hforms, by rw [hj']; omega⟩
  · rename_i ge
    simp only [spec_ok]
    have e : j.val = fields.val.length := by scalar_tac
    refine ⟨by simp, ?_⟩
    rw [e, hlen, List.take_length] at a2
    exact a2

omit X in
theorem landed_at_is (gok : G.Ok) {t : MoulinMajority.Task G} (fields : alloc.vec.Vec wire.Field) (reply : link.Reply) (place : Usize)
    (crew : alloc.sync.Arc quorum.Quorum) (hc : QuorumIs crew.val t) (hs : Small t) (ok : t.Ok) {n : ℕ} {kept : Bool}
    (fs : List (MoulinMajority.Field G)) (hf : List.Forall₂ (FieldIs t n kept) fields.val fs)
    (hshort : 8 * (bytes reply.common.val.val).length + 64 ≤ Usize.max ∧ 8 * (bytes reply.private.val).length + 64 ≤ Usize.max)
    (hvecs : ∀ c ∈ fields.val, (allParties t).length * (c.entry.val.length + c.other_entry.val.length + 32) ≤ Usize.max) :
    link.received.Received.«at» fields reply place crew ⦃ r =>
      LandedAt r t n kept fs (bytes reply.common.val.val) (bytes reply.private.val) ∧ r.fields = fields ∧ r.place = place ∧
        ∀ e ∈ r.held.val, e.val = [] ⦄ := by
  refine spec_mono (landed_at_spec fields reply place crew) fun r ⟨h1, h2, h3, h4, h5, h6⟩ => ?_
  refine ⟨⟨by rw [h4]; exact hc, hs, ok, gok, by rw [h1]; exact hf, by rw [h2], by rw [h2], ?_, hshort,
    by rw [h1]; exact hvecs⟩, h1, h3, h6⟩
  rw [h5, ← hf.length_eq]

end Refine.MoulinMajorityFull
