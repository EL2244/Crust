import Refine.MoulinMajorityFull.Proof.LinkSendAll
import Refine.MoulinMajorityFull.Proof.LinkSendList
open _root_.Rust MoulinMajority
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup} [X : MoulinMajority.Rust.Ext]

omit X in
theorem reply_codeFields (t : MoulinMajority.Task G) (j : Party G) (bare : Bool) (fs : List (MoulinMajority.Field G)) :
    formsOf (privateForms t j) (replyFields bare (codeFields fs)) = formsOf (privateForms t j) (replyFields bare fs) := by
  unfold replyFields
  split
  · rw [codeFields, List.filter_comm]; exact flatMap_codeFields _ (fun _ => rfl) _
  · exact flatMap_codeFields _ (fun _ => rfl) _

theorem trade_reply_spec {x : link.Link} {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)}
    {msg : alloc.vec.Vec U8} {lst : alloc.vec.Vec (Usize × secret.Secret (alloc.vec.Vec U8))}
    (hml : x.form (alloc.vec.Vec.deref fs) dt = ok (msg, lst)) {sd : quorum.Side} (hsd : wire.senders (alloc.vec.Vec.deref fs) = ok sd)
    {rg : core.ops.range.Range Usize} (hrg : x.quorum.val.places sd = ok rg) {rep : link.Reply} {l' : link.line.Line}
    (hw : x.wait (sentCode rg x.place msg) ⦃ y => y = (.Ok rep, { x with line := l' }) ⦄)
    (gok : G.Ok) {t : MoulinMajority.Task G} (hc : QuorumIs x.quorum.val t) (hs : Small t) (ok : t.Ok) {n : ℕ} {kept : Bool}
    {l : Link G} (hlt : l.task = t) (hln : l.n = n) {flds : List (MoulinMajority.Field G)} (hlf : codeFields l.fields = flds) (hcl : Cleared t l.fields)
    (hf : List.Forall₂ (FieldIs t n kept) fs.val flds) (bare : Bool) (hmode : x.mode.val = 2 ↔ bare = true)
    (hpl : x.place.val < (allParties t).length) (hseat : (allParties t)[x.place.val] = l.party)
    (hone : (flds.filter fun f => Listed f && decide (l.party ∈ f.senders t)).length ≤ 1)
    (hlisted : lst.val.map (fun y => (y.1.val, (show alloc.vec.Vec U8 from y.2).val)) = listedOf fs.val dt.val t l.party flds)
    (hsizes : ∀ c ∈ fs.val, (allParties t).length * (c.entry.val.length + c.other_entry.val.length + 33) ≤ Usize.max)
    (hpieces : Loops.piecesCount (flds.flatMap (commonAt t)) + Loops.packedCount flds ≤ Usize.max ∧
      Loops.piecesCount (formsOf (privateForms t l.party) (replyFields bare flds)) ≤ Usize.max)
    (hforms : 8 * sizeOf' (formsOf (commonAt t) flds) + 64 ≤ Usize.max ∧
      8 * sizeOf' (formsOf (privateForms t l.party) (replyFields bare flds)) + 64 ≤ Usize.max)
    (hshort : 8 * (bytes rep.common.val.val).length + 64 ≤ Usize.max ∧ 8 * (bytes rep.private.val).length + 64 ≤ Usize.max)
    (hloop2 : ∀ ld cx, cutAt bare l (bytes rep.common.val.val) (bytes rep.private.val) = some cx → ListedPasses cx l.party flds dt.val →
      LandedAt ld t n kept flds (bytes rep.common.val.val) (bytes rep.private.val) → ld.fields = fs → ld.place = x.place →
      bare = false → ∃ y, ({ x with line := l' } : link.Link).trade_loop2 ld 0#usize = Aeneas.Std.Result.ok y) :
    x.trade fs dt ⦃ y => match cutAt bare l (bytes rep.common.val.val) (bytes rep.private.val) with
      | none => y = (.Err (.Failed .Encoding), { x with line := l' })
      | some cx => ∃ ld, LandedAt ld t n kept flds (bytes rep.common.val.val) (bytes rep.private.val) ∧ ld.fields = fs ∧
          ld.place = x.place ∧ (∀ e ∈ ld.held.val, e.val = []) ∧
          (¬ ListedPasses cx l.party flds dt.val → y = (.Err (.Failed .OwnEntry), { x with line := l' })) ∧
          (ListedPasses cx l.party flds dt.val → bare = true → y = (.Ok ld, { x with line := l' })) ∧
          (ListedPasses cx l.party flds dt.val → bare = false →
            ({ x with line := l' } : link.Link).trade_loop2 ld 0#usize = Aeneas.Std.Result.ok y) ⦄ := by
  unfold link.Link.trade
  simp only [alloc.sync.Arc.Insts.CoreCloneClone.clone, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind (link.entries_spec dt) fun v hv => ?_
  have hvd : dt = v := ((alloc.vec.Vec.eq_iff v dt).2 hv).symm
  subst hvd
  refine spec_bind (Pₘ := fun y => y = (msg, lst)) (by rw [hml]; exact (spec_ok _).2 rfl) ?_
  rintro ⟨message, listed⟩ hq
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  refine spec_bind (Pₘ := fun s2 => s2 = sd) (by rw [hsd]; exact (spec_ok _).2 rfl) fun s2 hs2 => ?_
  subst hs2
  refine spec_bind (Pₘ := fun r => r = rg) (by rw [hrg]; exact (spec_ok _).2 rfl) fun rg' hrg' => ?_
  subst hrg'
  refine spec_bind (Pₘ := fun y => y = sentCode rg' x.place message) ?_ fun sent hsent => ?_
  · unfold sentCode; split_ifs <;> simp_all
  subst hsent
  refine spec_bind hw ?_
  rintro ⟨r, s1⟩ hq
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  refine spec_bind (Pₘ := fun cf => cf = .Continue rep) (by rw [LinkSend.branch_ok]; exact (spec_ok _).2 rfl) fun cf hcf => ?_
  subst hcf
  have hdval : ∀ {T : Type} (v : alloc.vec.Vec T), (alloc.vec.Vec.deref v).val = v.val := by
    intro T v; simp [alloc.vec.Vec.deref]
  have hdv := hdval fs
  have hb0 : ∀ c ∈ fs.val, (allParties t).length * (c.entry.val.length + 32) ≤ Usize.max :=
    fun c hc' => le_trans (Nat.mul_le_mul_left _ (by omega)) (hsizes c hc')
  have hbC : ∀ c ∈ (alloc.vec.Vec.deref fs).val, (allParties t).length * (c.entry.val.length + c.other_entry.val.length) ≤ Usize.max :=
    fun c hc' => le_trans (Nat.mul_le_mul_left _ (by omega)) (hsizes c (hdv ▸ hc'))
  have hroom : Loops.piecesCount (formsOf (privateForms t (allParties t)[x.place.val]) (replyFields bare flds)) ≤ Usize.max := by
    rw [hseat]; exact hpieces.2
  refine spec_bind (link.Link.trade_loop0_spec gok hc hs ok ({ x with line := l' }) bare hmode fs flds hf x.place hpl hb0 hroom
    (alloc.vec.Vec.new wire.Vector) 0#usize (by simp) (by simpa [replyFields, formsOf] using formed_nil)) ?_
  rintro ⟨self2, priv⟩ ⟨h1, h2⟩
  dsimp only at h1
  subst h1
  refine spec_bind (wire_common_form_spec hc hs ok (alloc.vec.Vec.deref fs) flds (hdv ▸ hf) hbC hpieces.1) fun v1 hv1 => ?_
  refine spec_bind (fits_cut_spec (alloc.vec.Vec.deref v1) (formsOf (commonAt t) flds) (by rw [hdval]; exact hv1) hforms.1
    (alloc.vec.Vec.deref rep.common.val)) fun b hb => ?_
  rw [hdval] at hb
  have hseat' : (allParties t)[x.place.val] = l.party := hseat
  refine spec_bind (Pₘ := fun b1 => (b1 = true ↔ (cutBy (formsOf (commonAt t) flds) (bytes rep.common.val.val)).isSome ∧
      (cutBy (formsOf (privateForms t l.party) (replyFields bare flds)) (bytes rep.private.val)).isSome)) ?_ fun b1 hb1 => ?_
  · by_cases hbt : b = true
    · rw [if_pos hbt]
      refine spec_mono (fits_cut_spec (alloc.vec.Vec.deref priv) (formsOf (privateForms t l.party) (replyFields bare flds))
        (by rw [hdval, ← hseat']; exact h2.1) hforms.2 (alloc.vec.Vec.deref rep.private)) fun r hr => ?_
      rw [hdval] at hr
      rw [hr]; exact ⟨fun h => ⟨hb.1 hbt, h⟩, fun h => h.2⟩
    · rw [if_neg hbt]
      refine (spec_ok _).2 ?_
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro h; exact absurd (hb.2 h) hbt
  refine spec_bind (link.in_range_spec b1) fun r1 hr1 => ?_
  subst hr1
  have hcs : (cutAt bare l (bytes rep.common.val.val) (bytes rep.private.val)).isSome ↔ b1 = true := by
    rw [cutAt_isSome_iff, hb1, ← hlf, hcl.common, reply_codeFields, hlt]
  have hck (a : Bool) : moulin_majority_full.check Test.OwnEntry a = Aeneas.Std.Result.ok (if a then .Ok () else .Err (.Failed .OwnEntry)) := by
    cases a <;> simp [moulin_majority_full.check, holds]
  cases hcut : cutAt bare l (bytes rep.common.val.val) (bytes rep.private.val) with
  | none =>
    have hb1f : b1 = false := by
      rw [hcut] at hcs; simpa using hcs.symm
    subst hb1f
    refine spec_bind (Pₘ := fun cf => cf = .Break (.Err (.Failed .Encoding))) (by simp) fun cf hcf => ?_
    subst hcf
    refine spec_bind (Pₘ := fun r => r = .Err (.Failed .Encoding)) (by simp) fun r hr => ?_
    subst hr
    exact (spec_ok _).2 rfl
  | some cx =>
    have hb1t : b1 = true := by
      rw [hcut] at hcs; simpa using hcs
    subst hb1t
    refine spec_bind (Pₘ := fun cf => cf = .Continue ()) (by simp) fun cf hcf => ?_
    subst hcf
    have hvecs : ∀ c ∈ fs.val, (allParties t).length * (c.entry.val.length + c.other_entry.val.length + 32) ≤ Usize.max :=
      fun c hc' => le_trans (Nat.mul_le_mul_left _ (by omega)) (hsizes c hc')
    refine spec_bind (landed_at_is gok fs rep x.place x.quorum hc hs ok flds hf hshort hvecs) ?_
    rintro ld ⟨hld, hldf, hldp, hheld⟩
    have hcr : CutReads cx t flds (bytes rep.common.val.val) := by subst hlt hlf; exact cutReads_of hcut hcl
    have hme : (allParties t)[x.place.val]? = some ({ l := l } : Here G).l.party := by
      rw [List.getElem?_eq_getElem hpl, hseat']
    have hfH : List.Forall₂ (FieldIs t ({ l := l } : Here G).l.n kept) fs.val flds := by
      show List.Forall₂ (FieldIs t l.n kept) fs.val flds; rw [hln]; exact hf
    have hldH : LandedAt ld t ({ l := l } : Here G).l.n kept flds (bytes rep.common.val.val) (bytes rep.private.val) := by
      show LandedAt ld t l.n kept flds _ _; rw [hln]; exact hld
    refine spec_bind (trade_listed_spec (H := { l := l }) gok hlt hfH hone hldH hcr x.place hme listed hlisted)
      fun agree hag => ?_
    subst hag
    refine spec_bind (Pₘ := fun r => r = if decide (ListedPasses cx l.party flds dt.val) then .Ok () else .Err (.Failed .OwnEntry))
      (by rw [hck]; exact (spec_ok _).2 rfl) fun r2 hr2 => ?_
    subst hr2
    by_cases hlp : ListedPasses cx l.party flds dt.val
    ·
      rw [decide_eq_true hlp]
      refine spec_bind (Pₘ := fun cf => cf = .Continue ()) (by simp) fun cf hcf' => ?_
      subst hcf'
      by_cases hbare : bare = true
      · have hm2 : x.mode.val = 2 := hmode.2 hbare
        have heq : x.mode = link.REPLAYS := by
          rw [link.REPLAYS]; exact UScalar.eq_of_val_eq (by rw [hm2]; rfl)
        have hm : ¬ ((x.mode != link.REPLAYS) = true) := by rw [heq]; simp
        rw [if_neg hm]
        exact (spec_ok _).2 ⟨ld, hld, hldf, hldp, hheld, fun h => absurd hlp h, fun _ _ => rfl,
          fun _ hb' => absurd hbare (by rw [hb']; simp)⟩
      · have hbf : bare = false := by simpa using hbare
        have hne : x.mode.val ≠ 2 := fun h => hbare (hmode.1 h)
        have hm : (x.mode != link.REPLAYS) = true := by
          rw [link.REPLAYS]; simp only [bne_iff_ne, ne_eq]
          intro h; exact hne (by rw [h]; rfl)
        rw [if_pos hm]
        obtain ⟨y, hy⟩ := hloop2 ld cx hcut hlp hld hldf hldp hbf
        rw [hy]
        exact (spec_ok _).2 ⟨ld, hld, hldf, hldp, hheld, fun h => absurd hlp h, fun _ hb' => absurd hb' hbare, fun _ _ => hy⟩
    ·
      rw [decide_eq_false hlp]
      refine spec_bind (Pₘ := fun cf => cf = .Break (.Err (.Failed .OwnEntry))) (by simp) fun cf hcf' => ?_
      subst hcf'
      refine spec_bind (Pₘ := fun r => r = .Err (.Failed .OwnEntry)) (by simp) fun r hr => ?_
      subst hr
      exact (spec_ok _).2 ⟨ld, hld, hldf, hldp, hheld, fun _ => rfl, fun h => absurd h hlp, fun h => absurd h hlp⟩
end Refine.MoulinMajorityFull
