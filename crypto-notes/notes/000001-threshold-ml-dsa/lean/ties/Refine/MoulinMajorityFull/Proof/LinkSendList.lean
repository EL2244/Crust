import Refine.MoulinMajorityFull.Proof.LinkForm
import Refine.MoulinMajorityFull.Proof.LinkSendListNonce
import Refine.MoulinMajorityFull.Proof.LinkSendReads
open Common _root_.Rust MoulinMajority
open moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem list_vec_index_full_spec (v : alloc.vec.Vec U8) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) v () ⦃ s => s.val = v.val ⦄ := by
  simp [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index]
  rfl

def keptBytes (y : Usize × secret.Secret (alloc.vec.Vec U8)) : Bytes := bytes (show alloc.vec.Vec U8 from y.2).val

omit X in
theorem link.Link.trade_loop1_spec (me : Usize) (listed : alloc.vec.Vec (Usize × secret.Secret (alloc.vec.Vec U8)))
    (ld : Received) (E : ℕ → Bytes)
    (hE : ∀ k (hk : k < listed.val.length), ld.entry (listed.val[k]'hk).1 me ⦃ s => bytes s.val = E k ⦄)
    (agree : Bool) (k0 : Usize) (hk0 : k0.val ≤ listed.val.length) :
    link.Link.trade_loop1 me listed ld agree k0 ⦃ r => r = (agree && decide (∀ k (hk : k < listed.val.length), k0.val ≤ k →
      E k = keptBytes (listed.val[k]'hk))) ⦄ := by
  let P (j : ℕ) : Prop := ∀ k (hk : k < listed.val.length), k0.val ≤ k → k < j → E k = keptBytes (listed.val[k]'hk)
  unfold link.Link.trade_loop1
  refine loop.spec_decr_nat (fun y => listed.val.length - y.2.val)
    (fun y => k0.val ≤ y.2.val ∧ y.2.val ≤ listed.val.length ∧ y.1 = (agree && decide (P y.2.val))) _ _ _ ?_
    ⟨le_rfl, hk0, by simp [P]; intro k _ h1 h2; omega⟩
  rintro ⟨ag, k⟩ ⟨a1, a2, a3⟩
  unfold link.Link.trade_loop1.body
  dsimp only at *
  split
  · rename_i lt
    have hk : k.val < listed.val.length := by scalar_tac
    have step1 : P (k.val + 1) ↔ P k.val ∧ E k.val = keptBytes (listed.val[k.val]'hk) := by
      constructor
      · intro h; exact ⟨fun j hj h1 h2 => h j hj h1 (by omega), h k.val hk a1 (by omega)⟩
      · rintro ⟨h, e⟩ j hj h1 h2
        rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | h2
        · exact h j hj h1 h2
        · subst h2; exact e
    by_cases hag : ag = true
    · simp only [hag, ↓reduceIte]
      step as ⟨p, hp⟩
      have e1 : p = listed.val[k.val]'hk := by
        rw [hp]
      rw [e1]
      have hE' := hE k.val hk
      generalize hpk : listed.val[k.val]'hk = pk at hE'
      obtain ⟨i1, w⟩ := pk
      dsimp only at hE' ⊢
      step with hE' as ⟨s, hs⟩
      step as ⟨q, hq⟩
      obtain ⟨a, b⟩ := q
      have hb : b = w := (Prod.mk.inj (hq.trans hpk)).2
      subst hb
      simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
      step with list_vec_index_full_spec as ⟨s2, hs2⟩
      rw [Code.slice_eq]
      simp only [bind_tc_ok]
      step as ⟨k', hk'⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [hk']
      have hagr : agree = true ∧ P k.val := by
        rw [hag] at a3; simpa using a3.symm
      rw [hagr.1, Bool.true_and]
      refine decide_eq_decide.mpr ?_
      rw [step1]
      have hkb : keptBytes (listed.val[k.val]'hk) = bytes (b : alloc.vec.Vec U8).val := by rw [hpk]; rfl
      rw [hkb, hs, hs2]
      exact ⟨fun h => ⟨hagr.2, h⟩, fun h => h.2⟩
    · simp only [Bool.not_eq_true] at hag
      simp only [hag, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
      step as ⟨k', hk'⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [a3] at hag
      cases hagr : agree <;> simp_all
  · rename_i ge
    simp only [spec_ok]
    have e : k.val = listed.val.length := by scalar_tac
    rw [a3, e]
    congr 1
    refine decide_eq_decide.mpr ⟨fun h j hj h1 => h j hj h1 hj, fun h j hj h1 _ => h j hj h1⟩

def ListedPasses (x : Cut G) (seat : Party G) (fields : List (MoulinMajority.Field G)) (dt : List (alloc.vec.Vec U8)) : Prop :=
  ∀ y, x.listed seat = some y → ∀ i, fields[i]? = some y.1 → y.2 = bytes (dt.getD i (alloc.vec.Vec.new U8)).val

omit X in
theorem entry_listed {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {flds : List (MoulinMajority.Field G)} {ld : Received}
    {common private' : Bytes} (hld : LandedAt ld t n kept flds common private') (hc : CommonFitsAt t flds common)
    {j : Party G} (i : ℕ) (hi : i < flds.length) (hL : ListsAt t j flds[i] = true) (me : Usize)
    (hme : (allParties t)[me.val]? = some j) (iu : Usize) (hiu : iu.val = i) :
    ld.entry iu me ⦃ s => bytes s.val = pieceAt (fieldForms (·.common t) flds i) ((flds[i].senders t).idxOf j)
      (bytesOf (commonAt t) flds i common) ⦄ := by
  have hl : Listed flds[i] = true ∧ j ∈ flds[i].senders t := by simpa [ListsAt] using hL
  have hix : i < ld.fields.val.length := hld.fields.length_eq ▸ hi
  have hF : FieldIs t n kept (ld.fields.val[i]'hix) flds[i] := hld.fields.get hix hi
  have hp := place_idx hF hld.ok hl.2 hme
  subst hiu
  have hk := List.idxOf_lt_length_of_mem hl.2
  by_cases hn : flds[iu.val] = .nonces
  · exact landed_entry_nonces hld hc iu hi hn _ hk me hp
  · have hle : (∃ f, flds[iu.val] = .list f) ∨ ∃ w a b f m, flds[iu.val] = .echo w a b f m := by
      have := hl.1
      revert hn this
      cases flds[iu.val] <;> simp [Listed]
    exact landed_entry_at hld hc iu hi hle _ hk me hp

theorem trade_listed_spec (_ok : G.Ok) {H : Here G} {t : MoulinMajority.Task G} (_ht : H.l.task = t) {flds : List (MoulinMajority.Field G)}
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {kept : Bool}
    (hfs : List.Forall₂ (FieldIs t H.l.n kept) fs.val flds)
    (hone : (flds.filter fun f => Listed f && decide (H.l.party ∈ f.senders t)).length ≤ 1)
    {ld : Received} {common private' : Bytes} (hld : LandedAt ld t H.l.n kept flds common private')
    {x : Cut G} (hcut : CutReads x t flds common) (me : Usize) (hme : (allParties t)[me.val]? = some H.l.party)
    (listed : alloc.vec.Vec (Usize × secret.Secret (alloc.vec.Vec U8)))
    (hlisted : listed.val.map (fun y => (y.1.val, (show alloc.vec.Vec U8 from y.2).val)) =
      listedOf fs.val dt.val t H.l.party flds) :
    link.Link.trade_loop1 me listed ld true 0#usize ⦃ r => r = decide (ListedPasses x H.l.party flds dt.val) ⦄ := by
  set j := H.l.party
  have hlen : fs.val.length = flds.length := hfs.length_eq
  have hq : ∀ i, ((∃ f, flds[i]? = some f ∧ j ∈ f.senders t) ∧ ∃ c, fs.val[i]? = some c ∧ (c.kind.val = 0 ∨ c.kind.val = 2)) ↔
      (∃ hi : i < flds.length, ListsAt t j flds[i] = true) := fun i => by
    constructor
    · rintro ⟨⟨f, hf, hs⟩, c, hc', hk⟩
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hf
      obtain ⟨hic, rfl⟩ := List.getElem?_eq_some_iff.1 hc'
      refine ⟨hi, ?_⟩
      have h1 := (kind_listed (hfs.get hic hi)).1 hk
      have h2 : Listed flds[i] = true := by simpa using h1
      simp [ListsAt, h2, hs]
    · rintro ⟨hi, hL⟩
      have hl : Listed flds[i] = true ∧ j ∈ flds[i].senders t := by simpa [ListsAt] using hL
      have hic : i < fs.val.length := hlen ▸ hi
      exact ⟨⟨_, List.getElem?_eq_getElem hi, hl.2⟩, _, List.getElem?_eq_getElem hic,
        (kind_listed (hfs.get hic hi)).2 (by simpa using hl.1)⟩
  have hc := hcut.fits
  by_cases hex : ∃ i0, ∃ h0 : i0 < flds.length, ListsAt t j flds[i0] = true
  ·
    obtain ⟨i0, h0, hA⟩ := hex
    have hu : ∀ i (h : i < flds.length), i ≠ i0 → ListsAt t j flds[i] = false := fun i h ne => by
      by_contra hc'
      exact filter_le_one (fun f => Listed f && decide (j ∈ f.senders t)) flds hone i i0 h h0 ne
        (by simpa [ListsAt] using hc') (by simpa [ListsAt] using hA)
    have hlo : listedOf fs.val dt.val t j flds = [(i0, (dt.val.getD i0 (alloc.vec.Vec.new U8)).val)] := by
      unfold listedOf
      rw [range_filter_single fs.val.length (fun i => decide ((∃ f, flds[i]? = some f ∧ j ∈ f.senders t) ∧
          ∃ c, fs.val[i]? = some c ∧ (c.kind.val = 0 ∨ c.kind.val = 2))) i0 (hlen ▸ h0) (decide_eq_true ((hq i0).2 ⟨h0, hA⟩))
        (fun i hi ne => decide_eq_false fun hh => by
          obtain ⟨hi', hL⟩ := (hq i).1 hh
          rw [hu i hi' ne] at hL; exact Bool.false_ne_true hL)]
      rfl
    have hl1 := hlisted
    rw [hlo] at hl1
    obtain ⟨y0, hy0, hyv⟩ : ∃ y0, listed.val = [y0] ∧ (y0.1.val, (show alloc.vec.Vec U8 from y0.2).val) =
        (i0, (dt.val.getD i0 (alloc.vec.Vec.new U8)).val) := by
      rcases hlv : listed.val with _ | ⟨a, _ | ⟨b, l'⟩⟩ <;> rw [hlv] at hl1 <;> simp at hl1
      exact ⟨a, rfl, by simpa using hl1⟩
    have hiu : y0.1.val = i0 := (Prod.mk.inj hyv).1
    have hkept : keptBytes y0 = bytes (dt.val.getD i0 (alloc.vec.Vec.new U8)).val := by
      unfold keptBytes; rw [(Prod.mk.inj hyv).2]
    set k := (flds[i0].senders t).idxOf j
    set piece := pieceAt (fieldForms (·.common t) flds i0) k (bytesOf (commonAt t) flds i0 common)
    have hxl : x.listed j = some (flds[i0], piece) := hcut.listed j i0 h0 hA fun i h lt => hu i h lt.ne
    have hE : ∀ kk (hk' : kk < listed.val.length), ld.entry (listed.val[kk]'hk').1 me ⦃ s => bytes s.val = piece ⦄ := by
      intro kk hk'
      have : kk = 0 := by simp [hy0] at hk'; omega
      subst this
      simp only [hy0, List.getElem_cons_zero]
      exact entry_listed hld hc i0 h0 hA me hme y0.1 hiu
    refine spec_mono (link.Link.trade_loop1_spec me listed ld (fun _ => piece) hE true 0#usize (by simp [hy0]))
      fun r hr => ?_
    rw [hr]
    simp only [Bool.true_and]
    refine decide_eq_decide.mpr ⟨fun h y hy i hi => ?_, fun h kk hk' _ => ?_⟩
    · rw [hxl] at hy
      cases hy
      obtain ⟨hi', hfi⟩ := List.getElem?_eq_some_iff.1 hi
      have hii : i = i0 := by
        by_contra ne
        have := hu i hi' ne
        rw [hfi, hA] at this; exact absurd this (by decide)
      subst hii
      have := h 0 (by simp [hy0]) (Nat.zero_le _)
      simp only [hy0, List.getElem_cons_zero] at this
      rw [this, hkept]
    · have : kk = 0 := by simp [hy0] at hk'; omega
      subst this
      simp only [hy0, List.getElem_cons_zero]
      rw [hkept]
      exact h (flds[i0], piece) hxl i0 (List.getElem?_eq_getElem h0)
  ·
    push Not at hex
    have hnone : ∀ f ∈ flds, ListsAt t j f = false := fun f hf => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
      simpa using hex i hi
    have hlo : listedOf fs.val dt.val t j flds = [] := by
      unfold listedOf
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro i hi hq'
      obtain ⟨hi', hL⟩ := (hq i).1 (by simpa using hq')
      exact absurd hL (hex i hi')
    have hl0 : listed.val = [] := by
      have := congrArg List.length hlisted; rw [hlo, List.length_map] at this; exact List.length_eq_zero_iff.1 this
    have hxl : x.listed j = none := hcut.none j hnone
    refine spec_mono (link.Link.trade_loop1_spec me listed ld (fun _ => []) (fun k hk => by simp [hl0] at hk) true 0#usize
      (by simp [hl0])) fun r hr => ?_
    rw [hr]
    simp only [Bool.true_and, hl0]
    refine decide_eq_decide.mpr ⟨fun _ y hy => (by rw [hxl] at hy; cases hy), fun _ k hk => (by simp at hk)⟩
end Refine.MoulinMajorityFull
