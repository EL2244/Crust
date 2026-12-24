import Refine.Gyre.Proof.LeadBase
import Refine.Gyre.Proof.Tags
/-! # coordinator.rs: the form of a dealing -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre
open gyre.coordinator (Coordinator Stage)
variable [ofRecord : OfRecord] [Ext] {O : Party.Oracles} {c : Coordinator} {d : Party.Lead}

theorem leadAt_succ (d : Party.Lead) (i : ℕ) {k : ℕ} (hk : k < d.batch.listed.length) :
    d.parcelAt i (k + 1) = d.parcelAt i k + d.batch.parcelLen i (d.batch.listed.getD k 0) := by
  simp only [Party.Lead.parcelAt, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.getD_eq_getElem _ _ hk]
  omega
theorem leadAt_mono (d : Party.Lead) (i : ℕ) {k n : ℕ} (hk : k ≤ n) (hn : n ≤ d.batch.listed.length) : d.parcelAt i k ≤ d.parcelAt i n := by
  induction n, hk using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [leadAt_succ d i (by omega)]; have := ih (by omega); omega
theorem leadAt_zero (d : Party.Lead) (i : ℕ) : d.parcelAt i 0 = 1 + d.batch.headerLen + 4627 := by simp [Party.Lead.parcelAt]
theorem leadAt_le (h : Sane d.batch) (i : ℕ) {k : ℕ} (hk : k ≤ d.batch.listed.length) : d.parcelAt i k ≤ 2 ^ 15 + k * 2 ^ 26 := by
  induction k with
  | zero => have := h.headerLen; rw [leadAt_zero]; omega
  | succ k ih => rw [leadAt_succ d i (by omega)]; have := ih (by omega); have := h.parcelLen i (d.batch.listed.getD k 0); omega
theorem lead_place (h : Sane d.batch) {k : ℕ} (hk : k < d.batch.listed.length) : d.place (d.batch.listed.getD k 0) = k := by
  rw [List.getD_eq_getElem _ _ hk]; exact h.nodup.idxOf_getElem k hk
theorem lead_getD_place {l : ℕ} (hl : l ∈ d.batch.listed) : d.batch.listed.getD (d.place l) 0 = l := by
  unfold Party.Lead.place
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hl)]; exact List.getElem_idxOf _
/-- The places at which the parcels of dealer `i` start, with the end last. -/
def Places (d : Party.Lead) (i : ℕ) (s : List Usize) : Prop :=
  s.length = d.batch.listed.length + 1 ∧ ∀ k (hk : k < s.length), s[k].val = d.parcelAt i k
theorem lead_parcels_spec (hw : Words64) (hA : Answers O) (hs : BatchIs c.shape d.batch) (hB : Sane d.batch) (i : U32)
    (hi : i.val ∈ d.batch.listed) : Coordinator.parcels c i ⦃ s => Places d i.val s.val ⦄ := by
  unfold Coordinator.parcels Coordinator.parcels_loop
  have hmax := links_max hw
  have hh := hB.headerLen
  have hfew := hB.few
  have sb : task.ID_SIG_BYTES.val = 4627 := by unfold task.ID_SIG_BYTES; rfl
  have lL : c.shape.listed.val.length = d.batch.listed.length := by rw [← hs.listed, nats_length]
  refine spec_bind (header_len_spec _ _ hs hB) fun i1 e1 => ?_
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨s0, es0⟩
  refine index_loop _ (fun k (s : alloc.vec.Vec Usize) => s.val.length = k + 1 ∧
    ∀ j (hj : j < s.val.length), s.val[j].val = d.parcelAt i.val j) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine ⟨by simp [es0, alloc.slice.Slice.into_vec, Array.make], fun j hj => ?_⟩
    obtain rfl : j = 0 := by simpa [es0, alloc.slice.Slice.into_vec, Array.make] using hj
    simp only [es0, alloc.slice.Slice.into_vec, Array.make, leadAt_zero]
    simp [e3, e2, e1, sb]
  · rintro k it it' s hk e ⟨h1, h2⟩
    have hk : k.val < c.shape.listed.val.length := by simpa using hk
    simp only [Coordinator.parcels_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨l, el⟩
    obtain ⟨g1, g2⟩ := listed_at hs hk
    rw [← el] at g1 g2
    refine spec_bind (parcel_len_spec _ _ hs hB i l hi g2 hA) fun n en => ?_
    have ea' : a.val = d.parcelAt i.val k.val := by rw [ea]; exact h2 _ _
    have b1 := leadAt_le hB i.val (k := k.val) (by omega)
    have b2 := hB.parcelLen i.val l.val
    step as ⟨x, ex⟩
    step as ⟨s', es'⟩
    refine ⟨_, rfl, by simp [es', h1], fun j hj => ?_⟩
    by_cases hj' : j < s.val.length
    · simp only [es', List.getElem_append_left hj']; exact h2 j hj'
    · obtain rfl : j = k.val + 1 := by simp [es'] at hj; omega
      rw [leadAt_succ _ _ (by omega), g1, ← en, ← ea', ← ex]
      simp [es', h1]
  · rintro it it' s e ⟨h1, h2⟩
    simp only [Coordinator.parcels_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lL] using h1, h2⟩
/-- The bytes between two places are the parcel of the listed party there. -/
theorem lead_parcel_cut (hB : Sane d.batch) (i : ℕ) (b : List U8) {k : ℕ} (hk : k < d.batch.listed.length) :
    bytes (List.slice (d.parcelAt i k) (d.parcelAt i (k + 1)) b) = d.parcel i (bytes b) (d.batch.listed.getD k 0) := by
  rw [slice_cut _ _ _ _ (leadAt_succ d i hk), Party.Lead.parcel, lead_place hB hk]
theorem lead_fit_spec (hw : Words64) (hA : Answers O) (hs : BatchIs c.shape d.batch) (hB : Sane d.batch) (i : U32)
    (hi : i.val ∈ d.batch.listed) (b : Slice U8) (size : Usize) (hz : size.val = d.batch.headerLen) (st : Slice Usize)
    (hp : Places d i.val st.val) (hl : b.val.length = d.parcelAt i.val d.batch.listed.length)
    (hu : (Party.unpack (Party.cut (bytes b.val) 1 d.batch.headerLen) (64 * d.batch.listed.length) (16 * (d.batch.f + 1))).isSome) :
    Coordinator.parcels_fit c i b size st ⦃ r => r = true ↔ ∀ l ∈ d.batch.listed, l ≠ i.val →
      d.batch.Fits O i.val l (Party.cut (bytes b.val) 1 d.batch.headerLen) (d.parcel i.val (bytes b.val) l) ⦄ := by
  unfold Coordinator.parcels_fit Coordinator.parcels_fit_loop
  have hmax := links_max hw
  have hh := hB.headerLen
  have hfew := hB.few
  have lL : c.shape.listed.val.length = d.batch.listed.length := by rw [← hs.listed, nats_length]
  have m0 := leadAt_mono d i.val (Nat.zero_le _) le_rfl
  rw [leadAt_zero] at m0
  refine spec_mono (all_loop _ (fun k => d.batch.listed.getD k 0 ≠ i.val → d.batch.Fits O i.val (d.batch.listed.getD k 0)
    (Party.cut (bytes b.val) 1 d.batch.headerLen) (d.parcel i.val (bytes b.val) (d.batch.listed.getD k 0))) _ _ _ (by simp) ?_ ?_) fun r hr => ?_
  · intro k it it' x _ hk e
    have hk : k.val < c.shape.listed.val.length := by simpa using hk
    simp only [Coordinator.parcels_fit_loop.body, e, bind_tc_ok]
    step as ⟨l, el⟩
    obtain ⟨g1, g2⟩ := listed_at hs hk
    rw [← el] at g1 g2
    split
    · rename_i hne
      have hne : l ≠ i := by simpa using hne
      step as ⟨i3, e3⟩
      step as ⟨s, es, _⟩
      have := hp.1
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      have e4' : i4.val = d.parcelAt i.val k.val := by rw [e4]; exact hp.2 _ _
      have e6' : i6.val = d.parcelAt i.val (k.val + 1) := by rw [e6, ← e5]; exact hp.2 _ _
      have := leadAt_mono d i.val (Nat.le_succ k.val) (by omega)
      have := leadAt_mono d i.val (show k.val + 1 ≤ d.batch.listed.length by omega) le_rfl
      step as ⟨s1, es1, _⟩
      have eh : bytes s.val = Party.cut (bytes b.val) 1 d.batch.headerLen := by rw [es]; exact slice_cut _ _ _ _ (by omega)
      have lh : s.val.length = d.batch.headerLen := by rw [es]; simp [List.slice]; omega
      have ep : bytes s1.val = d.parcel i.val (bytes b.val) l.val := by rw [es1, e4', e6', lead_parcel_cut hB _ _ (by omega), g1]
      refine spec_bind (parcel_fits_spec _ _ hs hB i l hi g2 hne.symm s s1 lh (eh ▸ hu) hA) fun f ef => ?_
      rw [eh, ep] at ef
      have ne' : l.val ≠ i.val := fun q => hne (UScalar.eq_of_val_eq q)
      split
      · rename_i q; exact (spec_ok _).2 ⟨_, rfl, by rw [g1]; exact ⟨fun h => ⟨h, fun _ => ef.1 q⟩, fun h => h.1⟩⟩
      · rename_i q; exact (spec_ok _).2 ⟨_, rfl, by rw [g1]; exact ⟨nofun, fun h => absurd (ef.2 (h.2 ne')) q⟩⟩
    · rename_i q
      have q : l = i := UScalar.eq_of_val_eq (by simpa using q)
      exact (spec_ok _).2 ⟨_, rfl, by rw [g1, q]; simp⟩
  · intro it it' x e
    simp only [Coordinator.parcels_fit_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
  · rw [hr]
    refine ⟨fun h l hl => ?_, fun h => ⟨rfl, fun j _ hj => ?_⟩⟩
    · have := h.2 (d.place l) (Nat.zero_le _) (by simpa [lL, Party.Lead.place] using List.idxOf_lt_length_of_mem hl)
      rwa [lead_getD_place hl] at this
    · have hj : j < d.batch.listed.length := by simpa [lL] using hj
      exact h _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
theorem head_byte {b : List U8} (h : 0 < b.length) (n : ℕ) (hn : n < 256) (x : U8) (hx : x.val = n) :
    (bytes b).head? = some (Fin.ofNat 256 n) ↔ b[0] = x := by
  obtain ⟨y, b, rfl⟩ := List.exists_cons_of_length_pos h
  simp only [bytes_cons, List.head?_cons, Option.some.injEq, List.getElem_cons_zero]
  refine ⟨fun e => UScalar.eq_of_val_eq ?_, fun e => Fin.ext ?_⟩
  · have := congrArg Fin.val e
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hn] at this
    rw [hx, ← this]; rfl
  · rw [e, Fin.val_ofNat, Nat.mod_eq_of_lt hn, ← hx]; rfl
theorem lead_holds_spec (hw : Words64) (hA : Answers O) (hi : Mirrors c d) (hf : Firm O d) (i : U32) (hm : i.val ∈ d.batch.listed)
    (b : Slice U8) (hb : b.val ≠ []) : Coordinator.dealing_holds c i b ⦃ r => r = true ↔ d.Dealt O i.val (bytes b.val) ⦄ := by
  unfold Coordinator.dealing_holds
  have hmax := links_max hw
  have hB := hf.sane
  have hh := hB.headerLen
  have hpos : 0 < b.val.length := List.length_pos_iff.2 hb
  have m0 := leadAt_mono d i.val (Nat.zero_le _) le_rfl
  rw [leadAt_zero] at m0
  refine spec_bind (lead_parcels_spec hw hA hi.batch hB i hm) fun st hp => ?_
  refine spec_bind (header_len_spec _ _ hi.batch hB) fun size hz => ?_
  step as ⟨x, ex⟩
  have hd : (bytes b.val).head? = some 1 ↔ x = message.DEAL := by
    rw [ex]; exact head_byte hpos 1 (by omega) _ (by unfold message.DEAL; rfl)
  split
  · rename_i q; exact (spec_ok _).2 ⟨nofun, fun h => absurd (hd.1 h.1) fun e => by simp [e] at q⟩
  rename_i q
  have q : x = message.DEAL := UScalar.eq_of_val_eq (by simpa using q)
  have := hp.1
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  have e4' : i4.val = d.parcelAt i.val d.batch.listed.length := by
    rw [e4, hp.2]; congr 1; simp at e3; omega
  split
  · rename_i q2
    refine (spec_ok _).2 ⟨nofun, fun h => absurd ?_ (by simpa using q2 : ¬ b.val.length = i4.val)⟩
    have := h.2.1; rwa [bytes_length, ← e4'] at this
  rename_i q2
  have hl : b.val.length = d.parcelAt i.val d.batch.listed.length := by
    rw [← e4']; simpa using q2
  step as ⟨i5, e5⟩
  step as ⟨s, es, _⟩
  have eh : bytes s.val = Party.cut (bytes b.val) 1 d.batch.headerLen := by rw [es]; exact slice_cut _ _ _ _ (by omega)
  have lh : s.val.length = d.batch.headerLen := by rw [es]; simp [List.slice]; omega
  refine spec_bind (header_parses_spec _ _ hi.batch hB s) fun p ep => ?_
  obtain ⟨l, hl1, hl2⟩ : ∃ l ∈ d.batch.listed, l ≠ i.val := by
    by_contra hn
    push Not at hn
    have := hB.many; have := hB.f
    have := hB.nodup.length_le_of_subset (l₂ := [i.val]) fun l h => by simp [hn l h]
    simp at this; omega
  split
  swap
  · rename_i q3
    exact (spec_ok _).2 ⟨nofun, fun h => absurd (ep.2 ⟨lh, eh ▸ (h.2.2.2 l hl1 hl2).2.1⟩) q3⟩
  rename_i q3
  step as ⟨i6, e6⟩
  step as ⟨s1, es1, _⟩
  have eh1 : bytes s1.val = Party.cut (bytes b.val) 1 d.batch.headerLen := by rw [es1]; exact slice_cut _ _ _ _ (by omega)
  have lh1 : s1.val.length = d.batch.headerLen := by rw [es1]; simp [List.slice]; omega
  refine spec_bind (named_spec _ _ hi.batch _ i s1 (by omega) hA) fun w ew => ?_
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  have e8' : i8.val = 1 + d.batch.headerLen + 4627 := by rw [e8, hp.2, leadAt_zero]
  step as ⟨s2, es2, _⟩
  have eg : bytes s2.val = Party.cut (bytes b.val) (1 + d.batch.headerLen) Party.sigBytes := by
    rw [es2, e7, hz]; exact slice_cut _ _ _ _ e8'
  have en := hf.entry hm
  have who := hi.task.who
  refine spec_bind (committee_signed_spec _ i _ w s2 ⟨en.1, by rw [who] at en; simpa [committee, strings] using en.2.1⟩ hA) fun g hg => ?_
  have hg : g = true ↔ d.task.who.signed O i.val "gyre/header" (d.batch.named O 14 i.val (Party.cut (bytes b.val) 1 d.batch.headerLen))
      (Party.cut (bytes b.val) (1 + d.batch.headerLen) Party.sigBytes) := by
    rw [hg, ew, eh1, eg, header_bytes, of_header_val, who]; rfl
  split
  · rename_i q4
    refine spec_mono (lead_fit_spec hw hA hi.batch hB i hm b size hz _ (by rwa [deref_val]) hl (eh ▸ (ep.1 q3).2)) fun r hr => ?_
    rw [hr]
    exact ⟨fun h => ⟨hd.2 q, by rw [bytes_length, hl], hg.1 q4, h⟩, fun h => h.2.2.2⟩
  · rename_i q4; exact (spec_ok _).2 ⟨nofun, fun h => absurd (hg.2 h.2.2.1) q4⟩
theorem lead_seals_spec (hw : Words64) (hA : Answers O) (hs : BatchIs c.shape d.batch) (hB : Sane d.batch) (i : U32)
    (b : Slice U8) (st : Slice Usize) (hp : Places d i.val st.val) (hl : b.val.length = d.parcelAt i.val d.batch.listed.length) :
    Coordinator.seals_in c i b st ⦃ r => bytes r.val = d.batch.listed.flatMap fun l =>
      if l = i.val then Party.zeros Party.sealBytes else (d.parcel i.val (bytes b.val) l).take Party.sealBytes ⦄ := by
  unfold Coordinator.seals_in Coordinator.seals_in_loop
  have hmax := links_max hw
  have hfew := hB.few
  have lL : c.shape.listed.val.length = d.batch.listed.length := by rw [← hs.listed, nats_length]
  refine spec_mono (seal_loop _ (fun k => if d.batch.listed.getD k 0 = i.val then Party.zeros Party.sealBytes
    else (d.parcel i.val (bytes b.val) (d.batch.listed.getD k 0)).take Party.sealBytes) _ _ rfl ?_ ?_) fun r hr => ?_
  · intro k it it' x hk e hx
    have hk : k.val < c.shape.listed.val.length := by simpa using hk
    simp only [Coordinator.seals_in_loop.body, e, bind_tc_ok]
    step as ⟨l, el⟩
    obtain ⟨g1, g2⟩ := listed_at hs hk
    rw [← el] at g1 g2
    split
    · rename_i q
      step as ⟨s, es⟩
      have ls : s.val = List.replicate 1600 0#u8 := by rw [es, to_slice_val, Array.repeat_val]; rfl
      have : s.val.length = 1600 := by rw [ls, List.length_replicate]
      step as ⟨o, eo⟩
      refine ⟨_, rfl, ?_, by rw [eo, List.length_append, this]⟩
      rw [g1, q, if_pos rfl, eo, bytes_append, ls, bytes, bytes, List.map_replicate]; rfl
    · rename_i q
      have ne' : l.val ≠ i.val := fun e => q (UScalar.eq_of_val_eq e)
      have := hp.1
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      refine spec_bind (seal_bytes_spec hA) fun n en => ?_
      have e2' : i2.val = d.parcelAt i.val k.val := by rw [e2]; exact hp.2 _ _
      have e3' : i3.val = d.parcelAt i.val k.val := by rw [e3]; exact hp.2 _ _
      have h1 := leadAt_succ d i.val (show k.val < d.batch.listed.length by omega)
      have h2 := leadAt_mono d i.val (show k.val + 1 ≤ d.batch.listed.length by omega) le_rfl
      have h3 := leadAt_le hB i.val (k := k.val) (by omega)
      have h4 : 1664 ≤ d.batch.parcelLen i.val l.val := by
        unfold Party.Batch.parcelLen; rw [if_neg (Ne.symm ne')]; split <;> simp [Party.parcelHead]
      rw [g1] at h1
      step as ⟨i5, e5⟩
      step as ⟨s, es, ls⟩
      have ls : s.val.length = 1600 := by rw [es]; simp [List.slice]; omega
      step as ⟨o, eo⟩
      refine ⟨_, rfl, ?_, by rw [eo]; simp [ls]⟩
      rw [g1, if_neg ne', eo, bytes_append, es, slice_cut _ _ _ 1600 (by omega), e2', Party.Lead.parcel, cut_take _ _ _ _ (show 1600 ≤ _ by omega), ← g1,
        lead_place hB (by omega)]
  · intro it it' x e
    simp only [Coordinator.seals_in_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
  · rw [hr.1]
    have : d.batch.listed = (List.range d.batch.listed.length).map (d.batch.listed.getD · 0) := by
      refine List.ext_getElem (by simp) fun k h1 h2 => by simp [List.getD_eq_getElem?_getD, h1]
    conv_rhs => rw [this, List.flatMap_map]
    simp [lL]
end Refine.Gyre
