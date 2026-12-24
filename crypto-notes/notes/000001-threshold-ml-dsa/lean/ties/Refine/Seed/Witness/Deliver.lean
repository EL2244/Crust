import Refine.Seed.Witness.Run

/-! # A delivery of honest replies -/

noncomputable section
namespace Refine.Seed.Witness

open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust varve Refine.Seed.Session.Proof Classical Finset

/-- Each party's reply is a short post of the step, under a signature with P. -/
structure Written (H : Log.Calls) (st : setup.Setup) (step : ℕ) (body : F → List ℕ) (pieces : F → List (List ℕ))
    (P : F → List ℕ → Prop) (bs : Slice (alloc.vec.Vec U8)) : Prop where
  length : bs.length = st.n.val
  small : ∀ i ∈ party st, (body i).length < 2 ^ 30 ∧ ((pieces i).length = 0 ∨ (pieces i).length = st.n.val) ∧
    ∀ p ∈ pieces i, p.length < 2 ^ 30
  reply : ∀ i ∈ party st, ∃ s, s.length < 2 ^ 16 ∧ P i s ∧
    (Log.strings bs)[i.val - 1]? = some (Log.replyOf (Log.headOf H step (body i) (pieces i)) s (pieces i))

variable {H : Log.Calls} {st : setup.Setup} {step body pieces P bs} (hs : SetupOk st) (g : Written H st step body pieces P bs)
include hs g

theorem Written.head {i : F} (hi : i ∈ party st) : (Log.headOf H step (body i) (pieces i)).length < 2 ^ 31 := by
  obtain ⟨a, b, -⟩ := g.small i hi
  have := hs.2.1
  rw [Log.Proof.headOf_eq, List.length_append, List.length_append, Log.Proof.flat_length, List.length_map]
  simp only [List.length_cons, List.length_nil]
  omega

/-- The replies fit in memory. -/
theorem Written.fits (big : 2 ^ 63 ≤ Usize.max) :
    bs.length < 2 ^ 16 ∧ (bs.val.map fun x => x.length + 5).sum ≤ Usize.max := by
  have hn := hs.2.1
  have hl : bs.val.length = st.n.val := g.length
  refine ⟨by simp only [Slice.length]; omega, (List.sum_le_card_nsmul _ (2 ^ 40) fun x hx => ?_).trans (by
    rw [List.length_map, smul_eq_mul]; omega)⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hv
  have ev : ((a + 1 : ℕ) : F).val = a + 1 := val_cast (by omega)
  have hi : ((a + 1 : ℕ) : F) ∈ party st := (mem_committee hn).2 (by omega)
  obtain ⟨s, h2, -, e⟩ := g.reply _ hi
  rw [ev, Nat.add_sub_cancel, Log.strings, List.getElem?_map, List.getElem?_eq_getElem ha, Option.map_some] at e
  have := congrArg List.length (Option.some.inj e)
  have h3 := g.head hs hi
  obtain ⟨-, h4, h5⟩ := g.small _ hi
  have h6 := frames_length _ (2 ^ 30) fun p hp => (h5 p hp).le
  simp only [nats_length, Log.replyOf, List.length_append, Log.frame, List.length_cons, List.length_nil] at this
  have h7 : (pieces (a + 1 : ℕ)).length * (2 ^ 30 + 4) ≤ 128 * (2 ^ 30 + 4) := Nat.mul_le_mul_right _ (by omega)
  show bs.val[a].val.length + 5 ≤ _
  omega

/-- The log takes each reply. -/
theorem Written.whole [varve.Ext] (hH : Log.CallsAre H) {i : F} (hi : i ∈ party st) {b : alloc.vec.Vec U8}
    (hb : bs.val[i.val - 1]? = some b) : log.whole b.slice = ok true := by
  obtain ⟨s, h2, -, e⟩ := g.reply i hi
  obtain ⟨-, h4, h5⟩ := g.small i hi
  have := hs.2.1
  rw [Log.strings, List.getElem?_map, hb, Option.map_some] at e
  obtain ⟨y, ey, hy⟩ := spec_imp_exists (Log.Proof.whole_spec H hH b.slice)
  rw [ey, hy.2 ⟨_, s, _, (show nats b.slice.val = _ from Option.some.inj e) ▸ (Log.Proof.whole_means H).1 step _ s _ (by omega)
    ((g.head hs hi).trans (by norm_num)) (h2.trans (by norm_num)) fun p hp => (h5 p hp).trans (by norm_num)⟩]

/-- What reader j reads of the delivery: the post of each party, with no clash. -/
theorem Written.reads {j : ℕ} (j1 : 1 ≤ j) (j2 : j ≤ st.n.val) {keys : setup.Keyring} {k : Dig}
    (hk : ∀ i ∈ party st, ∀ s, P i s →
      Log.signedBy H keys i.val Log.context (Log.bytesOf (Log.idOf H k i.val step (body i) (pieces i))) s) :
    let d := Log.delivered (Log.strings bs) j
    (Log.entriesFrom d 0).isSome ∧ (∀ run i a, ¬ Log.Clash H run i d a) ∧
      ∃ ps ∈ Log.posts H st.n.val keys k step j d, ∀ i ∈ party st, ∃ s, P i s ∧ Log.inbox d ps i =
        some ⟨Log.idOf H k i.val step (body i) (pieces i), (pieces i).map H.part, body i, s, (pieces i)[j - 1]?, false⟩ := by
  intro d
  have hn := hs.2.1
  have hl : (Log.strings bs).length ≤ st.n.val := by rw [Log.strings, List.length_map]; exact g.length.le
  have hb : ∀ b ∈ Log.strings bs, ∀ x ∈ b, x < 256 := fun b hb => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hb; exact nats_lt _
  obtain ⟨hd, es, he, hes⟩ := Log.Proof.delivered_framed (r := j) (by omega : st.n.val < 256) hl hb rfl
  refine ⟨Option.isSome_iff_exists.2 ⟨es, he⟩, ?_, ?_⟩
  · rintro run i a ⟨es', he', x, hx, z, hz, e1, e2, ne, -⟩
    obtain rfl := Option.some.inj (he.symm.trans he')
    have hnd : (es.map (·.sender)).Nodup := by
      simpa [← hes, Function.comp_def] using Log.Proof.passed_senders (Log.strings bs) j
    exact ne (by rw [List.inj_on_of_nodup_map hnd hx hz (e1.trans e2.symm)])
  obtain ⟨ps, hp, trip⟩ := Log.Proof.round_trip H st.n.val keys k step j (Log.strings bs) (by omega) hl j1 j2 hb
  refine ⟨ps, hp, fun i hi => ?_⟩
  obtain ⟨i1, i2⟩ := (mem_committee hn).1 hi
  obtain ⟨s, h1, h2, e⟩ := g.reply i hi
  obtain ⟨-, h4, h5⟩ := g.small i hi
  have := trip (i.val - 1) _ s _ e h4 ((g.head hs hi).trans (by norm_num)) (h1.trans (by norm_num))
    (fun p hp => (h5 p hp).trans (by norm_num)) (by rw [Nat.sub_add_cancel i1]; exact hk i hi s h2)
  rw [Nat.sub_add_cancel i1, cast_val] at this
  exact ⟨s, h2, this⟩

end Refine.Seed.Witness
