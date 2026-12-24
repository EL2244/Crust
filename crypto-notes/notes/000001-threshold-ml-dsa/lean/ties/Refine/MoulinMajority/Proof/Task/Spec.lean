import Refine.MoulinMajority.Proof.Task.Start
open Common MoulinMajority
/-! # What the sessions use of their tasks at the start -/
noncomputable section
namespace Refine.Moulin
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} (X : Tables)
open Result
variable {t : MoulinMajority.Task G} {i j : Party G}
theorem TaskIs.batchTask {c : committee.Task} {S key K} {parts : List Bytes} (h : TaskIs c (.batch S key K : MoulinMajority.Task G) parts) :
    BatchTaskIs c (.batch S key K : MoulinMajority.Task G) parts := ⟨⟨S, key, K, rfl⟩, h.group, h.attempts, h.extra, h.audits, h.row, h.count.2, h.bytes, h.unsealed⟩
/-- The task of a batch suits the sharing that it was read on. -/
theorem suits_spec (hG : Laid G) {c : committee.Task} {on : committee.Shared} {view y : Bytes} {S key K} (hs : SharedIs (G := G) X on view key y)
    (h : TaskIs c (.batch S key K : MoulinMajority.Task G) (taskParts X y [] view (.batch S key K : MoulinMajority.Task G))) :
    committee.Task.suits (X := X.ext) c on ⦃ r => r = true ⦄ := by
  have hc := hs.2.1.indexed hG
  have fine := h.group.sound.task
  have at' (n : Usize) (hn : n.val < 6) {β} (f : Slice U8 → Result β) (post : β → Prop) (k : ∀ s : Slice U8,
      bytes s.val = (taskParts X y [] view (.batch S key K : MoulinMajority.Task G)).getD n.val [] → f s ⦃ post ⦄) :
      (do let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8)) c.parts n
          let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) v (); f s) ⦃ post ⦄ := by
    have l : n.val < c.parts.val.length := by have := h.count.1; rw [← h.bytes] at this; simp [owned] at this; omega
    step as ⟨v, ev⟩
    refine spec_bind (Pₘ := fun s : Slice U8 => s.val = v.val) ((spec_ok _).2 rfl) fun s es => k s ?_
    rw [es, ev, ← h.bytes]; simp [owned, l]
  have same (a b : Slice U8) (e : bytes a.val = bytes b.val) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok true := by
    rw [Rust.slice_eq, decide_eq_true (bytes_injective e)]
  have p3 : (taskParts X y [] view (.batch S key K : MoulinMajority.Task G)).getD (3#usize).val [] = List.ofFn (X.hashOf "cohort" [y]) := by
    simp only [taskParts]; split <;> rfl
  have p5 : (taskParts X y [] view (.batch S key K : MoulinMajority.Task G)).getD (5#usize).val [] = view := by simp only [taskParts]; split <;> rfl
  unfold committee.Task.suits committee.Committee.f
  simp only [bind_tc_ok]
  rw [if_pos (UScalar.eq_of_val_eq (h.group.f.trans hc.form.2.2.1.symm))]
  refine spec_bind (Pₘ := (· = true)) ?_ ?_
  · refine spec_bind (hc.admits_spec _) fun b hb => ?_
    have e : nats c.group.old.deref.val = _ := (congrArg nats (deref_val _)).trans h.group.old
    rw [if_pos (hb.2 ⟨e ▸ sorted_points hG.ok fine.1, by
      have l := congrArg List.length e; rw [nats_length, List.length_map, Task.partyList, length_sort] at l; exact l ▸ fine.2.2.1,
      e ▸ hG.points_le fine.1⟩)]
    refine spec_bind hc.least_spec fun i hi => (spec_ok _).2 (decide_eq_true ?_)
    have l : c.group.holders.val.length = #(Task.batch S key K : MoulinMajority.Task G).signers := by simpa [placesOf] using congrArg List.length h.group.holders
    have : G.threshold key.committee ≤ #(Task.batch S key K : MoulinMajority.Task G).signers := by
      obtain ⟨K, _ | k, u⟩ := K
      · exact fine.2.2.1
      · obtain ⟨-, -, a, b⟩ := fine.2.2.2.2.2.2.resolve_left (by simp)
        have a : G.threshold key.committee ≤ u := a
        simp only [Task.signers]
        rw [List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist _ _))]; simp; omega
    scalar_tac
  rintro _ rfl
  have l : 6 ≤ c.parts.val.length := by have := h.count.1; rw [← h.bytes] at this; simpa [owned] using this
  rw [if_pos rfl, if_pos (by scalar_tac)]
  refine at' _ (by decide) _ _ fun s es => spec_bind (hc.hash_spec X) fun a ea => ?_
  rw [full_index, bind_tc_ok, same _ _ (by rw [es, ea, p3]; rw [Array.val_to_slice]; exact (bytes_arr 64#usize _).symm), bind_tc_ok, if_pos rfl]
  refine at' _ (by decide) _ _ fun s es => ?_
  rw [full_index, bind_tc_ok, same _ _ (by rw [es, p5]; rw [Array.val_to_slice]; exact hs.1.symm)]
  exact (spec_ok _).2 rfl
theorem CommitteeIs.own {c : committee.Committee} {ρ y} (h : CommitteeIs (G := G) c ρ y) : c.is_own = ok true := by
  have : c.form.version.val = suite.VERSION.val := bytes_injective (h.2.2.2.1.2.2.2.1.trans (by unfold suite.VERSION; decide))
  unfold committee.Committee.is_own
  rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) c.form.version () = ok c.form.version.slice from rfl, bind_tc_ok,
    show core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice U8) suite.VERSION () = ok suite.VERSION from rfl, bind_tc_ok, Rust.slice_eq]
  exact congrArg ok (decide_eq_true this)
theorem registered_make {c : committee.Committee} {ρ y} (h : CommitteeIs (G := G) c ρ y) : Registered c c (.keygen ρ : MoulinMajority.Task G) (keyIn y) :=
  ⟨⟨y, h, fun _ _ => rfl⟩, nofun⟩
theorem registered_reshare {c c' : committee.Committee} {S key ρ old new} (hs : Sound (.reshare S key ρ : MoulinMajority.Task G)) (h : CommitteeIs (G := G) c key.committee old)
    (h' : CommitteeIs (G := G) c' ρ new) : Registered c c' (.reshare S key ρ : MoulinMajority.Task G) fun i => keyIn (if G.committee i = ρ then new else old) i := by
  refine ⟨⟨old, h, fun j hj => ?_⟩, fun _ _ _ e => ?_⟩
  · have : G.committee j = key.committee := (mem_filter.1 (hs.task.1 hj)).2
    exact congrArg (keyIn · j) (if_neg fun e : G.committee j = ρ => hs.task.2.2.2.1 (e.symm.trans this))
  · cases e
    exact ⟨new, h', fun j hj => congrArg (keyIn · j) (if_pos (mem_filter.1 hj).2)⟩
/-- A party greets all others, but for an old party in resharing, which greets the new ones. -/
theorem not_greeted (hs : Sound t) (ht : t.attempts = 0) (hi : i ∈ partyList t) (hne : i ≠ j) (h : i ∉ greeted t j) : t.receivers ≠ ∅ ∧ i ∈ t.parties ∧ j ∈ t.parties := by
  rcases keying_cases ht hs with ⟨ρ, rfl⟩ | ⟨S, key, ρ, rfl⟩
  · exact absurd ((List.mem_erase_of_ne hne).2 (mem_olds.2 ((mem_partiesOf.1 hi).resolve_right (by simp [Task.receivers])))) h
  · simp only [greeted] at h
    split at h
    · exact ⟨hs.task.2.2.2.2.2.ne_empty, (mem_partiesOf.1 hi).resolve_right fun u => h (mem_news.2 u), ‹_›⟩
    · exact absurd ((List.mem_erase_of_ne hne).2 hi) h
/-- The first round has no tags and starts with the nonces. -/
theorem first_flies (role : Role) {H : Here G} (hs : Sound H.l.task) (hn : H.l.n = 0) (h0 : H.l.attempts = 0) :
    Flies role H ∧ H.l.fields.head? = some .nonces := by
  have no : ∀ f ∈ H.l.fields, isTagged f = false := by rw [round_one hn h0]; cases H.l.task <;> simp [firstFields, isTagged]
  refine ⟨⟨roundOk_session hs h0, fun _ ⟨f, a, b⟩ => absurd b (by simp [no f a]), fun f a b => absurd b (by simp [no f a]),
    fun _ w x a => absurd (no _ a) (by simp [isTagged])⟩, ?_⟩
  rw [round_one hn h0]; cases H.l.task <;> rfl
/-- The session identifier in the form that the channel's first reply asks for. -/
theorem TaskIs.session {c : committee.Task} {parts : List Bytes} (h : TaskIs c t parts) (v : Slice U8) (ns : List Bytes) (hv : Rust.bytes v.val = ns.flatten)
    (_ : ns.length ≤ 256) (hn : ∀ n ∈ ns, n.length = 64) :
    committee.Task.session (X := X.ext) c v ⦃ r => Rust.bytes r.val = hashed X "rid" (parts ++ ns) ⦄ := session_spec X h.bytes h.count.2 v hv hn
end Refine.Moulin
