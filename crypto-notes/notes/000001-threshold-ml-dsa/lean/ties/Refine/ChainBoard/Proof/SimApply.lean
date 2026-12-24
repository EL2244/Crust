import Refine.ChainBoard.Proof.SimRel

/-! # An entry that the board takes is taken by the model -/

namespace Refine.ChainBoard.Proof
open Spec Finset Classical
open Consensus.Receipts (Stage Kind faults quorum Round)

variable {R : Rules} {name : Post → ℕ} {label : ℕ × Dig → ℕ} {h₀ h : ℕ} {s s' : Session}
  {b : Consensus.Receipts.Board R.n}

theorem Rel.signer (hr : Rel R name label h₀ s b) {j : ℕ} (hj : s.Listed j) :
    ∃ i : Fin R.n, j = i.val + 1 ∧ i ∈ b.now.participants := by
  obtain ⟨i, rfl⟩ := exists_member (R := R) (j := j) (by rw [mem_Icc, ← hr.rules]; exact ⟨hj.1, hj.2.1⟩)
  exact ⟨i, rfl, hr.parts ▸ mem_members.2 hj.2.2⟩

theorem succ_ne {i x : Fin R.n} (h : x ≠ i) : x.val + 1 ≠ i.val + 1 := fun e => h (Fin.ext (by omega))

theorem mem_senders {d : Round R.n} {i : Fin R.n} : i ∈ d.senders ↔ (d.posts i).isSome := by simp [Round.senders]
theorem mem_shown {d : Round R.n} {i : Fin R.n} : i ∈ d.shown ↔ (d.shows i).isSome := by simp [Round.shown]

theorem apply_post (hf : R.Fits) (hr : Rel R name label h₀ s b) {r j p sg}
    (ha : s.apply h (.post r j p sg) = some s') : ∃ i : Fin R.n, j = i.val + 1 ∧
      b.Admits R.t (.post r i (modelPost R name p)) ∧
      Rel R name label h₀ s' { b with now := b.now.put (.post r i (modelPost R name p)) } := by
  obtain ⟨⟨h1, hd, h2, h3, -⟩, -, hp⟩ := apply_some ha
  obtain ⟨e1, e2, e3⟩ := h1 _ rfl
  simp only at e1 e2 e3
  obtain ⟨i, rfl, hi⟩ := hr.signer e3
  have hl := hr.lists
  rw [← e2, if_pos (by decide)] at hl
  have hn : b.now.posts i = none := by
    have := (hl.1 i).1
    simpa [h2, Round.senders] using this
  have n1 := hr.noFirst e2.symm
  have n2 := hr.noShows (by rw [← e2]; decide)
  have n3 := hr.noSecond (by rw [← e2]; decide)
  cases hp
  refine ⟨i, rfl, ⟨e1.trans hr.round, hr.stage.symm.trans e2.symm, hi, hn⟩, hr.rules, hr.round, hr.stage, hr.since,
    hr.parts, hr.partsIn, ?_, ?_, hr.readersIn, ?_, fun _ => n1, fun _ => n2, fun _ => n3, ?_, ?_⟩
  · simp only [← e2, rank, Nat.zero_le, if_true]
    refine ⟨fun x => ?_, fun y hy => ?_⟩
    · by_cases hx : x = i
      · subst hx
        simp only [Function.update_self, Option.isSome_some, Option.mem_def, Option.some.injEq, forall_eq', true_iff]
        refine ⟨mem_senders.2 (by simp [Round.put]), Function.update_self .., ?_, ?_, (n2 x).symm, ?_,
          empty_subset _, empty_subset _, empty_subset _⟩
        · exact members_empty.trans (named_empty (by exact n1)).symm
        · exact members_empty.trans (owed_empty (by exact n1)).symm
        · exact members_empty.trans (namedBundle_empty (by exact n3)).symm
      · obtain ⟨k1, k2⟩ := hl.1 x
        rw [Function.update_of_ne (succ_ne hx)]
        refine ⟨k1.trans (by simp [mem_senders, Round.put, Function.update_of_ne hx]), fun a ha => ?_⟩
        obtain ⟨t1, t2, t3, t4⟩ := k2 a ha
        exact ⟨(Function.update_of_ne hx ..).trans t1, t2,
          (t3.trans (owed_empty n1)).trans (owed_empty (by exact n1)).symm, t4⟩
    · rw [Function.update_of_ne (fun e => hy (by rw [e]; exact succ_mem i))]
      exact hl.2 y hy
  · have := hr.readers
    simp only [← e2] at this ⊢
    exact this
  · intro x hx
    by_cases e : x = i
    · exact e ▸ hi
    · exact hr.sendersIn (by simpa [mem_senders, Round.put, Function.update_of_ne e] using hx)
  · rw [shown_empty (by exact n2)]
    exact empty_subset _
  · intro y a ha hb
    by_cases e : y = i.val + 1
    · subst e
      simp only [Function.update_self, Option.mem_def, Option.some.injEq] at ha
      subst ha
      simp only at hb ⊢
      rcases hb with hb | hb | hb
      · exact hb ▸ hf.2.2.2.1
      · exact hb ▸ hf.2.2.2.2.1
      · rw [hb]
        refine hf.2.2.2.2.2 (Nat.pos_of_ne_zero fun hk => ?_)
        unfold Session.Follows at h3
        split at h3
        · exact hd (.inr ⟨‹_›, hr.rules ▸ hk⟩)
        · split at h3 <;> omega
    · simp only [Function.update_of_ne e] at ha
      exact hr.parted y a ha hb

theorem apply_heads (hf : R.Fits) (hr : Rel R name label h₀ s b) {r j H P sg}
    (ha : s.apply h (.heads r j H P sg) = some s') : ∃ i : Fin R.n, j = i.val + 1 ∧
      b.Admits R.t (.heads r i (members R H) (members R P)) ∧
      Rel R name label h₀ s' { b with now := b.now.put (.heads r i (members R H) (members R P)) } := by
  obtain ⟨⟨h1, -, h2, h3, h4⟩, -, hp⟩ := apply_some ha
  obtain ⟨e1, e2, e3⟩ := h1 _ rfl
  simp only at e1 e2 e3
  obtain ⟨i, rfl, hi⟩ := hr.signer e3
  have hl := hr.lists
  have hk : rank s.stage ≤ 1 := by rw [← e2]; decide
  rw [if_pos hk] at hl
  have hrd := hr.readers
  simp only [← e2] at hrd
  have hn : b.now.first i = none := by
    have : i ∉ b.now.readers := hrd ▸ fun x => h2 (mem_members.1 x)
    simpa [Round.readers] using this
  have hb := hr.bound hf hk
  have n2 := hr.noShows hk
  have hone : ({i.val + 1} : Parties) ⊆ Icc 1 R.n := singleton_subset_iff.2 (succ_mem i)
  cases hp
  refine ⟨i, rfl, ⟨e1.trans hr.round, hr.stage.symm.trans e2.symm, hi, hn, ?_, ?_⟩, hr.rules, hr.round, hr.stage,
    hr.since, hr.parts, hr.partsIn, ?_, ?_, insert_subset (succ_mem i) hr.readersIn, hr.sendersIn, ?_, hr.noShows,
    hr.noSecond, ?_, ?_⟩
  · exact members_senders hr.rules hl ▸ members_mono h3
  · refine (members_mono h4).trans ?_
    rw [members_inter, hb]
    refine inter_subset_inter_left ?_
    split
    · exact Subset.rfl
    · exact empty_subset _
  · simp only [if_pos hk]
    refine ⟨fun x => ?_, fun y hy => by simp only [hl.2 y hy, Option.map_none]⟩
    obtain ⟨k1, k2⟩ := hl.1 x
    refine ⟨by rw [Option.isSome_map]; exact k1, fun a' ha' => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ha'
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := k2 a ha
    refine ⟨t1, ?_, ?_, t4, t5, ?_, ?_, t8⟩
    · have : ∀ y, y ∈ (b.now.put (.heads r i (members R H) (members R P))).named x ↔
          y ∈ b.now.named x ∨ (y = i ∧ x.val + 1 ∈ H) := by
        intro y
        by_cases e : y = i
        · subst e; simp [Round.put, Round.named, hn]
        · simp [Round.put, Round.named, e]
      ext y
      rw [this, ← t2]
      by_cases c : x.val + 1 ∈ H <;> simp [c, Fin.ext_iff, or_comm]
    · have hx : x.val + 1 ∈ s.bound ↔ b.now.Bound ∧ x ∈ b.now.boundSenders := by
        rw [← mem_members, hb]
        split <;> simp [*]
      have : ∀ y, y ∈ (b.now.put (.heads r i (members R H) (members R P))).owed x ↔
          y ∈ b.now.owed x ∨ (y = i ∧ x.val + 1 ∈ s.bound \ P) := by
        intro y
        have e0 : (b.now.put (.heads r i (members R H) (members R P))).owed x =
            if b.now.Bound ∧ x ∈ b.now.boundSenders then
              univ.filter fun j => ∃ z ∈ Function.update b.now.first i (some (members R H, members R P)) j, x ∉ z.2
            else ∅ := rfl
        rw [e0, mem_sdiff, hx, Round.owed]
        split
        · by_cases e : y = i
          · subst e; simp [*]
          · simp [e]
        · simp [*]
      ext y
      rw [this, ← t3]
      by_cases c : x.val + 1 ∈ s.bound \ P <;> simp only [c, if_true, if_false] <;> simp [Fin.ext_iff, or_comm]
    · dsimp only
      split
      · exact insert_subset (succ_mem i) t6
      · exact t6
    · dsimp only
      split
      · exact insert_subset (succ_mem i) t7
      · exact t7
  · simp only [← e2]
    rw [members_insert, hrd]
    ext y
    by_cases e : y = i <;> simp [Round.put, Round.readers, Function.update_apply, e]
  · intro e
    rw [← e2] at e
    cases e
  · rw [shown_empty (by exact n2)]
    exact empty_subset _
  · intro y a' ha' hb
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ha'
    exact hr.parted y a ha hb

theorem apply_shows (hr : Rel R name label h₀ s b) {r j z dg sg}
    (ha : s.apply h (.shows r j z dg sg) = some s') : ∃ i : Fin R.n, j = i.val + 1 ∧
      b.Admits R.t (.shows r i (label (z, dg))) ∧
      Rel R name label h₀ s' { b with now := b.now.put (.shows r i (label (z, dg))) } := by
  obtain ⟨⟨h1, -, a₀, h2, h3, h4, -⟩, -, hp⟩ := apply_some ha
  obtain ⟨e1, e2, e3⟩ := h1 _ rfl
  simp only at e1 e2 e3
  obtain ⟨i, rfl, hi⟩ := hr.signer e3
  have hl := hr.lists
  have hk : ¬ rank s.stage ≤ 1 := by rw [← e2]; decide
  rw [if_neg hk] at hl
  have t₀ := (hl.1 i).2 a₀ h2
  have ho : i ∈ b.now.owing R.t :=
    mem_filter.2 ⟨(hl.1 i).1.1 (Option.isSome_iff_exists.2 ⟨a₀, h2⟩), fun e => h3 ((Tells.owes t₀).2 e)⟩
  have hn : b.now.shows i = none := by rw [← t₀.2.2.2.1, h4]; rfl
  have h2' : s.posts (i.val + 1) = some a₀ := h2
  cases hp
  refine ⟨i, rfl, ⟨e1.trans hr.round, hr.stage.symm.trans e2.symm, ho, hn⟩, hr.rules, hr.round, hr.stage,
    hr.since, hr.parts, hr.partsIn, ?_, ?_, hr.readersIn, hr.sendersIn, hr.noFirst, fun x => absurd x hk,
    hr.noSecond, ?_, ?_⟩
  · simp only [if_neg hk]
    refine ⟨fun x => ?_, fun y hy => ?_⟩
    · obtain ⟨k1, k2⟩ := hl.1 x
      by_cases hx : x = i
      · subst hx
        simp only [Function.update_self, h2', Option.map_some, Option.isSome_some, true_iff, Option.mem_def,
          Option.some.injEq, forall_eq']
        obtain ⟨t1, t2, t3, -, t5⟩ := t₀
        exact ⟨mem_of_mem_filter _ ho, t1, t2, t3, by simp [Round.put], t5⟩
      · rw [Function.update_of_ne (succ_ne hx)]
        refine ⟨k1, fun a ha => ?_⟩
        obtain ⟨t1, t2, t3, t4, t5⟩ := k2 a ha
        exact ⟨t1, t2, t3, t4.trans (Function.update_of_ne hx ..).symm, t5⟩
    · rw [Function.update_of_ne (fun e => hy (by rw [e]; exact succ_mem i))]
      exact hl.2 y hy
  · have := hr.readers
    simp only [← e2] at this ⊢
    exact this
  · intro x hx
    by_cases e : x = i
    · exact e ▸ ho
    · exact hr.showsIn (by simpa [mem_shown, Round.put, Function.update_of_ne e] using hx)
  · intro y a ha hb
    by_cases e : y = i.val + 1
    · subst e
      simp only [Function.update_self, h2', Option.map_some, Option.mem_def, Option.some.injEq] at ha
      subst ha
      exact hr.parted _ a₀ h2 hb
    · simp only [Function.update_of_ne e] at ha
      exact hr.parted y a ha hb

theorem apply_bundles (hr : Rel R name label h₀ s b) {r j B sg}
    (ha : s.apply h (.bundles r j B sg) = some s') : ∃ i : Fin R.n, j = i.val + 1 ∧
      b.Admits R.t (.bundles r i (members R B)) ∧
      Rel R name label h₀ s' { b with now := b.now.put (.bundles r i (members R B)) } := by
  obtain ⟨⟨h1, -, h2, h3⟩, -, hp⟩ := apply_some ha
  obtain ⟨e1, e2, e3⟩ := h1 _ rfl
  simp only at e1 e2 e3
  obtain ⟨i, rfl, hi⟩ := hr.signer e3
  have hl := hr.lists
  have hk : ¬ rank s.stage ≤ 1 := by rw [← e2]; decide
  rw [if_neg hk] at hl
  have hrd := hr.readers
  simp only [← e2] at hrd
  have hn : b.now.second i = none := by
    have : i ∉ b.now.lateReaders := hrd ▸ fun x => h2 (mem_members.1 x)
    simpa [Round.lateReaders] using this
  cases hp
  refine ⟨i, rfl, ⟨e1.trans hr.round, hr.stage.symm.trans e2.symm, hi, hn, hr.shown hk ▸ members_mono h3⟩, hr.rules,
    hr.round, hr.stage, hr.since, hr.parts, hr.partsIn, ?_, ?_, insert_subset (succ_mem i) hr.readersIn,
    hr.sendersIn, hr.noFirst, hr.noShows, ?_, hr.showsIn, ?_⟩
  · simp only [if_neg hk]
    refine ⟨fun x => ?_, fun y hy => by simp only [hl.2 y hy, Option.map_none]⟩
    obtain ⟨k1, k2⟩ := hl.1 x
    refine ⟨by rw [Option.isSome_map]; exact k1, fun a' ha' => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ha'
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := k2 a ha
    refine ⟨t1, t2, t3, t4, ?_, t6, t7, ?_⟩
    · have : ∀ y, y ∈ (b.now.put (.bundles r i (members R B))).namedBundle x ↔
          y ∈ b.now.namedBundle x ∨ (y = i ∧ x.val + 1 ∈ B) := by
        intro y
        by_cases e : y = i
        · subst e; simp [Round.put, Round.namedBundle, hn]
        · simp [Round.put, Round.namedBundle, e]
      ext y
      rw [this, ← t5]
      by_cases c : x.val + 1 ∈ B <;> simp [c, Fin.ext_iff, or_comm]
    · dsimp only
      split
      · exact insert_subset (succ_mem i) t8
      · exact t8
  · simp only [← e2]
    rw [members_insert, hrd]
    ext y
    by_cases e : y = i <;> simp [Round.put, Round.lateReaders, Function.update_apply, e]
  · intro e
    rw [← e2] at e
    exact absurd e (by decide)
  · intro y a' ha' hb
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ha'
    exact hr.parted y a ha hb

/-- An entry with a place that the board takes is an entry of the model, which admits it. -/
theorem apply_admitted (hf : R.Fits) (hr : Rel R name label h₀ s b) {e : Entry} (ha : s.apply h e = some s')
    (he : e.place.isSome) : ∃ m, modelEntry R name label e = some m ∧ b.Admits R.t m ∧
      Rel R name label h₀ s' (b.apply R.t m) := by
  have fin : ∀ m, b.Admits R.t m → b.apply R.t m = { b with now := b.now.put m } := fun m hm => if_pos hm
  cases e with
  | post r j p sg =>
    obtain ⟨i, rfl, x, y⟩ := apply_post hf hr ha
    exact ⟨_, by simp only [modelEntry, member_succ, Option.map_some], x, fin _ x ▸ y⟩
  | heads r j H P sg =>
    obtain ⟨i, rfl, x, y⟩ := apply_heads hf hr ha
    exact ⟨_, by simp only [modelEntry, member_succ, Option.map_some], x, fin _ x ▸ y⟩
  | shows r j z dg sg =>
    obtain ⟨i, rfl, x, y⟩ := apply_shows hr ha
    exact ⟨_, by simp only [modelEntry, member_succ, Option.map_some], x, fin _ x ▸ y⟩
  | bundles r j B sg =>
    obtain ⟨i, rfl, x, y⟩ := apply_bundles hr ha
    exact ⟨_, by simp only [modelEntry, member_succ, Option.map_some], x, fin _ x ▸ y⟩
  | root => simp [Entry.place] at he

/-- A root overtakes the round. -/
theorem apply_overtakes (hr : Rel R name label h₀ s b) {e : Entry} {k : ℕ} (ha : s.apply (h₀ + k) e = some s')
    (he : e.place = none) (hl : s'.round < 65535) : Rel R name label h₀ s' (b.overtake 1 k) := by
  obtain ⟨⟨x, y, rfl⟩, -⟩ := apply_root ha he
  refine rel_fresh hr.rules ?_ rfl rfl rfl hr.partsIn rfl rfl ?_
  · exact (succ_eq hl).trans (congrArg (· + 1) hr.round)
  · exact congrArg (fun p => ({ participants := p } : Round R.n)) hr.parts.symm

end Refine.ChainBoard.Proof
