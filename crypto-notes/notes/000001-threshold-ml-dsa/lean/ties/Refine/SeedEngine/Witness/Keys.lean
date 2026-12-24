import Refine.SeedEngine.Proof.Keys.Misses
/-! # Keys that fit exist

For all valid terms and each holder there are keys that fit. The two smallest cases are written out. -/
noncomputable section
namespace Refine.SeedEngine.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Refine.SeedEngine.Proof

/-- n keys of zeros. -/
def zeroKeys (n : ℕ) (h : n ≤ Usize.max) : alloc.vec.Vec (Array U8 32#usize) :=
  .from (List.replicate n (Array.repeat 32#usize 0#u8)) (by simpa using h)

theorem fits (t : keys.Terms) (h : Valid t) (me : Usize) (hm : me.val < t.n.val) : ∃ k, Fit k ∧ k.terms = t ∧ k.me = me := by
  have big := @usize_big
  have hn := h.2.2.1
  have p : 2 ^ t.n.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hn
  have l1 := sets_le t.n.val t.f.val (2 ^ me.val)
  have l2 := coversOf_length t me.val
  obtain ⟨s, -, hs⟩ := spec_imp_exists (words_spec .U32 (sets t.n.val t.f.val (2 ^ me.val)) (by omega) fun x hx => by
    have := (mem_sets.1 hx).1
    show _ < 2 ^ 32
    omega)
  obtain ⟨c, -, hc⟩ := spec_imp_exists (words_spec .U32 (coversOf t me.val) (by omega) fun x hx => by
    have := (mem_covers.1 (List.mem_filter.1 hx).1).1
    show _ < 2 ^ 32
    omega)
  refine ⟨⟨t, me, Array.repeat 64#usize 0#u8, zeroKeys t.n.val (by omega), s, zeroKeys s.val.length s.property, c,
    zeroKeys c.val.length c.property, ⟨.new _, t.f, 0#u32, .new _⟩, .Run, Array.repeat 64#usize 0#u8, none⟩,
    ⟨h, hm, by simp [zeroKeys], ?_, hs, by simp [zeroKeys], hc, by simp [zeroKeys], by simp, by simp [NameFits, bytes]; rfl, rfl⟩, rfl, rfl⟩
  simp [keyList, zeroKeys, hm, bytes]
  rfl

/-- Terms with these numbers. -/
def terms (n f slots : Usize) : keys.Terms := ⟨n, f, Array.repeat 64#usize 0#u8, .Aes, slots⟩

/-- **Three holders, degree one, one slot.** Holder 0 has the seeds of {1} and {2}, and no key for covers. -/
theorem three : ∃ k, Fit k ∧ k.terms = terms 3#usize 1#usize 1#usize ∧ nats k.sets.val = [2, 4] ∧ k.crews.val = [] := by
  obtain ⟨k, h, e, e'⟩ := fits (terms 3#usize 1#usize 1#usize) (by simp [Valid, terms]) 0#usize (by simp [terms])
  refine ⟨k, h, e, ?_, ?_⟩
  · rw [h.sets, e, e']
    show sets 3 1 1 = _
    decide +kernel
  · have := h.crews
    rw [e] at this
    simpa [coversOf, covers, terms, nats] using this

/-- With four holders and two slots, the anchors are {0, 2} and {1, 3}. -/
theorem covers_four : covers (terms 4#usize 1#usize 2#usize) = [7, 11, 13, 14] := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (List.pairwise_lt_range.filter _) (by simp) fun B => ?_
  have a : ∀ A, Anchor (terms 4#usize 1#usize 2#usize) A ↔ A.card = 2 ∧ ∃ g < 2, ∀ j ∈ A, j < 4 ∧ j % 2 = g := fun A => by
    show A.card = 2 ∧ (∃ g, ∀ j ∈ A, j < 4 ∧ j % 2 = g) ↔ _
    refine and_congr_right fun card => ⟨fun ⟨g, hg⟩ => ⟨g, ?_, hg⟩, fun ⟨g, _, hg⟩ => ⟨g, hg⟩⟩
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
    have := hg j hj
    omega
  rw [mem_covers]
  simp only [a]
  show B < 16 ∧ 2 ≤ 2 ∧ _ ↔ _
  by_cases c : B < 16
  · revert B
    decide +kernel
  · simp; omega

/-- **Four holders, degree one, two slots.** Holder 0 has three seeds and three keys for covers. -/
theorem four : ∃ k, Fit k ∧ k.terms = terms 4#usize 1#usize 2#usize ∧ nats k.sets.val = [2, 4, 8] ∧ nats k.crews.val = [7, 11, 13] := by
  obtain ⟨k, h, e, e'⟩ := fits (terms 4#usize 1#usize 2#usize) (by simp [Valid, terms]) 0#usize (by simp [terms])
  refine ⟨k, h, e, ?_, ?_⟩
  · rw [h.sets, e, e']
    show sets 4 1 1 = _
    decide +kernel
  · rw [h.crews, e, e', coversOf, covers_four]
    decide +kernel

end Refine.SeedEngine.Witness
