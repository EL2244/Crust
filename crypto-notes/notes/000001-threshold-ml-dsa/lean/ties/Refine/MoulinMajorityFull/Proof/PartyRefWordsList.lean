import Refine.MoulinMajorityFull.Proof.PartyRefWordsBackOne
open Rust
open moulin_majority_full.signer.party
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical
namespace RefWords
open Refine.MoulinMajorityFull.Code
variable [X : MoulinMajority.Rust.Ext]

theorem take_back_names_spec {p q} (h : SIs p q) (hf : p.participant.waiting.items.length < Usize.max)
    (names : Slice (Std.Array U8 64#usize)) (msg : Slice U8) :
    Signer.take_back_names p names msg ⦃ r =>
      SIs r.2 (Words.takeBack q fun a => ∃ n ∈ names.val, a = Words.approval X.toTables (Rel.dig n) (bytes msg.val)) ⦄ := by
  unfold Signer.take_back_names Signer.take_back_names_loop
  refine Fips.range_loop _ names.val.length (fun i st => SIs st.1
      (Words.takeBack q fun a => ∃ n ∈ names.val.take i, a = Words.approval X.toTables (Rel.dig n) (bytes msg.val)) ∧
      st.1.participant.waiting.items.length ≤ p.participant.waiting.items.length ∧ st.2.val.length ≤ i)
    _ _ (p, alloc.vec.Vec.new _) (by simp) (by simp) ⟨by simpa [takeBack_none] using h, le_refl _, by simp⟩ ?_ ?_
  · rintro i it it' ⟨st, tk⟩ hi e ⟨hs, hl, ht⟩
    simp only [Signer.take_back_names_loop.body, e, bind_tc_ok]
    change (do
      let a ← names.index_usize i
      let (b, self1) ← st.take_back a msg
      if b = true then do
          let a1 ← names.index_usize i
          let taken1 ← tk.push a1
          ok (ControlFlow.cont (it', self1, taken1))
        else ok (ControlFlow.cont (it', self1, tk))) ⦃ _ ⦄
    refine spec_bind (Slice.index_usize_spec names i hi) fun n hn => ?_
    refine spec_bind (take_back_spec hs (lt_of_le_of_lt hl hf) n msg) fun res hres => ?_
    obtain ⟨b, st'⟩ := res
    obtain ⟨hs', hl'⟩ := hres
    rw [takeBack_twice] at hs'
    have eA : (fun a => (∃ n' ∈ names.val.take i.val, a = Words.approval X.toTables (Rel.dig n') (bytes msg.val)) ∨
        a = Words.approval X.toTables (Rel.dig n) (bytes msg.val)) =
        fun a => ∃ n' ∈ names.val.take (i.val + 1), a = Words.approval X.toTables (Rel.dig n') (bytes msg.val) := by
      funext a
      rw [List.take_succ_eq_append_getElem hi, ← hn]
      simp only [List.mem_append, List.mem_singleton, eq_iff_iff]
      constructor
      · rintro (⟨n', h1, h2⟩ | h3)
        · exact ⟨n', .inl h1, h2⟩
        · exact ⟨n, .inr rfl, h3⟩
      · rintro ⟨n', h1 | rfl, h2⟩
        · exact .inl ⟨n', h1, h2⟩
        · exact .inr h2
    rw [eA] at hs'
    cases b
    · exact (spec_ok _).2 ⟨_, rfl, hs', le_trans hl' hl, by simp at ht ⊢; omega⟩
    · refine spec_bind (Slice.index_usize_spec names i hi) fun n2 _ => ?_
      refine spec_bind (alloc.vec.Vec.push_spec tk n2 (by simp at ht; scalar_tac)) fun tk' htk' => ?_
      exact (spec_ok _).2 ⟨_, rfl, hs', le_trans hl' hl, by rw [htk']; simp at ht ⊢; omega⟩
  · rintro it ⟨st, tk⟩ e ⟨hs, hl, ht⟩
    simp only [Signer.take_back_names_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simpa [List.take_of_length_le] using hs

theorem take_back_each_spec {p q} (h : SIs p q) (hf : p.participant.waiting.items.length < Usize.max)
    (listed : Slice (Std.Array U8 64#usize × alloc.vec.Vec U8)) :
    Signer.take_back_each p listed ⦃ r =>
      SIs r.2 (Words.takeBack q fun a => ∃ x ∈ listed.val, a = Words.approval X.toTables (Rel.dig x.1) (bytes x.2.val)) ⦄ := by
  unfold Signer.take_back_each Signer.take_back_each_loop
  refine Fips.range_loop _ listed.val.length (fun i st => SIs st.1
      (Words.takeBack q fun a => ∃ x ∈ listed.val.take i, a = Words.approval X.toTables (Rel.dig x.1) (bytes x.2.val)) ∧
      st.1.participant.waiting.items.length ≤ p.participant.waiting.items.length ∧ st.2.val.length ≤ i)
    _ _ (p, alloc.vec.Vec.new _) (by simp) (by simp) ⟨by simpa [takeBack_none] using h, le_refl _, by simp⟩ ?_ ?_
  · rintro i it it' ⟨st, tk⟩ hi e ⟨hs, hl, ht⟩
    simp only [Signer.take_back_each_loop.body, e, bind_tc_ok]
    change (do
      let (a, _) ← listed.index_usize i
      let (_, v) ← listed.index_usize i
      let (b, self1) ← st.take_back a (alloc.vec.Vec.deref v)
      if b = true then do
          let (a1, _) ← listed.index_usize i
          let taken1 ← tk.push a1
          ok (ControlFlow.cont (it', self1, taken1))
        else ok (ControlFlow.cont (it', self1, tk))) ⦃ _ ⦄
    refine spec_bind (Slice.index_usize_spec listed i hi) fun x hx => ?_
    obtain ⟨n, v0⟩ := x
    refine spec_bind (Slice.index_usize_spec listed i hi) fun x2 hx2 => ?_
    obtain ⟨n2, v⟩ := x2
    have ev : (n2, v) = (n, v0) := hx2.trans hx.symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ev
    refine spec_bind (take_back_spec hs (lt_of_le_of_lt hl hf) n2 (alloc.vec.Vec.deref v)) fun res hres => ?_
    obtain ⟨b, st'⟩ := res
    obtain ⟨hs', hl'⟩ := hres
    rw [takeBack_twice, Code.deref_val] at hs'
    have eA : (fun a => (∃ x ∈ listed.val.take i.val, a = Words.approval X.toTables (Rel.dig x.1) (bytes x.2.val)) ∨
        a = Words.approval X.toTables (Rel.dig n2) (bytes v.val)) =
        fun a => ∃ x ∈ listed.val.take (i.val + 1), a = Words.approval X.toTables (Rel.dig x.1) (bytes x.2.val) := by
      funext a
      rw [List.take_succ_eq_append_getElem hi, ← hx2]
      simp only [List.mem_append, List.mem_singleton, eq_iff_iff]
      constructor
      · rintro (⟨x', h1, h2⟩ | h3)
        · exact ⟨x', .inl h1, h2⟩
        · exact ⟨(n2, v), .inr rfl, h3⟩
      · rintro ⟨x', h1 | rfl, h2⟩
        · exact .inl ⟨x', h1, h2⟩
        · exact .inr h2
    rw [eA] at hs'
    cases b
    · exact (spec_ok _).2 ⟨_, rfl, hs', le_trans hl' hl, by simp at ht ⊢; omega⟩
    · refine spec_bind (Slice.index_usize_spec listed i hi) fun x3 _ => ?_
      obtain ⟨n3, v3⟩ := x3
      refine spec_bind (alloc.vec.Vec.push_spec tk n3 (by simp at ht; scalar_tac)) fun tk' htk' => ?_
      exact (spec_ok _).2 ⟨_, rfl, hs', le_trans hl' hl, by rw [htk']; simp at ht ⊢; omega⟩
  · rintro it ⟨st, tk⟩ e ⟨hs, hl, ht⟩
    simp only [Signer.take_back_each_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simpa [List.take_of_length_le] using hs
end RefWords
end Refine.MoulinMajorityFull
