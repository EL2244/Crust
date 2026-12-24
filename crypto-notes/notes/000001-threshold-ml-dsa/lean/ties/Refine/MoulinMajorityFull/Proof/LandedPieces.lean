import Refine.MoulinMajorityFull.Proof.LandedPrivate
open Common _root_.Rust MoulinMajority
open moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games
variable {G : Setup}
variable {x : Received} {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {fs : List (MoulinMajority.Field G)} {common private' : Bytes}

theorem formsAre_vecs {l : alloc.vec.Vec wire.Vector} {y : Form} (h : VecsAre l y) : FormsAre l.val [(y, 0)] :=
  ⟨[l.val], by simp, .cons ⟨l.val, [], by simp, h, .inl ⟨rfl, rfl⟩⟩ .nil⟩
theorem formsAre_octets {l : alloc.vec.Vec wire.Vector} {m : ℕ} (h : OneOctets l m) : FormsAre l.val [([], m)] := by
  obtain ⟨v, e, hv⟩ := h
  exact ⟨[l.val], by simp, .cons ⟨[], [v], by simp [e], .nil, .inr ⟨v, rfl, hv⟩⟩ .nil⟩

theorem privateForms_replicate (t : MoulinMajority.Task G) (j : Party G) (f : MoulinMajority.Field G) (np : ∀ m, f ≠ .packed m) :
    privateForms t j f = List.replicate (f.sources t j).length (f.piece t) := by
  simp [privateForms, List.map_const', pieceAt_plain np]

theorem private_pieces {j} (hp : PrivateFits t j fs private') (i : ℕ) (hi : i < fs.length) {k : ℕ}
    (hk : k < (fs[i].sources t j).length) (np : ∀ m, fs[i] ≠ .packed m) :
    (bytesOf (privateForms t j) fs i private').length = (fs[i].sources t j).length * ((fs[i].piece t).1.size + (fs[i].piece t).2) ∧
    pieceAt (fieldForms (privateForms t j) fs i) k (bytesOf (privateForms t j) fs i private') =
      ((bytesOf (privateForms t j) fs i private').drop (k * ((fs[i].piece t).1.size + (fs[i].piece t).2))).take
        ((fs[i].piece t).1.size + (fs[i].piece t).2) := by
  refine ⟨?_, ?_⟩
  · rw [bytesOf_length _ _ _ hi _ hp, privateForms_replicate _ _ _ np]; simp [formsSize]
  · rw [fieldForms_eq _ _ _ hi, privateForms_replicate _ _ _ np, pieceAt_replicate _ _ _ hk]

@[step] theorem landed_received_spec (h : LandedIs x t n kept fs common private') {j : Party G}
    (hj : (allParties t)[x.place.val]? = some j) (hp : PrivateFits t j fs private') (i : Usize) (hi : i.val < fs.length)
    (hr : (∃ a b, fs[i.val] = .ciphertexts a b) ∨ (∃ b, fs[i.val] = .deal b) ∨ ∃ w y, fs[i.val] = .batched w y)
    (k : Usize) (hk : k.val < (fs[i.val].sources t j).length) :
    x.direct i k ⦃ s => bytes s.val =
      receivedOf t fs[i.val] (pieceAt (fieldForms (privateForms t j) fs i.val) k.val (bytesOf (privateForms t j) fs i.val private')) ⦄ := by
  have hlen := h.fields.length_eq
  have hix : i.val < x.fields.val.length := hlen ▸ hi
  unfold Received.direct
  step as ⟨f, hf⟩
  have hF : FieldIs t n kept f fs[i.val] := by subst hf; exact h.fields.get hix hi
  step with field_route_spec as ⟨r, hr'⟩
  have hmax := h.short.2
  obtain ⟨hB, hpc⟩ := private_pieces hp i.val hi hk (by rcases hr with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> rw [e] <;> nofun)
  have hBl : (bytesOf (privateForms t j) fs i.val private').length ≤ private'.length := by simp [bytesOf]
  rcases hr with ⟨a, b, hfi⟩ | ⟨b, hfi⟩ | ⟨w, y, hfi⟩
  ·
    have hF' := hF
    rw [hfi] at hF'
    obtain ⟨-, -, hk3, ho, -, -⟩ := hF'
    have hk3' : f.kind = 3#u32 := by scalar_tac
    have hroute : routeOf f = .Direct := by unfold routeOf; rw [hk3']; rfl
    rw [hr', hroute]
    simp only [bind_tc_ok, Bool.false_eq_true, if_false]
    rw [hfi] at hB hpc hk
    simp only [Field.piece, Form.size, List.map_nil, List.sum_nil, Nat.zero_add] at hB hpc
    have hv : FormsAre f.entry.deref.val [([], 1568)] := by simpa [alloc.vec.Vec.deref] using formsAre_octets ho
    step with FormsAre.len_spec hv (by simp [sizeOf', Form.size]; nlinarith) as ⟨m, hm⟩
    simp only [sizeOf', Form.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hm
    step with landed_private_spec h hj hp i hi as ⟨s, hs⟩
    have hsl : s.val.length = (Field.sources t j (Field.ciphertexts a b)).length * 1568 := by
      rw [← hB, ← hs]; simp [bytes]
    have hk1 : (k.val + 1) * 1568 ≤ s.val.length := by rw [hsl]; nlinarith
    step as ⟨i1, hi1⟩
    step as ⟨s1, hs1⟩
    have hm1 : m.val ≤ s1.length := by
      have e : s1.length = s1.val.length := rfl
      rw [e, hs1, List.length_drop, hi1, hm]; omega
    step as ⟨s2, hs2⟩
    rw [hs2, hfi]
    simp only [receivedOf]
    rw [hpc, ← hs, hs1, hi1, hm]
    simp [List.slice, bytes, List.map_take, List.map_drop, Nat.mul_comm]
  ·
    have hF' := hF
    rw [hfi] at hF'
    obtain ⟨-, -, hk4, hve, -, -⟩ := hF'
    have hk4' : f.kind = 4#u32 := by scalar_tac
    have hroute : routeOf f = .Dealt := by unfold routeOf; rw [hk4']; rfl
    rw [hr', hroute]
    simp only [bind_tc_ok, Bool.false_eq_true, if_false]
    rw [hfi] at hB hpc hk
    simp only [Field.piece, Nat.add_zero] at hB hpc
    obtain ⟨D, hDd⟩ : ∃ D, (dealForm t b).size = D := ⟨_, rfl⟩
    rw [hDd] at hpc hB
    have hv : FormsAre f.entry.deref.val [(dealForm t b, 0)] := by simpa [alloc.vec.Vec.deref] using formsAre_vecs hve
    have hD : D ≤ List.length private' := by
      have : 1 * D ≤ (Field.sources t j (Field.deal b)).length * D := Nat.mul_le_mul_right _ (by omega)
      omega
    step with FormsAre.len_spec hv (by simp [sizeOf']; omega) as ⟨m, hm⟩
    simp only [sizeOf', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hDd] at hm
    step with landed_private_spec h hj hp i hi as ⟨s, hs⟩
    have hsl : s.val.length = (Field.sources t j (Field.deal b)).length * D := by
      rw [← hB, ← hs]; simp [bytes]
    have hk1 : (k.val + 1) * D ≤ s.val.length := by rw [hsl]; exact Nat.mul_le_mul_right _ hk
    have hkD : D * k.val + D ≤ s.val.length := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm] at hk1; exact hk1
    have hmk : m.val * k.val ≤ Usize.max := by rw [hm]; omega
    step as ⟨i1, hi1⟩
    step as ⟨s1, hs1⟩
    have hm1 : m.val ≤ s1.length := by
      have e : s1.length = s1.val.length := rfl
      rw [e, hs1, List.length_drop, hi1, hm]; omega
    step as ⟨s2, hs2⟩
    rw [hs2, hfi]
    simp only [receivedOf]
    rw [hpc, ← hs, hs1, hi1, hm, Nat.mul_comm k.val]
    simp [List.slice, bytes, List.map_take, List.map_drop]
  ·
    have hF' := hF
    rw [hfi] at hF'
    obtain ⟨-, -, hk8, -, hve, -, -⟩ := hF'
    have hk8' : f.kind = 8#u32 := by scalar_tac
    have hroute : routeOf f = .Spread f.name := by unfold routeOf; rw [hk8']; rfl
    rw [hr', hroute]
    simp only [bind_tc_ok, if_true, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
    rw [hfi] at hB hpc hk
    simp only [Field.piece] at hB hpc
    obtain ⟨S, hSd⟩ : ∃ S, Form.size [(y.1, t.groups y.2)] = S := ⟨_, rfl⟩
    rw [hSd] at hpc hB
    have hS : S + 32 ≤ List.length private' := by
      have : 1 * (S + 32) ≤ (Field.sources t j (Field.batched w y)).length * (S + 32) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hF'' : FieldIs t n kept f (.batched w y) := hfi ▸ hF
    step with field_symbols_spec h.group h.small hF'' as ⟨v, hv⟩
    step with Bits.form_len_spec hv (by omega) as ⟨m, hm⟩
    rw [hSd] at hm
    have ht : wire.TAG.val = 32 := by simp [wire.TAG]
    have hroomS : m.val + wire.TAG.val ≤ Usize.max := by rw [ht, hm]; omega
    step as ⟨st, hst⟩
    rw [hm, ht] at hst
    step with landed_private_spec h hj hp i hi as ⟨s, hs⟩
    have hsl : s.val.length = (Field.sources t j (Field.batched w y)).length * (S + 32) := by
      rw [← hB, ← hs]; simp [bytes]
    have hk1 : (k.val + 1) * (S + 32) ≤ s.val.length := by rw [hsl]; exact Nat.mul_le_mul_right _ hk
    have hkD : (S + 32) * k.val + (S + 32) ≤ s.val.length := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm] at hk1; exact hk1
    have hmk : st.val * k.val ≤ Usize.max := by rw [hst]; omega
    step as ⟨i1, hi1⟩
    step as ⟨s1, hs1⟩
    have hm1 : m.val ≤ s1.length := by
      have e : s1.length = s1.val.length := rfl
      rw [e, hs1, List.length_drop, hi1, hst, hm]; omega
    step as ⟨s2, hs2⟩
    rw [hs2, hfi]
    simp only [receivedOf, Field.piece, hSd]
    rw [hpc, ← hs, hs1, hi1, hst, hm, List.take_take, Nat.min_eq_left (by omega), Nat.mul_comm k.val]
    simp [List.slice, bytes, List.map_take, List.map_drop]

theorem landed_tag_at (h : LandedAt x t n kept fs common private') {j : Party G}
    (hj : (allParties t)[x.place.val]? = some j) (hp : PrivateFits t j fs private') (i : Usize) (hi : i.val < fs.length)
    (hr : (∃ w a b f m, fs[i.val] = .echo w a b f m) ∨ ∃ w y, fs[i.val] = .batched w y)
    (k : Usize) (hk : k.val < (fs[i.val].sources t j).length) :
    x.tag i k ⦃ s => bytes s.val =
      (pieceAt (fieldForms (privateForms t j) fs i.val) k.val (bytesOf (privateForms t j) fs i.val private')).drop
        (fs[i.val].piece t).1.size ⦄ := by
  have hlen := h.fields.length_eq
  have hix : i.val < x.fields.val.length := hlen ▸ hi
  unfold Received.tag
  step as ⟨f, hf⟩
  have hF : FieldIs t n kept f fs[i.val] := by subst hf; exact h.fields.get hix hi
  step with field_route_spec as ⟨r, hr'⟩
  have hmax := h.short.2
  obtain ⟨hB, hpc⟩ := private_pieces hp i.val hi hk (by rcases hr with ⟨_, _, _, _, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] <;> nofun)
  have hBl : (bytesOf (privateForms t j) fs i.val private').length ≤ private'.length := by simp [bytesOf]
  have ht : wire.TAG.val = 32 := by simp [wire.TAG]
  rcases hr with ⟨w, a, b, e, mo, hfi⟩ | ⟨w, y, hfi⟩
  ·
    have hF' := hF
    rw [hfi] at hF'
    obtain ⟨-, -, hk2, -⟩ := hF'
    have hk2' : f.kind = 2#u32 := by scalar_tac
    have hroute : routeOf f = .Echo f.name := by unfold routeOf; rw [hk2']; rfl
    rw [hr', hroute]
    simp only [bind_tc_ok]
    rw [hfi] at hB hpc hk
    simp only [Field.piece, Form.size, List.map_nil, List.sum_nil, Nat.zero_add] at hB hpc
    step with landed_private_at h hj hp i hi as ⟨s, hs⟩
    have hsl : s.val.length = (Field.sources t j (Field.echo w a b e mo)).length * 32 := by
      rw [← hB, ← hs]; simp [bytes]
    have hk1 : (k.val + 1) * 32 ≤ s.val.length := by rw [hsl]; exact Nat.mul_le_mul_right _ hk
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    rw [ht] at hi1
    step as ⟨s1, hs1⟩
    have hm1 : wire.TAG.val ≤ s1.length := by
      have e' : s1.length = s1.val.length := rfl
      rw [e', hs1, List.length_drop, hi3, hi2, hi1, ht]; omega
    step as ⟨s2, hs2⟩
    rw [hs2, hfi]
    simp only [Field.piece, Form.size, List.map_nil, List.sum_nil, List.drop_zero]
    rw [hpc, ← hs, hs1, hi3, hi2, hi1, ht, Nat.mul_comm k.val]
    simp [List.slice, bytes, List.map_take, List.map_drop]
  ·
    have hF' := hF
    rw [hfi] at hF'
    obtain ⟨-, -, hk8, -⟩ := hF'
    have hk8' : f.kind = 8#u32 := by scalar_tac
    have hroute : routeOf f = .Spread f.name := by unfold routeOf; rw [hk8']; rfl
    rw [hr', hroute]
    simp only [bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
    rw [hfi] at hB hpc hk
    simp only [Field.piece] at hB hpc
    obtain ⟨S, hSd⟩ : ∃ S, Form.size [(y.1, t.groups y.2)] = S := ⟨_, rfl⟩
    rw [hSd] at hpc hB
    have hS : S + 32 ≤ List.length private' := by
      have : 1 * (S + 32) ≤ (Field.sources t j (Field.batched w y)).length * (S + 32) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hF'' : FieldIs t n kept f (.batched w y) := hfi ▸ hF
    step with field_symbols_spec h.group h.small hF'' as ⟨v, hv⟩
    step with Bits.form_len_spec hv (by omega) as ⟨m, hm⟩
    rw [hSd] at hm
    step with landed_private_at h hj hp i hi as ⟨s, hs⟩
    have hsl : s.val.length = (Field.sources t j (Field.batched w y)).length * (S + 32) := by
      rw [← hB, ← hs]; simp [bytes]
    have hk1 : (k.val + 1) * (S + 32) ≤ s.val.length := by rw [hsl]; exact Nat.mul_le_mul_right _ hk
    have hkD : (S + 32) * k.val + (S + 32) ≤ s.val.length := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm] at hk1; exact hk1
    step as ⟨i1, hi1⟩
    rw [ht, hm] at hi1
    have hmk : i1.val * k.val ≤ Usize.max := by rw [hi1]; omega
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨s1, hs1⟩
    have hm1 : wire.TAG.val ≤ s1.length := by
      have e' : s1.length = s1.val.length := rfl
      rw [e', hs1, List.length_drop, hi3, hi2, hi1, hm, ht]; omega
    step as ⟨s2, hs2⟩
    rw [hs2, hfi]
    simp only [Field.piece, hSd]
    rw [hpc, ← hs, hs1, hi3, hi2, hi1, hm, ht, List.drop_take, List.drop_drop, Nat.mul_comm k.val]
    simp [List.slice, bytes, List.map_take, List.map_drop, Nat.add_comm]
@[step] theorem landed_tag_spec (h : LandedIs x t n kept fs common private') {j : Party G}
    (hj : (allParties t)[x.place.val]? = some j) (hp : PrivateFits t j fs private') (i : Usize) (hi : i.val < fs.length)
    (hr : (∃ w a b f m, fs[i.val] = .echo w a b f m) ∨ ∃ w y, fs[i.val] = .batched w y)
    (k : Usize) (hk : k.val < (fs[i.val].sources t j).length) :
    x.tag i k ⦃ s => bytes s.val =
      (pieceAt (fieldForms (privateForms t j) fs i.val) k.val (bytesOf (privateForms t j) fs i.val private')).drop
        (fs[i.val].piece t).1.size ⦄ :=
  landed_tag_at h.toLandedAt hj hp i hi hr k hk

end Refine.MoulinMajorityFull
