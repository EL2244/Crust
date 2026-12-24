import Sylvanite.Proof.Impl.BridgeHolderDefs
import Sylvanite.Proof.Impl.BridgeCodec
import Sylvanite.Proof.Impl.BridgeHandles
/-! The loops and the record of code/bridge/src/holder.rs. -/
open Aeneas Aeneas.Std sylvanite_bridge Result holder

namespace Sylvanite.Impl.Hold
open Bridge (le Buf)
variable {St : Type}

/-- The test of `job_at`. -/
abbrev is (c : U64) (x : Option (Job St)) : Bool := x.any (·.number = c)

theorem job_at_spec (l : Slice (Option (Job St))) (c : U64) : job_at l c ⦃ i => i.val = l.val.findIdx (is c) ⦄ := by
  unfold job_at job_at_loop
  apply loop.spec_decr_nat (fun (i : Usize) => l.length - i.val)
    (fun i => i.val ≤ l.length ∧ ∀ j (h : j < l.val.length), j < i.val → is c l.val[j] = false)
  · rintro i ⟨h1, h2⟩
    unfold job_at_loop.body
    dsimp only
    split
    · have hi : i.val < l.val.length := by scalar_tac
      step as ⟨o, ho⟩
      have : is_job o c = ok (is c o) := by cases o <;> simp [is_job]
      rw [this, bind_tc_ok]
      split
      · rename_i e
        simp only [WP.spec_ok]
        exact ((List.findIdx_eq hi).2 ⟨ho ▸ e, fun j hj => h2 j _ hj⟩).symm
      · rename_i e
        step as ⟨j, hj⟩
        refine ⟨by scalar_tac, fun k hk lt => ?_, by scalar_tac⟩
        by_cases q : k = i.val
        · subst q; rw [← ho]; simpa using e
        · exact h2 k hk (by omega)
    · simp only [WP.spec_ok]
      rw [List.findIdx_eq_length.2 fun x hx => ?_]
      · scalar_tac
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        exact h2 j hj (by scalar_tac)
  · simp

theorem free_at_spec (s : Slice (Option (Job St))) : free_at s ⦃ i =>
    i.val ≤ s.length ∧ (∀ x ∈ s.val.take i.val, x.isSome) ∧ (s.val[i.val]?).join = none ⦄ :=
  Bridge.first_free_spec s

theorem open_spec (l : Slice (Option (Job St))) : holder.open l ⦃ n => n.val = l.val.countP (·.isSome) ⦄ := by
  unfold holder.open open_loop
  apply loop.spec_decr_nat (fun (x : U64 × Usize) => l.length - x.2.val)
    (fun x => x.2.val ≤ l.length ∧ x.1.val = (l.val.take x.2.val).countP (·.isSome))
  · rintro ⟨n, i⟩ ⟨h1, h2⟩
    unfold open_loop.body
    dsimp only at h1 h2 ⊢
    split
    · have hi : i.val < l.val.length := by scalar_tac
      have le : n.val ≤ i.val := by rw [h2]; exact List.countP_le_length.trans (by simp)
      have um : Usize.max ≤ U64.max := by rcases Usize.bounds_eq with e | e <;> rw [e] <;> simp [U32.max_eq, U64.max_eq]
      step as ⟨o, ho⟩
      cases o with
      | none =>
        simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false, bind_tc_ok]
        step as ⟨j, hj⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hj, List.take_succ_eq_append_getElem hi, ← ho]; simp [h2]
      | some x =>
        simp only [core.option.Option.is_some, Option.isSome_some, if_true]
        step as ⟨m, hm⟩
        step as ⟨j, hj⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hj, List.take_succ_eq_append_getElem hi, ← ho]; simp [h2, hm]
    · simp only [WP.spec_ok]
      rwa [List.take_of_length_le (by scalar_tac)] at h2
  · simp

theorem fits_spec (s : sylvanite_core.scheme.Shape) (t : Buf) (xs : alloc.vec.Vec Buf) :
    fits s t.deref xs.deref ⦃ b => b = true ↔ Fit s t xs ⦄ := by
  have lp : ∀ r : Bool, fits_loop xs.deref r 0#usize ⦃ b => b = true ↔ r = true ∧ ∀ x ∈ xs.val, x.length < 65535 ⦄ := by
    intro r₀
    unfold fits_loop
    apply loop.spec_decr_nat (fun (x : Bool × Usize) => xs.length - x.2.val)
      (fun x => x.2.val ≤ xs.length ∧ (x.1 = true ↔ r₀ = true ∧ ∀ y ∈ xs.val.take x.2.val, y.length < 65535))
    · rintro ⟨r, i⟩ ⟨h1, h2⟩
      unfold fits_loop.body
      dsimp only at h1 h2 ⊢
      have dv : xs.deref.val = xs.val := by simp [alloc.vec.Vec.deref]
      split
      · rename_i hr
        obtain ⟨l, e⟩ := h2.1 hr
        split
        · have hi : i.val < xs.val.length := by scalar_tac
          step as ⟨x, hx⟩
          step as ⟨j, hj⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          simp only [dv] at hx
          rw [hj, List.take_succ_eq_append_getElem hi, ← hx]
          simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, l, true_and, decide_eq_true_eq]
          exact ⟨fun c => ⟨e, by scalar_tac⟩, fun c => by have := c.2; scalar_tac⟩
        · simp only [WP.spec_ok, true_iff]
          rw [List.take_of_length_le (by scalar_tac)] at e
          exact ⟨l, e⟩
      · rename_i hr
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        exact fun e => hr (h2.2 ⟨e.1, fun y m => e.2 y (List.mem_of_mem_take m)⟩)
    · simp
  have a : xs.deref.len.val = xs.length := by simp [alloc.vec.Vec.deref]
  have b : t.deref.len.val = t.length := by simp [alloc.vec.Vec.deref]
  unfold fits Fit
  dsimp only
  split_ifs <;> simp only [bind_tc_ok] <;> refine WP.spec_mono (lp _) fun r e => e.trans ?_ <;>
    simp only [decide_eq_true_eq, Bool.false_eq_true, false_and, false_iff] <;> grind [UScalar.eq_equiv]

theorem write_spec (p c : U64) : write p c ⦃ v => v.val = text p.val c.val ⦄ := by
  unfold write
  step with Bridge.bytes_spec as ⟨a, ha⟩
  step with Bridge.bytes_spec as ⟨b, hb⟩
  have la : a.length = 8 := by simp [alloc.vec.Vec.length, ha]
  have lb : b.deref.length = 8 := by simp [alloc.vec.Vec.deref, hb]
  refine WP.spec_mono (Bridge.extend_spec _ _ (by scalar_tac)) fun v q => ?_
  rw [q, ha, text]; simp [alloc.vec.Vec.deref, hb]

theorem eight {l : List U8} (h : l.length = 8) : ∃ x : U64, l = le 8 x.val :=
  ⟨_, (by simp : l = (Array.make 8#usize l (by simpa using h)).val).trans (Bridge.from64 _)⟩

theorem read_spec (b : Buf) : holder.read b.deref ⦃ r => Read (some b) r ⦄ := by
  have dv : b.deref.val = b.val := by simp [alloc.vec.Vec.deref]
  unfold holder.read RECORD
  dsimp only
  split
  · simp only [WP.spec_ok]
    exact ⟨b, rfl, .inl ⟨List.eq_nil_of_length_eq_zero (by scalar_tac), rfl, rfl⟩⟩
  have z : ¬ b.val.length = 0 := by scalar_tac
  split
  · simp only [WP.spec_ok]
    have n : b.val.length ≠ 16 := by scalar_tac
    rintro _ x ⟨⟩ (e | e)
    · exact z (by simp [e.1])
    · exact n (by rw [e]; simp [text])
  have l : b.val.length = 16 := by scalar_tac
  step as ⟨s, hs, ls⟩
  step with Bridge.number_spec as ⟨o, hp⟩
  step as ⟨t, ht, lt⟩
  step with Bridge.number_spec as ⟨o', ho'⟩
  obtain ⟨p, ep⟩ := eight (l := s.val) (by scalar_tac)
  obtain ⟨c, ec⟩ := eight (l := t.val) (by scalar_tac)
  rw [(hp p).2 ep, (ho' c).2 ec]
  simp only [WP.spec_ok]
  refine ⟨b, rfl, .inr ?_⟩
  rw [text, ← ep, ← ec, hs, ht, dv]
  simp only [List.slice]
  rw [List.take_of_length_le (l := b.val.drop 8) (by simp [l])]
  simp

end Sylvanite.Impl.Hold
