import Refine.MoulinSealed.Statement.Chain
import Refine.MoulinSealed.Proof.Close
/-! # The coordinator wraps a reply -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} (R : Reading G)

theorem off_claim (c : sealed.chain.Chain) : letI := R.X.ext; c.on = false → (∀ session o y, c.wrap session o y = .ok (y, c)) ∧ c.encrypts = .ok false ∧
    ∀ g session ms, c.open_failed g session ms ⦃ r => ∃ v, r = .Ok v ∧ v.val = ms.val ⦄ := fun e => by
  refine ⟨fun _ _ _ => by simp [sealed.chain.Chain.wrap, e], by simp [sealed.chain.Chain.encrypts, e], fun g session ms => ?_⟩
  simp only [sealed.chain.Chain.open_failed, e, Bool.false_eq_true, if_false]
  refine spec_bind (to_vec' _ (fun x => ?_) ms) fun v hv => (spec_ok _).2 ⟨v, rfl, hv⟩
  cases x <;> simp [core.option.Option.Insts.CoreCloneClone.clone, vec_clone]
theorem owned_set (l : List Octets) (k : ℕ) (x : Octets) : owned (l.set k x) = (owned l).set k (bytes x.val) := by simp [owned, List.map_set]
theorem wrap_claim (hw : System.Platform.numBits = 64) (c : sealed.chain.Chain) (session o) (y : wire.Reply) : letI := R.X.ext
    c.on = true → c.round.val < 2 ^ 32 → y.private.val ≠ [] → y.private.val.length ≤ 256 →
    (∀ x ∈ y.private.val, x.val.length < 2 ^ 60) → (∀ x ∈ o.sums.val, x.val.length < 2 ^ 60) →
    let parts := (owned y.private.val).mapIdx fun p x => x ++ (owned o.sums.val).getD p []
    c.wrap session o y ⦃ r => r.1.common = y.common ∧ owned r.1.private.val = parts.map (· ++ hashes R parts) ∧ r.2.on = true ∧ r.2.round.val = c.round.val + 1 ∧
      digest r.2.view = R.X.hashOf "view" [bytes (if c.round.val = 1 then session else c.view).val, bytes y.common.val, hashes R parts] ⦄ := by
  intro on hr ne few h1 h2 parts
  have mx : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, hw]
  have v2 := hash_val
  have lp : parts.length = y.private.val.length := by simp [parts, owned]
  have hl (l : List Bytes) : (hashes R l).length = 64 * l.length := by simp [hashes, List.length_flatMap, mul_comm]
  have small (k) (hk : k < parts.length) : parts[k].length < 2 ^ 61 := by
    have a := h1 _ (List.getElem_mem (lp ▸ hk))
    have b : ((owned o.sums.val).getD k []).length < 2 ^ 60 := by
      by_cases c : k < o.sums.val.length
      · simpa [owned, c] using h2 _ (List.getElem_mem c)
      · simp [owned, c]
    simp only [parts, List.getElem_mapIdx, List.length_append, owned, List.getElem_map, bytes_length] at b ⊢; omega
  unfold sealed.chain.Chain.wrap
  rw [if_pos on]
  step as ⟨n, hn⟩
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec Octets × Octets => owned r.1.val = parts ∧ bytes r.2.val = hashes R parts) ?_ ?_
  · unfold sealed.chain.Chain.wrap_loop0
    refine index_loop _ (fun k (r : alloc.vec.Vec Octets × Octets) => owned r.1.val = parts.take k ++ (owned y.private.val).drop k ∧ bytes r.2.val = hashes R (parts.take k))
      _ 0#usize y.private.len _ (by simp) ⟨by simp, by simp [hashes, alloc.vec.Vec.with_capacity]⟩ ?_ ?_
    · rintro k it it' ⟨v, l⟩ hk e ⟨a, b⟩
      dsimp only at a b
      have hk' : k.val < y.private.val.length := by simpa using hk
      have lv : v.val.length = y.private.val.length := by have := congrArg List.length a; simp [owned, lp] at this; omega
      have ll : l.val.length ≤ 64 * 256 := by have := congrArg List.length b; rw [hl] at this; simp at this; omega
      have tk : (parts.take k.val).length = k.val := by simp; omega
      have vk : bytes v.val[k.val].val = bytes y.private.val[k.val].val := by
        have := List.getElem_of_eq a (i := k.val) (by simp [owned]; omega)
        rw [List.getElem_append_right (by omega)] at this; simpa [owned, tk] using this
      simp only [sealed.chain.Chain.wrap_loop0.body, e, bind_tc_ok, Std.lift]
      refine spec_bind (Pₘ := fun w : alloc.vec.Vec Octets => owned w.val = (owned v.val).set k.val parts[k.val]) ?_ fun w hw' => ?_
      · split
        · have hs : k.val < o.sums.val.length := by scalar_tac
          step as ⟨x, back, x1, x2⟩
          step as ⟨z, hz⟩
          have := h2 _ (List.getElem_mem hs); have := h1 _ (List.getElem_mem hk'); have := congrArg List.length vk
          refine spec_bind (extend_spec x z.deref (by simp [alloc.vec.Vec.deref, x1, hz] at *; omega)) fun u hu => (spec_ok _).2 ?_
          rw [x2, alloc.vec.Vec.set_val_eq, owned_set, hu, bytes_append, x1, vk]
          simp [parts, owned, hs, hz, alloc.vec.Vec.deref]
        · have hs : ¬ k.val < o.sums.val.length := by scalar_tac
          refine (spec_ok _).2 ?_
          rw [show parts[k.val] = (owned v.val)[k.val]'(by simp [owned]; omega) by simp [parts, owned, hs, vk], List.set_getElem_self]
      have lw : w.val.length = v.val.length := by simpa [owned] using congrArg List.length hw'
      step as ⟨x, hx⟩
      have ex : bytes x.deref.val = parts[k.val] := by
        have := List.getElem_of_eq hw' (i := k.val) (by simp [owned]; omega)
        simpa [owned, hx, alloc.vec.Vec.deref] using this
      refine spec_bind (private_spec R.X _) fun f hf => ?_
      step as ⟨l', hl'⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [hw', a, List.set_append_right _ _ tk.le, tk, Nat.sub_self, List.take_add_one, List.getElem?_eq_getElem (lp ▸ hk'), List.append_assoc,
          List.drop_eq_getElem_cons (by simpa [owned] using hk')]; rfl
      · rw [hl', bytes_append, b, Array.val_to_slice, hf, ex, List.take_add_one, List.getElem?_eq_getElem (lp ▸ hk')]
        simp only [hashes, List.flatMap_append, Option.toList_some, List.flatMap_singleton]
    · rintro it it' ⟨v, l⟩ e ⟨a, b⟩
      simp only [sealed.chain.Chain.wrap_loop0.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by simp [lp])] at a b
      exact (spec_ok _).2 ⟨_, rfl, by rw [a, List.drop_of_length_le (by simp [owned]), List.append_nil], b⟩
  rintro ⟨v, l⟩ ⟨a, b⟩
  dsimp only at a b
  have lv : v.val.length = parts.length := by simpa [owned] using congrArg List.length a
  have ll : l.val.length = 64 * parts.length := by have := congrArg List.length b; rwa [hl, bytes_length] at this
  simp only [uncurry_apply_pair]
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec Octets => owned r.val = parts.map (· ++ hashes R parts)) ?_ fun v' hv' => ?_
  · unfold sealed.chain.Chain.wrap_loop1
    refine index_loop _ (fun k (r : alloc.vec.Vec Octets) => owned r.val = (parts.take k).map (· ++ hashes R parts) ++ parts.drop k) _ 0#usize v.len _ (by simp) (by simpa using a) ?_ ?_
    · intro k it it' w hk e h3
      have hk' : k.val < parts.length := by simpa [lv] using hk
      have lw : w.val.length = parts.length := by have := congrArg List.length h3; simp [owned] at this; omega
      have tk : ((parts.take k.val).map (· ++ hashes R parts)).length = k.val := by simp; omega
      have wk : bytes w.val[k.val].val = parts[k.val] := by
        have := List.getElem_of_eq h3 (i := k.val) (by simp [owned]; omega)
        rw [List.getElem_append_right (by omega)] at this; simpa [owned, tk, min_eq_left hk'.le] using this
      simp only [sealed.chain.Chain.wrap_loop1.body, e, bind_tc_ok]
      step as ⟨x, back, x1, x2⟩
      have := small _ hk'; have := congrArg List.length wk
      refine spec_bind (extend_spec x l.deref (by simp [alloc.vec.Vec.deref, x1] at *; omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [x2, alloc.vec.Vec.set_val_eq, owned_set, hu, bytes_append, x1, wk, show l.deref.val = l.val from Slice.from_val .., b, h3, List.set_append_right _ _ tk.le, tk, Nat.sub_self,
        List.take_add_one, List.getElem?_eq_getElem hk', List.map_append, List.append_assoc, List.drop_eq_getElem_cons hk']; rfl
    · intro it it' w e h3
      simp only [sealed.chain.Chain.wrap_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [h3, List.take_of_length_le (by simp [lv]), List.drop_of_length_le (by simp [lv]), List.append_nil]⟩
  rw [show (if c.round = 1#usize then ok session else ok c.view : Result _) = ok (if c.round.val = 1 then session else c.view) by
    split <;> [rw [if_pos (by scalar_tac)]; rw [if_neg (by scalar_tac)]], bind_tc_ok]
  have ln : l.deref.val ≠ [] := fun z => by
    rw [show l.deref.val = l.val from Slice.from_val ..] at z
    have := List.length_pos_iff.2 ne; rw [z, lp, List.length_nil] at ll; omega
  refine spec_bind (chained_tail R.X _ _ _ ln) fun w hw' => ?_
  step as ⟨r, hr'⟩
  exact ⟨hv', hr', by rw [hw', show l.deref.val = l.val from Slice.from_val .., b, show y.common.deref.val = y.common.val from Slice.from_val ..]⟩
end Refine.MoulinSealed
