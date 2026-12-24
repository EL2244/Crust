import Refine.RimeEarned.Proof.FixedSet.Describe.Calls
/-! # Descriptions -/
noncomputable section
namespace Refine.RimeEarned.FixedSet
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

structure IsDescription (φ : Fns) (u : describe.Description) (d : Description) : Prop where
  (fixed : d.ρ.kind = .fixed) (bytes' : Same u.bytes d.bytes) (row : IsRow u.row d.ρ) (keys : owned u.keys.val = d.keys)
  (count' : d.keys.length = d.ρ.T) (pid : bytes u.pid.val = d.pid φ) (short : d.bytes.length ≤ 2 ^ 16)
variable {u : describe.Description} {d : Description}
theorem read_spec' (C : Computes φ) (b : Slice U8) : describe.Description.read b
    ⦃ (Gives (fun u d => IsDescription φ u d ∧ d.bytes = bytes b.val) · (describe φ (bytes b.val))) ⦄ := by
  have := usize_big
  have c : ext.IDENTITY.val = 2592 := by simp [ext.IDENTITY]
  unfold describe.Description.read describe
  simp only [head_eq, bind_tc_ok, bytes_length]
  split
  · next l => rw [need_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  next l =>
  have l : 70 ≤ b.val.length := by scalar_tac
  rw [need_pos l]
  refine spec_bind (read_row_spec C b l) fun r hr => ?_
  have := fun f => try_gives (γ := describe.Description) (Q := fun u d => IsDescription φ u d ∧ d.bytes = bytes b.val) hr (f := f) (g := fun ρ => do
    let start := 70 + num (bytes b.val) 4 1; let keys := (List.range ρ.T).map fun j => part (bytes b.val) (start + 2592 * j) 2592
    need (b.val.length = start + 2592 * ρ.T) .malformed
    need keys.Nodup .malformed
    pure ⟨bytes b.val, ρ, keys⟩)
  simp only [bind_assoc, pure_bind] at this
  refine this _ (fun e => leave e) fun x ρ ⟨hx, hk⟩ _ => ?_
  have hT := hx.sizes.T
  have ht := hx.t
  simp only [lift, bind_tc_ok]
  step as ⟨i1, h1⟩
  have b1 : i1.val < 256 := i1.hBounds
  have v1 : (core.convert.num.FromUsizeU8.from i1).val = i1.val := by simp
  step as ⟨a, ha⟩
  have ea : a.val = 70 + num (bytes b.val) 4 1 := by rw [num_at (by omega), ← h1, ha, v1]
  rw [← ea]
  step as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  split
  · next z => rw [need_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  next z =>
  have len : b.val.length = a.val + 2592 * x.t.val := by scalar_tac
  rw [need_pos (ht ▸ len)]
  refine spec_bind (read_keys_spec b a x.t (by omega) len.ge) fun ⟨keys, ds⟩ ⟨hk', hd⟩ => ?_
  simp only [uncurry_apply_pair, ht] at hk' hd ⊢
  rw [← hk']
  show _ ⦃ (Gives _ · (need _ _ >>= _)) ⦄
  split
  swap
  · next n => rw [need_neg (mt hd.2 n)]; exact (spec_ok _).2 rfl
  next n =>
  rw [need_pos (hd.1 n)]
  step as ⟨v, hv⟩
  refine spec_bind (description_id_spec C b (show b.val.length < _ by omega)) fun pid hp => (spec_ok _).2 ?_
  exact ⟨⟨hk, congrArg bytes hv, hx, rfl, by rw [hk']; simp, hp, by simp only [bytes_length]; omega⟩, rfl⟩
theorem read_spec (C : Computes φ) (b : Slice U8) : describe.Description.read b ⦃ (Gives (IsDescription φ) · (describe φ (bytes b.val))) ⦄ :=
  spec_mono (read_spec' C b) fun r h => by
    generalize describe φ _ = s at h ⊢
    cases r <;> cases s <;> first | exact h.1 | exact h
theorem IsDescription.count (h : IsDescription φ u d) : u.keys.val.length = d.ρ.T := by
  rw [← h.count', ← h.keys, owned_length]
theorem party_of_spec (C : Computes φ) (h : IsDescription φ u d) (s) : describe.Description.party_of u s
    ⦃ (Gives (fun i j => i.val = j ∧ 1 ≤ j ∧ j ≤ d.ρ.T) · (d.partyOf φ (bytes s.val))) ⦄ := by
  have hT := h.row.sizes.T
  have lk := h.count
  unfold describe.Description.party_of
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (identity_key_spec C s) fun r hr => ?_
  rw [Description.partyOf]
  generalize identityKey φ (bytes s.val) = z at hr
  rcases r with v | e <;> rcases z with w | k <;> simp only [gives_ok, gives_err, gives_ok_err, gives_err_ok] at hr
  swap
  · exact (spec_ok _).2 rfl
  show _ ⦃ (Gives _ · (need _ _ >>= _)) ⦄
  dsimp only
  refine spec_bind (place_of_spec _ _ (by simp [Slice.length]; omega)) fun i hi => ?_
  simp only [deref_val, h.keys, show bytes v.val = k from hr] at hi
  by_cases m : k ∈ d.keys
  · rw [if_pos m] at hi
    have := List.idxOf_lt_length_of_mem m
    rw [if_neg (fun z => by rw [z] at hi; simp at hi)]
    refine (spec_ok _).2 ?_
    simp only [Bind.bind, Except.bind, need_pos m]
    exact ⟨hi, by omega, by rw [← h.count']; omega⟩
  · rw [if_neg m] at hi
    rw [if_pos (UScalar.eq_of_val_eq hi)]
    refine (spec_ok _).2 ?_
    simp only [Bind.bind, Except.bind, need_neg m]
    rfl
theorem t_spec (h : IsDescription φ u d) : describe.Description.t u ⦃ r => r.val = d.ρ.T ⦄ := by
  have hT := h.row.sizes.T
  refine (spec_ok _).2 ?_
  rw [UScalar.cast_val_eq, h.row.t]
  exact Nat.mod_eq_of_lt (by simp; omega)
theorem key_spec (h : IsDescription φ u d) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ d.ρ.T) :
    describe.Description.key u j ⦃ r => bytes r.val = d.keys[j.val - 1]! ⦄ := by
  have lk := h.count
  unfold describe.Description.key
  simp only [lift, bind_tc_ok]
  have v : (core.convert.num.FromUsizeU16.from j).val = j.val := by simp
  step as ⟨i, hi⟩
  step as ⟨k, hk⟩
  rw [deref_val, ← h.keys, owned_at (by omega), hk]
  simp only [hi, v]
end Refine.RimeEarned.FixedSet
