import Rust.Std.Spec
/-! # Loops that fill an array, and powers of two -/
namespace Refine.Flat
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust

/-- A loop on 0..b that writes entry i of an array at turn i. The rest of the state stays, and pack places the array in it. -/
theorem fill_packed {T σ : Type} [Inhabited T] {N : Usize} (pack : Array T N → σ)
    (body : Span × σ → Result (ControlFlow (Span × σ) (Array T N))) (P : ℕ → T → Prop) (b : Usize) (s : Array T N)
    (hb : b.val ≤ N.val)
    (hs : ∀ (i : Usize) it it' (x : Array T N), i.val < b.val → nextOf it = ok (some i, it') →
      body (it, pack x) ⦃ r => ∃ v, P i.val v ∧ r = cont (it', pack (x.set i v)) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, pack x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, b⟩, pack s) ⦃ r => ∀ j < b.val, P j r.val[j]! ⦄ := by
  refine index_loop body (fun k y => ∃ x, y = pack x ∧ ∀ j < k, P j x.val[j]!) _ _ b _ (by simp) ⟨s, rfl, by simp⟩ ?_ ?_
  · rintro i it it' _ hi e ⟨x, rfl, h⟩
    refine spec_mono (hs i it it' x hi e) ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, rfl, _, rfl, fun j hj => ?_⟩
    have hl : x.val.length = N.val := by simp
    rw [Array.set_val_eq]
    by_cases c : j = i.val
    · subst c
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self]; exact hv
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_ne (Ne.symm c), ← getElem!_pos x.val j (by omega)]
      exact h j (by omega)
  · rintro it it' _ e ⟨x, rfl, h⟩
    exact spec_mono (hd it it' x e) fun _ r => ⟨x, r, h⟩

theorem shl_one (k : Usize) (h : k.val ≤ 31) : (1#usize <<< k : Result Usize) ⦃ r => r.val = 2 ^ k.val ⦄ := by
  have hb : k.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  have h2 : 2 ^ k.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) h
  step as ⟨r, hr, _⟩
  rw [hr, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
  cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *] <;> omega

end Refine.Flat
