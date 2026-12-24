import Refine.GlazeLasting.Proof.Matrix.Times
import Refine.GlazeProof.Proof.Runs
/-! # The entries among the first words of a stream, and the value of one word -/
noncomputable section
namespace Refine.GlazeLasting.Matrix
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze_lasting Classical Finset
open Glaze (Flow firstKept draws)
open Glaze.Rotation (bmod_small)

def cand (f : Flow) (t : ℕ) : Option ℤ := entry (number (Mldsa.read f (4 * t) 4))
def kept (f : Flow) (T : ℕ) : List ℤ := (List.range T).filterMap (cand f)
theorem kept_succ (f T) : kept f (T + 1) = kept f T ++ (cand f T).toList := by
  rw [kept, List.range_succ, List.filterMap_append]; cases h : cand f T <;> simp [kept, h]
theorem kept_mono (f) {T T'} (h : T ≤ T') : (kept f T).length ≤ (kept f T').length := by
  induction h with
  | refl => rfl
  | step _ ih => rw [kept_succ, List.length_append]; omega
theorem first_at (f : Flow) {j T v} (h : j ≤ T) (e : cand f T = some v) (n : ∀ t, j ≤ t → t < T → cand f t = none) :
    firstKept 4 (fun b => entry (number b)) f (4 * j) = some (v, 4 * (T + 1)) := by
  have c (t) : entry (number (Mldsa.read f (4 * j + 4 * t) 4)) = cand f (j + t) := by rw [cand, Nat.mul_add]
  have ex : ∃ t, (entry (number (Mldsa.read f (4 * j + 4 * t) 4))).isSome := ⟨T - j, by rw [c, Nat.add_sub_cancel' h, e]; rfl⟩
  have fd : Nat.find ex = T - j := (Nat.find_eq_iff ex).2 ⟨by rw [c, Nat.add_sub_cancel' h, e]; rfl, fun t ht => by rw [c, n _ (by omega) (by omega)]; simp⟩
  unfold firstKept
  rw [dif_pos ex]
  congr 2
  · rw [Option.get_of_eq_some]; beta_reduce; rw [fd, c, Nat.add_sub_cancel' h, e]
  · rw [fd]; omega
theorem draws_kept (f : Flow) : ∀ T, ∃ j ≤ T, draws (firstKept 4 (fun b => entry (number b)) f) (kept f T).length 0 = some (kept f T, 4 * j) ∧
    ∀ t, j ≤ t → t < T → cand f t = none
  | 0 => ⟨0, le_rfl, rfl, fun _ _ h => by omega⟩
  | T + 1 => by
    obtain ⟨j, le, e, n⟩ := draws_kept f T
    rw [kept_succ]
    cases h : cand f T with
    | none => exact ⟨j, by omega, by simpa using e, fun t a b => if c : t = T then c ▸ h else n t a (by omega)⟩
    | some v =>
      refine ⟨T + 1, le_rfl, ?_, fun _ _ _ => by omega⟩
      simp only [Option.toList_some, List.length_append, List.length_singleton, draws, e, Option.bind_eq_bind, Option.bind_some, first_at f le h n]
      rfl
theorem row_kept (f : Flow) {n} : ∀ T, n ≤ (kept f T).length → drawn f n = some ((kept f T).take n)
  | 0, h => by obtain rfl : n = 0 := by simpa [kept] using h
               rfl
  | T + 1, h => by
    by_cases c : n ≤ (kept f T).length
    · rw [row_kept f T c, kept_succ, List.take_append_of_le_length c]
    · have e : n = (kept f (T + 1)).length := by
        have := kept_succ f T; cases h' : cand f T <;> simp [h'] at this <;> simp [this] at h ⊢ <;> omega
      obtain ⟨j, -, d, -⟩ := draws_kept f (T + 1)
      rw [drawn, e, d, List.take_length]; rfl
theorem kept_of_draws (f : Flow) : ∀ n x j, draws (firstKept 4 (fun b => entry (number b)) f) n 0 = some (x, j) → ∃ T, j = 4 * T ∧ n ≤ (kept f T).length
  | 0, _, _, h => ⟨0, by cases h; rfl, by simp⟩
  | n + 1, x, j, h => by
    simp only [draws, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨xs, i⟩, e, ⟨v, k⟩, e', z⟩ := h
    obtain ⟨T, rfl, le⟩ := kept_of_draws f n xs i e
    dsimp only at e'
    unfold firstKept at e'
    split at e'
    · next ex =>
      have s := Nat.find_spec ex
      cases e'; cases z
      refine ⟨T + Nat.find ex + 1, by ring, ?_⟩
      rw [← Nat.mul_add] at s
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 s
      have := kept_mono f (Nat.le_add_right T (Nat.find ex))
      beta_reduce at hw
      rw [kept_succ, cand, hw]; simp; omega
    · cases e'
theorem kept_of_row {f : Flow} {n} (h : (drawn f n).isSome) : ∃ T, n ≤ (kept f T).length := by
  rw [drawn, Option.isSome_map, Option.isSome_iff_exists] at h
  obtain ⟨⟨x, j⟩, e⟩ := h
  obtain ⟨T, -, le⟩ := kept_of_draws f n x j e
  exact ⟨T, le⟩

theorem table_length : table.length = 734 := by rw [table, nats_length]; exact matrix.sizes.SIZES.property
theorem table_get (s) (h : s < matrix.sizes.SIZES.val.length) : matrix.sizes.SIZES.val[s].val = table[s]! := by
  rw [getElem!_pos table s (by rw [table, nats_length]; exact h)]; simp [table, nats]
theorem entry_le {x v} (h : entry x = some v) : |v| ≤ 733 := by
  have := table_length
  simp only [entry] at h
  split at h
  · next c =>
    have : table.findIdx (x / 2 < ·) ≤ 733 := by
      by_contra n
      have := List.not_of_lt_findIdx (p := fun y => decide (x / 2 < y)) (xs := table) (i := 733) (by omega)
      rw [getElem!_pos table 733 (by omega)] at c
      simp [c] at this
    cases h; split <;> simp <;> omega
  · cases h
theorem kept_le {f T} : ∀ a ∈ kept f T, |a| ≤ 733 := fun a m => by obtain ⟨_, _, e⟩ := List.mem_filterMap.1 m; exact entry_le e
/-- Each start passes only sizes that lie at or below all words with these top bits. -/
def Starts (st : List U16) : Prop := st.length = 2048 ∧ ∀ top < 2048, st[top]!.val ≤ 733 ∧ ∀ s < st[top]!.val, table[s]! ≤ top * 2 ^ 20
theorem starts_spec : matrix.starts ⦃ v => Starts v.val ⦄ := by
  have ix : matrix.INDEX.val = 11 := by simp [matrix.INDEX]
  have ln : matrix.sizes.SIZES.val.length = 734 := matrix.sizes.SIZES.property
  have := usize_big
  unfold matrix.starts matrix.starts_loop0
  have nb : 11 < System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
  step as ⟨i, _⟩
  step as ⟨n, hn⟩
  have hn : n.val = 2048 := by rw [hn, ix]; simp [U32.size, U32.numBits]
  refine span_loop steps32 _ (fun k (s : alloc.vec.Vec U16 × Usize) => s.1.val.length = k ∧ s.2.val ≤ 733 ∧ (∀ x < s.2.val, table[x]! ≤ k * 2 ^ 20) ∧
    ∀ top < k, s.1.val[top]!.val ≤ 733 ∧ ∀ x < s.1.val[top]!.val, table[x]! ≤ top * 2 ^ 20) _ _ _ _ ⟨rfl, by simp, by simp, by simp⟩ ?_ ?_
  · intro top it it' ⟨out, size⟩ _ ht e ⟨lo, ls, I, J⟩
    dsimp only at lo ls I J
    simp only [matrix.starts_loop0.body, e, bind_tc_ok, lift]
    have inner : matrix.starts_loop0_loop0 size top ⦃ s => s.val ≤ 733 ∧ ∀ x < s.val, table[x]! ≤ top.val * 2 ^ 20 ⦄ := by
      unfold matrix.starts_loop0_loop0
      refine loop.spec_decr_nat (fun s => 733 - s.val) (fun s => s.val ≤ 733 ∧ ∀ x < s.val, table[x]! ≤ top.val * 2 ^ 20) _ _ _ ?_ ⟨ls, I⟩
      rintro s ⟨a, b⟩
      simp only [matrix.starts_loop0_loop0.body, lift, bind_tc_ok]
      step as ⟨m, hm⟩
      have hm : m.val = 733 := by rw [hm]; simp [ln]
      split
      swap
      · exact (spec_ok _).2 ⟨a, b⟩
      step as ⟨y, hy⟩
      step as ⟨k, hk⟩
      step as ⟨z, hz⟩
      have hz : z.val = top.val * 2 ^ 20 := by
        rw [hz, hk, ix, Nat.shiftLeft_eq]; simp only [U32.size, U32.numBits, UScalarTy.numBits]; omega
      split
      swap
      · exact (spec_ok _).2 ⟨a, b⟩
      next c c' =>
      step as ⟨s', hs⟩
      refine ⟨by scalar_tac, fun x hx => ?_, by scalar_tac⟩
      by_cases q : x = s.val
      · rw [q, ← table_get _ (by scalar_tac), ← hy, ← hz]; exact c'
      · exact b x (by omega)
    step with inner as ⟨s, a, b⟩
    step as ⟨o, ho⟩
    have c : (UScalar.cast .U16 s).val = s.val := by scalar_tac
    refine .inl ⟨_, rfl, by simp [ho, lo], a, fun x hx => (b x hx).trans (by omega), fun t h => ?_⟩
    rw [ho]
    by_cases q : t = top.val
    · rw [q, ← lo, getElem!_pos _ _ (by simp), List.getElem_concat_length rfl, c, lo]; exact ⟨a, b⟩
    · have := J t (by omega)
      rw [getElem!_pos _ _ (by omega)] at this
      rwa [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega)]
  · intro it it' ⟨out, size⟩ e ⟨lo, _, _, J⟩
    simp only [matrix.starts_loop0.body, e, bind_tc_ok, spec_ok]
    rw [hn] at lo J
    exact ⟨_, rfl, by simpa using lo, by simpa using J⟩
theorem value_spec (w : U32) (st : Slice U16) (h : Starts st.val) : matrix.value w st ⦃ r => r.map (·.val) = entry w.val ⦄ := by
  have ix : matrix.INDEX.val = 11 := by simp [matrix.INDEX]
  have ln : matrix.sizes.SIZES.val.length = 734 := matrix.sizes.SIZES.property
  have tl := table_length; have := h.1; have := usize_big
  unfold matrix.value
  step as ⟨high, hh⟩
  rw [Nat.shiftRight_eq_div_pow, pow_one] at hh
  simp only [lift, bind_tc_ok]
  step as ⟨m, hm⟩
  have hm : m.val = 733 := by rw [hm]; simp [ln]
  step as ⟨y, hy⟩
  have hy : y.val = table[733]! := by rw [hy, table_get, hm]
  simp only [entry, ← hh, ← hy]
  split
  · next c => rw [spec_ok, if_neg (by scalar_tac)]; rfl
  next c =>
  have c : high.val < y.val := by scalar_tac
  rw [if_pos c]
  step as ⟨k, hk⟩
  step as ⟨t, ht⟩
  rw [hk, ix, Nat.shiftRight_eq_div_pow] at ht
  have ct : (UScalar.cast .Usize t).val = t.val := by scalar_tac
  have bt : t.val < 2048 := by scalar_tac
  step as ⟨s, hs⟩
  obtain ⟨s1, s2⟩ := h.2 _ bt
  rw [getElem!_pos st.val _ (by omega)] at s1 s2
  simp only [ct] at hs
  rw [← hs] at s1 s2
  have cs : (UScalar.cast .Usize s).val = s.val := by scalar_tac
  have run : matrix.value_loop high (UScalar.cast .Usize s) ⦃ z => z.val ≤ 733 ∧ table.findIdx (high.val < ·) = z.val ⦄ := by
    unfold matrix.value_loop
    refine loop.spec_decr_nat (fun s => 733 - s.val) (fun s => s.val ≤ 733 ∧ ∀ x < s.val, table[x]! ≤ high.val) _ _ _ ?_
      ⟨by omega, fun x hx => (s2 x (by omega)).trans (by omega)⟩
    rintro z ⟨a, b⟩
    simp only [matrix.value_loop.body]
    step as ⟨u, hu⟩
    have hu : u.val = table[z.val]! := by rw [hu, table_get]
    split
    · next c' =>
      have c' : u.val ≤ high.val := c'
      have : z.val ≠ 733 := fun q => by rw [q] at hu; omega
      step as ⟨z', hz⟩
      refine ⟨by omega, fun x hx => ?_, by omega⟩
      by_cases q : x = z.val
      · rw [q, ← hu]; exact c'
      · exact b x (by omega)
    · next c' =>
      have c' : high.val < u.val := by scalar_tac
      refine (spec_ok _).2 ⟨a, (List.findIdx_eq (by omega)).2 ⟨?_, fun j hj => ?_⟩⟩
      · rw [getElem!_pos table _ (by omega)] at hu; simpa [← hu] using c'
      · have := b j hj; rw [getElem!_pos table _ (by omega)] at this; simpa using this
  step with run as ⟨z, z1, z2⟩
  have cz : (UScalar.hcast .I16 z).val = z.val := by
    rw [UScalar.hcast_val_eq]; exact bmod_small (k := 15) (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega)
  have bit := and_low (x := w) (m := 1#u32) (k := 1) (by simp)
  rw [z2]
  split
  · next q =>
    step as ⟨n, hn⟩
    rw [if_pos (by rw [q] at bit; simp at bit; omega), ← cz, ← hn]; rfl
  · next q => rw [spec_ok, if_neg fun q' => q (UScalar.eq_of_val_eq (by rw [bit]; simpa using q')), ← cz]; rfl
end Refine.GlazeLasting.Matrix
