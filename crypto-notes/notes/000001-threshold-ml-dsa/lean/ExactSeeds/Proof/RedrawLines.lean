import ExactSeeds.Proof.RedrawScaled
/-! # One line of the draw at a spoil: intervals, ranks of kept lines, and residues that follow from known values -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset ExactSeeds.Lines ExactSeeds.Batch
open Common hiding shown law
open LowerBounds.Exact (law law_bind law_pure law_sample law_map Plain)
open scoped BigOperators ENNReal

/-! ## Intervals -/

theorem val_sub {m : ℕ} [NeZero m] (x : ℕ) {k : ℕ} (hk : k ≤ m) : ((x : ZMod m) - k).val = (x + m - k) % m := by
  rw [← ZMod.val_natCast, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
theorem given_interval {m : ℕ} [NeZero m] (k lo w : ℕ) (hk : k ≤ m) (hw : w < m) {E : ZMod m → Prop}
    (hE : ∀ s, E s ↔ ∃ v ≤ w, (lo + v + m - k) % m = s.val) :
    (interval lo w).map (fun x : ℤ => (x : ZMod m) - k) = given (unif (ZMod m)) E := by
  rw [given_unif_range (β := Fin (w + 1)) (f := fun v => ((lo + v.val : ℕ) : ZMod m) - k)]
  · refine ext_mean fun g => ?_
    simp only [interval, mean_map, mean_map']
    exact congrArg _ (funext fun v => by push_cast; rfl)
  · intro v v' e
    have e : (v.val : ZMod m) = v'.val := by simpa using e
    have := congrArg ZMod.val e
    rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this
    exact Fin.ext this
  · refine fun s => (hE s).trans ⟨fun ⟨v, hv, e⟩ => ⟨⟨v, by omega⟩, ZMod.val_injective _ ?_⟩, fun ⟨v, e⟩ => ⟨v, by omega, ?_⟩⟩
    · rw [val_sub _ hk, e]
    · rw [← e, val_sub _ hk]
/-- The draw on an interval is uniform among the residues with the given top. -/
theorem withTop_eq {k h : ℕ} (h1 : 8191 ≤ k) (h2 : k ≤ 2 ^ 20) (hh : h < 8) :
    law (withTop k h) = given (unif Fq) (window k · = h) := by
  have hq : q = 8380417 := rfl
  rw [withTop, law_map, law_sample]
  split_ifs with z
  · refine given_interval k 8191 1040384 (by omega) (by omega) fun s => ?_
    have := ZMod.val_lt s
    unfold window
    generalize s.val = x at *
    rw [hq] at this ⊢
    refine ⟨fun e => ?_, fun ⟨v, hv, e⟩ => ?_⟩
    · by_cases c : x + k < 2 ^ 20
      exacts [⟨x + k - 8191, by omega, by omega⟩, ⟨x + k - 2 ^ 23, by omega, by omega⟩]
    · have : x + k = 8191 + v ∨ x + k = 2 ^ 23 + v := by by_cases c : 8191 + v < k <;> omega
      omega
  · refine Eq.trans (by push_cast; rfl) (given_interval k (2 ^ 20 * h) 1048575 (by omega) (by omega) fun s => ?_)
    have := ZMod.val_lt s
    unfold window
    generalize s.val = x at *
    rw [hq] at this ⊢
    refine ⟨fun e => ⟨x + k - 2 ^ 20 * h, by omega, by omega⟩, fun ⟨v, hv, e⟩ => ?_⟩
    have : x + k = 2 ^ 20 * h + v := by omega
    omega
theorem shown_range {b h : ℕ} (hb : b ≤ 6) {s : Fp} (e : shown b (s.val + 3) = some h) :
    64 ≤ 2 ^ b * h ∧ 2 ^ b * h + 2 ^ b ≤ 1024 := by
  obtain ⟨c, rfl⟩ := shown_some e
  have := ZMod.val_lt s
  interval_cases b <;> omega
theorem shown_iff {b h m : ℕ} (h1 : 64 ≤ 2 ^ b * h) : shown b m = some h ↔ 2 ^ b * h ≤ m ∧ m < 2 ^ b * h + 2 ^ b := by
  have pos : 0 < 2 ^ b := by positivity
  refine ⟨fun e => ?_, fun ⟨a, c⟩ => ?_⟩
  · rw [(shown_some e).2]
    have := Nat.div_add_mod m (2 ^ b)
    have := Nat.mod_lt m pos
    omega
  · rw [shown, if_neg (by omega), Nat.div_eq_of_lt_le (by rwa [mul_comm]) (by rwa [add_mul, one_mul, mul_comm])]
/-- The draw on an interval is uniform among the residues that show the same. -/
theorem withShown_eq {b : ℕ} (hb : b ≤ 6) (s₀ : Fp) :
    law (withShown b (shown b (s₀.val + 3))) = given (unif Fp) fun s => shown b (s.val + 3) = shown b (s₀.val + 3) := by
  rw [withShown, law_map, law_sample]
  cases e : shown b (s₀.val + 3) with
  | none =>
    refine given_interval 3 3 60 (by omega) (by omega) fun s => ?_
    have := ZMod.val_lt s
    unfold shown
    refine ⟨fun e => ⟨s.val, ?_, by omega⟩, fun ⟨v, hv, e⟩ => if_pos (by omega)⟩
    split_ifs at e
    omega
  | some h =>
    obtain ⟨h1, h2⟩ := shown_range hb e
    have pos : 0 < 2 ^ b := by positivity
    refine Eq.trans (by push_cast; rfl) (given_interval 3 (2 ^ b * h) (2 ^ b - 1) (by omega) (by omega) fun s => ?_)
    have := ZMod.val_lt s
    rw [shown_iff h1]
    exact ⟨fun e => ⟨s.val + 3 - 2 ^ b * h, by omega, by omega⟩, fun ⟨v, hv, e⟩ => by omega⟩

/-! ## Residues that follow from known values -/

theorem nonce_back {k : ℕ} (h1 : 8191 ≤ k) (h2 : k ≤ 2 ^ 20) {s : Fq} (h : window k s ≠ 0) :
    (nonceOf k s : Fq) + 524287 - k + 2 ^ 20 * window k s = s := by
  have hq : q = 8380417 := rfl
  have := ZMod.val_lt s
  have e : (s.val + k) % 2 ^ 20 + 2 ^ 20 * window k s = s.val + k := by unfold window at h ⊢; omega
  have e' := congrArg (Nat.cast : ℕ → Fq) e
  rw [nonceOf, Int.cast_sub, Int.cast_natCast]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at e'
  push_cast at e' ⊢
  linear_combination e'
theorem digit_iff {b h V : ℕ} (h1 : 64 ≤ 2 ^ b * h) (h2 : 2 ^ b * h + 2 ^ b ≤ 1024) (hV : V < 2 ^ b) (s : Fp) :
    s = 2 ^ b * h + V - 3 ↔ shown b (s.val + 3) = some h ∧ (s.val + 3) % 2 ^ b = V := by
  have e : (2 ^ b * h + V - 3 : Fp).val + 3 = 2 ^ b * h + V := by
    have := val_sub (m := 1021) (2 ^ b * h + V) (k := 3) (by omega)
    push_cast at this
    omega
  refine ⟨fun c => ?_, fun ⟨a, c⟩ => ZMod.val_injective _ ?_⟩
  · rw [c, e, shown_iff h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hV]
    omega
  · have := Nat.div_add_mod (s.val + 3) (2 ^ b)
    rw [← (shown_some a).2] at this
    omega
theorem num_plus {b V : ℕ} (B : ℕ → Bit) (hV : V < 2 ^ b) : (num b fun e => B e + bit V e) = num b B ^^^ V := by
  rw [← num_xor (num_lt _ _) hV]
  exact num_congr fun e he => by rw [bit_num, below, if_pos he]

/-! ## Ranks of kept lines -/

theorem length_kept (n : ℕ) (keep : ℕ → Prop) : ((List.range n).filter fun l => keep l).length = keptBefore keep n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, keptBefore, keptBefore, range_add_one, filter_insert]
    by_cases h : keep n <;> simp [h]
theorem pick_rank {n l : ℕ} {keep : ℕ → Prop} (hl : l < n) (h : keep l) : pick n keep (keptBefore keep l) = some l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hl
  rw [pick, add_assoc, List.range_add, List.filter_append, List.getElem?_append_right (length_kept l keep).le, length_kept,
    Nat.sub_self, List.range_succ_eq_map]
  simp [h]
theorem pick_iff {n t l : ℕ} {keep : ℕ → Prop} : pick n keep t = some l ↔ l < n ∧ keep l ∧ keptBefore keep l = t :=
  ⟨fun h => ⟨(pick_some h).1, (pick_some h).2, pick_inj (pick_rank (pick_some h).1 (pick_some h).2) h⟩,
    fun ⟨a, b, c⟩ => c ▸ pick_rank a b⟩
end ExactSeeds.Proof.Batch
