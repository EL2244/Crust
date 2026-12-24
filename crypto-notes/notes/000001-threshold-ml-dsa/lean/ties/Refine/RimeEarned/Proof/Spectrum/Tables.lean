import Refine.RimeEarned.Proof.Spectrum.Words
import Whiteout.Proof.Table
/-! # The tables of cosines -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Refine.Mldsa (read_spec set_get)
open Whiteout (cosine quarter cosines)

theorem roots_eq : spectrum.ROOTS = 128#usize := by unfold spectrum.ROOTS; rfl
theorem quarter_eq : spectrum.QUARTER.val.map (·.val) = quarter := by unfold spectrum.QUARTER; decide +kernel
theorem quarter_small : ∀ m < 129, 0 ≤ quarter.getD m 0 ∧ quarter.getD m 0 ≤ 2 ^ 24 := by decide +kernel
theorem quarter_at (i : Usize) (h : i.val < 129) : Array.index_usize spectrum.QUARTER i ⦃ r => r.val = quarter.getD i.val 0 ⦄ := by
  refine spec_mono (read_spec _ i h) fun r e => ?_
  have hl : i.val < spectrum.QUARTER.val.length := by rw [spectrum.QUARTER.property]; exact h
  rw [e, ← quarter_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl,
    getElem!_pos spectrum.QUARTER.val _ hl]; rfl
theorem cosine_small {m : ℕ} (h : m < 512) : |cosine m| ≤ 2 ^ 24 := by
  rw [cosines m h, abs_le]
  split_ifs
  · have := quarter_small m (by omega); omega
  · have := quarter_small (256 - m) (by omega); omega
  · have := quarter_small (m - 256) (by omega); omega
  · have := quarter_small (512 - m) (by omega); omega
/-- The symmetries of the table. -/
theorem cosine_neg {m : ℕ} (h : m < 512) : cosine ((512 - m) % 512) = cosine m := by
  rw [cosines m h, cosines _ (Nat.mod_lt _ (by norm_num))]
  revert m; decide +kernel
theorem cosine_half {m : ℕ} (h : m < 512) : cosine ((m + 256) % 512) = -cosine m := by
  rw [cosines m h, cosines _ (Nat.mod_lt _ (by norm_num))]
  revert m; decide +kernel
theorem cosine_spec (i : Usize) (h : i.val < 512) : spectrum.cosine i ⦃ r => r.val = cosine i.val ⦄ := by
  unfold spectrum.cosine
  rw [cosines _ h]
  by_cases c1 : i.val ≤ 128
  · rw [if_pos c1, if_pos (show i ≤ 128#usize by scalar_tac)]; exact quarter_at i (by omega)
  rw [if_neg c1, if_neg (show ¬ i ≤ 128#usize by scalar_tac)]
  by_cases c2 : i.val ≤ 256
  · rw [if_pos c2, if_pos (show i ≤ 256#usize by scalar_tac)]
    step as ⟨j, hj⟩
    refine spec_bind (quarter_at j (by omega)) fun x hx => ?_
    have := quarter_small j.val (by omega)
    step as ⟨y, hy⟩
    rw [hy, hx, hj]
  rw [if_neg c2, if_neg (show ¬ i ≤ 256#usize by scalar_tac)]
  by_cases c3 : i.val ≤ 384
  · rw [if_pos c3, if_pos (show i ≤ 384#usize by scalar_tac)]
    step as ⟨j, hj⟩
    refine spec_bind (quarter_at j (by omega)) fun x hx => ?_
    have := quarter_small j.val (by omega)
    step as ⟨y, hy⟩
    rw [hy, hx, hj]
  rw [if_neg c3, if_neg (show ¬ i ≤ 384#usize by scalar_tac)]
  step as ⟨j, hj⟩
  exact spec_mono (quarter_at j (by omega)) fun x hx => by rw [hx, hj]

/-- The real and the imaginary part of X^i at the root t. -/
def cosAt (i t : ℕ) : ℤ := cosine (i * (2 * t + 1) % 512)
def sinAt (i t : ℕ) : ℤ := cosine ((i * (2 * t + 1) + 384) % 512)
theorem kernel_row_spec (j : Usize) (h : j.val < 128) :
    spectrum.kernel_row j ⦃ r => ∀ s < 128, (r.val[s]!).val = cosAt j.val s ⦄ := by
  unfold spectrum.kernel_row spectrum.kernel_row_loop
  rw [roots_eq]
  refine spec_mono (fill_loop _ (fun s (v : I32) => v.val = cosAt j.val s) _ _ _ (by simp) (by simp) ?_ ?_) fun r hr s hs =>
    hr.1 s (by simp) hs
  · intro t it it' o _ ht e _ _
    have ht : t.val < 128 := ht
    simp only [spectrum.kernel_row_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    have : j.val * i1.val ≤ 128 * 256 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    refine spec_bind (cosine_spec i3 (by omega)) fun i4 h4 => ?_
    step as ⟨a, ha⟩
    exact ⟨i4, by rw [h4, h3, h2, h1, hi, cosAt], by rw [ha]⟩
  · intro it it' o e
    simp only [spectrum.kernel_row_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem power_row_spec (i : Usize) (h : i.val < 256) : spectrum.power_row i
    ⦃ r => ∀ t < 64, (r.val[t]!).val = cosAt i.val t ∧ (r.val[64 + t]!).val = sinAt i.val t ⦄ := by
  unfold spectrum.power_row spectrum.power_row_loop
  refine index_loop _ (fun k (r : Array I32 128#usize) => ∀ t < k, (r.val[t]!).val = cosAt i.val t ∧ (r.val[64 + t]!).val = sinAt i.val t)
    _ _ _ _ (by simp) (fun t ht => by simp at ht) ?_ ?_
  · intro t it it' o ht e hs
    have ht : t.val < 64 := ht
    simp only [spectrum.power_row_loop.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    have : i.val * i2.val ≤ 256 * 128 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    refine spec_bind (cosine_spec i4 (by omega)) fun i5 h5 => ?_
    step as ⟨o1, ho1⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    have : i.val * i7.val ≤ 256 * 128 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i8, h8⟩
    step as ⟨i9, h9⟩
    step as ⟨i10, h10⟩
    refine spec_bind (cosine_spec i10 (by omega)) fun i11 h11 => ?_
    step as ⟨i12, h12⟩
    step as ⟨a, ha⟩
    refine ⟨_, rfl, fun s hs' => ?_⟩
    rw [ha, set_get _ _ _ _ (show i12.val < 128 by omega), set_get _ _ _ _ (show i12.val < 128 by omega), ho1,
      set_get _ _ _ _ (show t.val < 128 by omega), set_get _ _ _ _ (show t.val < 128 by omega), if_neg (by omega),
      if_neg (show ¬ 64 + s = t.val by omega)]
    by_cases c : s = t.val
    · rw [if_pos c, if_pos (by omega), h5, h4, h3, h2, h1, h11, h10, h9, h8, h7, h6, c]; exact ⟨rfl, rfl⟩
    · rw [if_neg c, if_neg (by omega)]; exact hs s (by omega)
  · intro it it' o e hs
    simp only [spectrum.power_row_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem push_get {T : Type} [Inhabited T] (l : List T) (a : T) (j : ℕ) (h : j ≤ l.length) :
    (l ++ [a])[j]! = if j = l.length then a else l[j]! := by
  split
  · rename_i c; subst c; simp
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show j < l.length by omega)]
def PowersTo (k : ℕ) (v : alloc.vec.Vec (Array I32 128#usize)) : Prop := v.length = k ∧ ∀ i < k, ∀ s < 64,
  ((v.val[i]!).val[s]!).val = cosAt i s ∧ ((v.val[i]!).val[64 + s]!).val = sinAt i s
def KernelTo (k : ℕ) (v : alloc.vec.Vec (Array I32 128#usize)) : Prop := v.length = k ∧ ∀ j < k, ∀ s < 128,
  ((v.val[j]!).val[s]!).val = cosAt j s
theorem tables_spec : spectrum.Tables.new ⦃ t => PowersTo 256 t.powers ∧ KernelTo 128 t.kernel ⦄ := by
  unfold spectrum.Tables.new spectrum.Tables.new_loop0 spectrum.Tables.new_loop1
  rw [roots_eq]
  refine spec_bind (index_loop _ PowersTo (PowersTo 256) _ _ _ (by simp) ⟨rfl, fun i hi => by simp at hi⟩ ?_ ?_) fun p hp => ?_
  · rintro i it it' v hi e ⟨hl, hs⟩
    have hi : i.val < 256 := hi
    simp only [spectrum.Tables.new_loop0.body, e, bind_tc_ok]
    refine spec_bind (power_row_spec i hi) fun a ha => ?_
    step as ⟨v', hv⟩
    refine ⟨_, rfl, by simp [hv, hl], fun j hj => ?_⟩
    rw [hv, push_get _ _ _ (by scalar_tac)]
    split
    · rename_i c; rw [show j = i.val by scalar_tac]; exact ha
    · exact hs j (by scalar_tac)
  · intro it it' v e hs
    simp only [spectrum.Tables.new_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
  refine spec_bind (index_loop _ KernelTo (KernelTo 128) _ _ _ (by simp) ⟨rfl, fun i hi => by simp at hi⟩ ?_ ?_) fun k hk =>
    (spec_ok _).2 ⟨hp, hk⟩
  · rintro i it it' v hi e ⟨hl, hs⟩
    have hi : i.val < 128 := hi
    simp only [spectrum.Tables.new_loop1.body, e, bind_tc_ok]
    refine spec_bind (kernel_row_spec i hi) fun a ha => ?_
    step as ⟨v', hv⟩
    refine ⟨_, rfl, by simp [hv, hl], fun j hj => ?_⟩
    rw [hv, push_get _ _ _ (by scalar_tac)]
    split
    · rename_i c; rw [show j = i.val by scalar_tac]; exact ha
    · exact hs j (by scalar_tac)
  · intro it it' v e hs
    simp only [spectrum.Tables.new_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem tables_exist : ∃ t, spectrum.Tables.new = ok t := let ⟨t, e, _⟩ := spec_imp_exists tables_spec; ⟨t, e⟩
theorem kernel_table {t} (ht : spectrum.Tables.new = ok t) : t.kernel.length = 128 ∧ ∀ j < 128, ∀ s < 128,
    ((t.kernel.val[j]!).val[s]!).val = Whiteout.cosine (j * (2 * s + 1) % 512) := by
  have := tables_spec; rw [ht, spec_ok] at this; exact this.2
theorem power_table {t} (ht : spectrum.Tables.new = ok t) : t.powers.length = 256 ∧ ∀ i < 256, ∀ s < 64,
    ((t.powers.val[i]!).val[s]!).val = cosAt i s ∧ ((t.powers.val[i]!).val[64 + s]!).val = sinAt i s := by
  have := tables_spec; rw [ht, spec_ok] at this; exact this.1
end Refine.RimeEarned
