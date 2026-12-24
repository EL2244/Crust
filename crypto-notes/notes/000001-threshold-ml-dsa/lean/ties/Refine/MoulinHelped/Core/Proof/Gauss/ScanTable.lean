import Refine.MoulinHelped.Core.Proof.Gauss.ScanBase
open MoulinHelped
namespace Refine.Helped.Scan
open Rust hiding slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_core.gauss

def entry (c : List U128) (k : ℕ) : ℕ := (c.map (·.val)).getD k 0
theorem entry_in {c : List U128} {k : ℕ} (h : k < c.length) : entry c k = (c.get ⟨k, h⟩).val := by simp [entry, h]
theorem entry_past {c : List U128} {k : ℕ} (h : c.length ≤ k) : entry c k = 0 := by simp [entry, h]
def address (c : List U128) (k p : ℕ) : ℕ := 128 * dig (2 * entry c k) p + placeAt p
theorem address_lt (c : List U128) (k : ℕ) {p : ℕ} (hp : p < 32) : address c k p < 2 ^ 16 := by
  unfold address dig placeAt; omega
theorem field_of {a : ℕ → ℕ} (h : ∀ i, a i < 2 ^ 16) :
    ∀ i < 4, (∑ n ∈ Finset.range 4, a n * 2 ^ (16 * n)) / 2 ^ (16 * i) % 2 ^ 16 = a i := by
  intro i hi
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  interval_cases i <;> norm_num at * <;> omega
theorem sum_lt {a : ℕ → ℕ} (h : ∀ i, a i < 2 ^ 16) (k : ℕ) : ∑ n ∈ Finset.range k, a n * 2 ^ (16 * n) < 2 ^ (16 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show 16 * (k + 1) = 16 + 16 * k by ring, pow_add]
    have := Nat.mul_le_mul_right (2 ^ (16 * k)) (Nat.succ_le_of_lt (h k))
    rw [Nat.succ_mul] at this
    omega
theorem dig_eq (x p : ℕ) : x >>> (4 * p) &&& 15 = dig x p := by
  rw [show 15 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]; rfl

theorem addresses_spec (c : Slice U128) (hc : ∀ k, entry c.val k < 2 ^ 127) (first p : Usize) (hf : first.val < 1000)
    (hp : p.val < 32) : scan.addresses c first p ⦃ r => ∀ i < 4,
      r.val / 2 ^ (16 * i) % 2 ^ 16 = address c.val (first.val + i) p.val ⦄ := by
  unfold scan.addresses scan.addresses_loop
  refine span_loop _ (fun k (w : U64) => w.val = ∑ n ∈ Finset.range k, address c.val (first.val + n) p.val * 2 ^ (16 * n))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' w _ hi e I
    have hi : i.val < 4 := by simpa using hi
    simp only [scan.addresses_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    have digit : (if k < c.len then (do
        let i3 ← first + i
        let i4 ← Slice.index_usize c i3
        let i5 ← 2#u128 * i4
        let i6 ← 4#usize * p
        let i7 ← i5 >>> i6
        ok (i7 &&& 15#u128)) else ok 0#u128) ⦃ v => v.val = dig (2 * entry c.val (first.val + i.val)) p.val ⦄ := by
      split
      · step as ⟨k', hk'⟩
        step as ⟨x, hx⟩
        have ex : x.val = entry c.val (first.val + i.val) := by rw [hx, entry_in (by scalar_tac)]; simp [hk']
        have := hc (first.val + i.val)
        step as ⟨y, hy⟩
        step as ⟨s, hs⟩
        step as ⟨z, hz⟩
        rw [UScalar.val_and, hz, hy, hs, ex]
        exact dig_eq _ _
      · rw [entry_past (by scalar_tac)]
        simp [dig]
    step with digit as ⟨v, hv⟩
    have vl : v.val < 16 := hv ▸ Nat.mod_lt _ (by decide)
    step as ⟨v', hv'⟩
    have ev : v'.val = v.val := by rw [hv']; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    step as ⟨pl, hpl⟩
    step as ⟨m, hm⟩
    step as ⟨a, ha⟩
    have al : a.val < 128 := by rw [ha]; unfold placeAt; omega
    step as ⟨t, ht⟩
    have et : t.val = address c.val (first.val + i.val) p.val := by rw [ht, hm, hpl, ev, hv, ha]; rfl
    have tl := address_lt c.val (first.val + i.val) hp
    step as ⟨t', ht'⟩
    have et' : t'.val = t.val := by rw [ht']; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    step as ⟨s, hs⟩
    step as ⟨u, hu⟩
    have top := sum_lt (fun n => address_lt c.val (first.val + n) hp) (i.val + 1)
    have le : 2 ^ (16 * (i.val + 1)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Finset.sum_range_succ, ← I] at top
    have eu : u.val = address c.val (first.val + i.val) p.val * 2 ^ (16 * i.val) := by
      rw [hu, et', et, hs, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits]; simp; omega)
    step as ⟨w', hw⟩
    exact ⟨_, rfl, by rw [Finset.sum_range_succ, ← I, hw, eu]⟩
  · intro it it' w e I
    simp only [scan.addresses_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun i hi => ?_⟩
    rw [I]
    exact field_of (fun n => address_lt c.val (first.val + n) hp) i hi

def Rows (c : List U128) (first : ℕ) (g : List (Array U64 2#usize)) : Prop := ∀ p < g.length, ∀ i < 8,
  ((g[p]!).val[i / 4]!).val / 2 ^ (16 * (i % 4)) % 2 ^ 16 = address c (first + i) p
def Group (c : List U128) (first : ℕ) (g : List (Array U64 2#usize)) : Prop :=
  g.length ≤ 32 ∧ 2 * entry c first < 16 ^ g.length ∧ Rows c first g
theorem group_spec (c : Slice U128) (hc : ∀ k, entry c.val k < 2 ^ 127) (first : Usize) (hf : first.val < 900)
    (hl : first.val < c.val.length) :
    scan.Table.new_loop0_loop0 c first (alloc.vec.Vec.new _) 0#usize ⦃ g => Group c.val first.val g.val ⦄ := by
  unfold scan.Table.new_loop0_loop0
  refine loop.spec_decr_nat (fun x => 32 - x.2.val)
    (fun x => x.1.val.length = x.2.val ∧ x.2.val ≤ 32 ∧ Rows c.val first.val x.1.val) _ _ _ ?_ ⟨by simp, by simp, by simp [Rows]⟩
  rintro ⟨g, p⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  have small := hc first.val
  unfold scan.Table.new_loop0_loop0.body
  dsimp only
  split
  · have hp : p.val < 32 := by scalar_tac
    step as ⟨x, hx⟩
    have ex : x.val = entry c.val first.val := by rw [hx, entry_in hl]; simp
    step as ⟨y, hy⟩
    step as ⟨s, hs⟩
    step as ⟨z, hz⟩
    split
    · step with addresses_spec c hc first p (by omega) hp as ⟨a, ha⟩
      step as ⟨f, ef⟩
      step with addresses_spec c hc f p (by omega) hp as ⟨b, hb⟩
      step as ⟨g', eg⟩
      step as ⟨p', ep⟩
      refine ⟨by rw [eg, ep]; simp [h1], by omega, fun q hq i hi => ?_, by omega⟩
      rw [eg] at hq ⊢
      by_cases e : q < g.val.length
      · rw [← h3 q e i hi]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left e]
      · obtain rfl : q = g.val.length := by simp at hq; omega
        rw [List.getElem!_eq_getElem?_getD (l := g.val ++ _), List.getElem?_concat_length, Option.getD_some, h1]
        by_cases l : i < 4
        · rw [show i / 4 = 0 by omega, Nat.mod_eq_of_lt l]; exact ha i l
        · rw [show i / 4 = 1 by omega, show first.val + i = f.val + i % 4 by omega]; exact hb _ (Nat.mod_lt _ (by decide))
    · refine (spec_ok _).2 ⟨by omega, ?_, h3⟩
      have : z.val = 0 := by scalar_tac
      rw [hz, hy, hs, ex, Nat.shiftRight_eq_div_pow, pow_mul, Nat.div_eq_zero_iff] at this
      rw [h1]; simpa using this
  · refine (spec_ok _).2 ⟨by omega, ?_, h3⟩
    rw [show g.val.length = 32 by scalar_tac]; omega
theorem new_spec (c : Slice U128) (hc : ∀ k, entry c.val k < 2 ^ 127) {E : ℕ} (hE : E ≤ 20) (hl : c.val.length ≤ 8 * E ∧ 8 * E < c.val.length + 8) :
    scan.Table.new c ⦃ t => t.val.length = E ∧ ∀ e < E, Group c.val (8 * e) (t.val[e]!).val ⦄ := by
  suffices h : scan.Table.new_loop0 c (alloc.vec.Vec.new _) 0#usize ⦃ t =>
      t.val.length = E ∧ ∀ e < E, Group c.val (8 * e) (t.val[e]!).val ⦄ by
    unfold scan.Table.new
    step with h as ⟨t, a, b⟩
    exact ⟨a, b⟩
  unfold scan.Table.new_loop0
  refine loop.spec_decr_nat (fun x => 160 - x.2.val) (fun x => x.2.val = 8 * x.1.val.length ∧ x.2.val ≤ 8 * E ∧
    ∀ e < x.1.val.length, Group c.val (8 * e) (x.1.val[e]!).val) _ _ _ ?_ ⟨by simp, by simp, by simp⟩
  rintro ⟨t, f⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  unfold scan.Table.new_loop0.body
  dsimp only
  split
  · have hf : f.val < c.val.length := by scalar_tac
    step with group_spec c hc f (by omega) (by omega) as ⟨g, hg⟩
    step as ⟨t', et⟩
    step as ⟨f', ef⟩
    refine ⟨by rw [et, ef]; simp; omega, by omega, fun e he => ?_, by omega⟩
    rw [et] at he ⊢
    by_cases l : e < t.val.length
    · have := h3 e l
      simpa [List.getElem!_eq_getElem?_getD, List.getElem?_append_left l] using this
    · obtain rfl : e = t.val.length := by simp at he; omega
      rw [show (t.val ++ [g])[t.val.length]! = g by simp, ← h1]; exact hg
  · have : t.val.length = E := by scalar_tac
    exact (spec_ok _).2 ⟨this, this ▸ h3⟩

theorem wide_list : tables.WIDE.val.map (·.val) = Run.gaList := by unfold tables.WIDE; decide +kernel
theorem wide_entry (k : ℕ) : entry tables.WIDE.val k = Run.gaTab (k + 1) := by rw [entry, wide_list]; rfl
theorem wide_small (k : ℕ) : entry tables.WIDE.val k < 2 ^ 127 := by
  have : ∀ x ∈ Run.gaList, x < 2 ^ 127 := by decide +kernel
  rw [entry, wide_list, List.getD_eq_getElem?_getD]
  cases e : Run.gaList[k]? with
  | none => simp
  | some x => exact this x (List.mem_of_getElem? e)
@[step] theorem wide_spec : scan.wide ⦃ TableIs ⦄ := by
  unfold scan.wide
  step as ⟨s, es⟩
  have ev : s.val = tables.WIDE.val := by rw [es]; simp
  refine spec_mono (new_spec s (ev ▸ wide_small) le_rfl (by rw [ev]; simp)) fun t ⟨h1, h2⟩ => ⟨h1, fun e he => ?_⟩
  obtain ⟨a, b, c⟩ := h2 e he
  rw [ev, wide_entry] at b
  refine ⟨a, b, fun p hp i hi => ?_⟩
  rw [c p hp i hi, address, ev, wide_entry]
end Refine.Helped.Scan
