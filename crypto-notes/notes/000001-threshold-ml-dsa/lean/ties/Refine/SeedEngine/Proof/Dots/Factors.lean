import Refine.SeedEngine.Proof.Dots.Own
import Refine.SeedEngine.Proof.Dots.Weighed
import Refine.SeedEngine.Proof.Dots.Many
import Refine.SeedEngine.Proof.Roots.Base
import Refine.SeedEngine.Proof.Check.ResiduesCross
/-! # Factors, linear parts and columns of a dot on bits -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.SeedEngine.Proof.Residue

theorem run8 : check.dots.RUN.val = 8 := by unfold check.dots.RUN; rfl
theorem power_lt {m : ℕ} {z : Array k.K 8#usize} (hz : ArePowers m z) {c : ℕ} (h : c < m) (h8 : m ≤ 8) : elK z.val[c]! = zeta m ^ c := by
  have := power_at hz (show c < 8 by omega)
  rwa [if_pos h] at this

theorem few_spec (W : Words64) (m cols : Usize) (z : Array k.K 8#usize) (h1 : 1 ≤ m.val) (h8 : m.val ≤ 8) (hc : cols.val * m.val ≤ 8)
    (hz : ArePowers m.val z) : check.dots.few m cols z ⦃ r => ∀ j < cols.val * m.val,
      elK r.val[j]! = gen ^ (j / m.val) * zeta m.val ^ (j % m.val) ⦄ := by
  have := umax W
  unfold check.dots.few check.dots.few_loop
  step as ⟨n, en⟩
  rw [← en] at hc ⊢
  refine index_loop _ (fun t (s : Array k.K 8#usize × k.K) => elK s.2 = gen ^ (t / m.val) ∧
    ∀ j < t, elK s.1.val[j]! = gen ^ (j / m.val) * zeta m.val ^ (j % m.val)) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨f, p⟩ hi e ⟨hp, hf⟩
    dsimp only at hp hf
    have i8 : i.val < (8#usize).val := by show _ < 8; omega
    have md := Nat.mod_lt i.val h1
    simp only [check.dots.few_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    refine spec_bind (at_spec z i1 (by show _ < 8; omega)) fun a ea => spec_bind (timesK_spec p a) fun b eb => ?_
    refine spec_bind (Array.index_mut_usize_spec f i (by simpa using i8)) ?_
    rintro ⟨_, _⟩ ⟨-, rfl⟩
    have put : ∀ j < i.val + 1, elK (f.set i b).val[j]! = gen ^ (j / m.val) * zeta m.val ^ (j % m.val) := fun j hj => by
      by_cases c : i.val = j
      · subst c; rw [set_same _ _ _ i8, eb, hp, ea, e1, power_lt hz md h8]
      · rw [set_other _ _ _ c]; exact hf j (by omega)
    simp only [uncurry_apply_pair]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    split <;> rename_i c
    · have c : (i.val + 1) % m.val = 0 := by rw [← e2, ← e3, c]; rfl
      refine spec_bind (timesK_spec p _) fun p' ep => (spec_ok _).2 ⟨(f.set i b, p'), rfl, ?_, put⟩
      show elK p' = _
      have : (i.val + 1) / m.val = i.val / m.val + 1 := by rw [Nat.succ_div, if_pos (Nat.dvd_of_mod_eq_zero c)]
      rw [ep, hp, elK_gen, this]
      exact (pow_succ _ _).symm
    · have c : ¬ (i.val + 1) % m.val = 0 := fun k => c (by rw [UScalar.eq_equiv, e3, e2, k]; rfl)
      refine (spec_ok _).2 ⟨_, rfl, ?_, put⟩
      rw [hp, Nat.succ_div, if_neg fun k => c (Nat.mod_eq_zero_of_dvd k), Nat.add_zero]
  · rintro it it' ⟨f, p⟩ e ⟨-, hf⟩
    simp only [check.dots.few_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hf⟩

theorem packed_spec (W : Words64) (planes : Slice U64) (s : check.dots.Side) (cols count : Usize) (z : Array k.K 8#usize)
    (out : alloc.vec.Vec k.K) (h : Reads planes.val s count.val) (hc : cols.val ≤ 256) (hz : ArePowers s.m.val z)
    (ho : out.val.length < 2 ^ 50) : check.dots.packed planes s cols count z out ⦃ r => elsK r.val = elsK out.val ++
      (List.range count.val).map fun n => ∑ c ∈ range cols.val, gen ^ c * sidePt planes.val s c n ⦄ := by
  have := umax W
  have m1 := h.degree.bounds.1
  have m8 := h.degree.bounds.2.1
  have run := run8
  have : cols.val * s.m.val ≤ 256 * 8 := Nat.mul_le_mul hc m8
  unfold check.dots.packed
  step as ⟨i, ei⟩
  split <;> rename_i c
  · have c : cols.val * s.m.val ≤ 8 := by rw [← ei, ← run]; exact c
    refine spec_bind (few_spec W s.m cols z (by omega) m8 c hz) fun f hf => ?_
    simp only [lift, bind_tc_ok]
    refine spec_mono (weighed_spec W planes s cols count f.to_slice 0#usize out h (by omega) (by simp; omega) ho) fun r hr => ?_
    rw [hr]
    refine congrArg _ (List.map_congr_left fun n _ => ?_)
    rw [SeedEngine.Proof.Check.sum_blocks]
    refine sum_congr rfl fun a ha => ?_
    rw [sidePt, mul_sum]
    refine sum_congr rfl fun b hb => ?_
    have hb := mem_range.1 hb
    have lt := block_lt (mem_range.1 ha) hb
    rw [show (0#usize).val = 0 from rfl, Nat.mul_zero, Nat.zero_add, to_slice_val, elsK_getD _ (by simp; omega), hf _ lt, (split_div hb).1,
      (split_div hb).2]
    ring
  · exact many_spec W planes s cols count z out h hc hz ho

theorem factors_spec (W : Words64) (w : Slice k.K) (z : Array k.K 8#usize) (m rows outer : Usize) (h1 : 1 ≤ m.val) (h8 : m.val ≤ 8)
    (hr : rows.val ≤ 2 ^ 20) (ho : outer.val ≤ 2 ^ 20) (hw : rows.val * outer.val ≤ w.val.length) (hz : ArePowers m.val z) :
    check.dots.factors w z m rows outer ⦃ r => r.val.length = outer.val * (rows.val * m.val) + 8 ∧ ∀ o < outer.val, ∀ j < rows.val * m.val,
      elK r.val[o * (rows.val * m.val) + j]! = (elsK w.val).getD (j / m.val * outer.val + o) 0 * zeta m.val ^ (j % m.val) ⦄ := by
  have := umax W
  have run := run8
  have b1 : rows.val * m.val ≤ 2 ^ 20 * 8 := Nat.mul_le_mul hr h8
  have b2 : outer.val * (rows.val * m.val) ≤ 2 ^ 20 * (2 ^ 20 * 8) := Nat.mul_le_mul ho b1
  have := w.property
  unfold check.dots.factors
  step as ⟨i, ei⟩
  refine spec_bind (fromElem_spec _ _ rfl i) fun left el => ?_
  step as ⟨i1, e1⟩
  refine spec_bind (fromElem_spec _ _ rfl i1) fun right er => ?_
  step as ⟨i2, e2⟩
  rw [← e2] at b2
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  rw [e2] at b2 e3
  refine spec_bind (fromElem_spec _ _ rfl i4) fun out eo => ?_
  step as ⟨i5, e5⟩
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec k.K => r.val.length = i5.val ∧ ∀ j < i5.val, elK r.val[j]! = zeta m.val ^ (j % m.val)) ?_
    fun y ⟨ly, hy⟩ => ?_
  · unfold check.dots.factors_loop0
    refine Roots.rewrite_loop _ (fun j v => elK v = zeta m.val ^ (j % m.val)) i5 right (by simp [er]; omega) ?_ ?_
    · intro j it it' x hj e lx _
      have md := Nat.mod_lt j.val h1
      simp only [check.dots.factors_loop0.body, e, bind_tc_ok]
      step as ⟨a, ea⟩
      refine spec_bind (at_spec z a (by show _ < 8; omega)) fun b eb => ?_
      rw [Roots.vmut' x j (by omega)]
      simp only [bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨b, by rw [eb, ea, power_lt hz md h8], rfl⟩
    · intro it it' x e
      simp [check.dots.factors_loop0.body, e]
  rw [e5] at ly hy
  unfold check.dots.factors_loop1
  refine index_loop _ (fun t (s : alloc.vec.Vec k.K × alloc.vec.Vec k.K) => s.1.val.length = rows.val * m.val ∧
    s.2.val.length = outer.val * (rows.val * m.val) + 8 ∧ ∀ o < t, ∀ j < rows.val * m.val, elK s.2.val[o * (rows.val * m.val) + j]! =
      (elsK w.val).getD (j / m.val * outer.val + o) 0 * zeta m.val ^ (j % m.val)) _ _ _ _ (by simp)
    ⟨by simp [el, ei], by simp [eo]; omega, by simp⟩ ?_ ?_
  · rintro o it it' ⟨l, x⟩ hlt e ⟨ll, lx, hx⟩
    dsimp only at ll lx hx
    have b3 : (o.val + 1) * (rows.val * m.val) ≤ outer.val * (rows.val * m.val) := Nat.mul_le_mul_right _ hlt
    simp only [check.dots.factors_loop1.body, e, bind_tc_ok]
    step as ⟨n, en⟩
    refine spec_bind (Pₘ := fun r : alloc.vec.Vec k.K => r.val.length = n.val ∧
      ∀ j < n.val, elK r.val[j]! = (elsK w.val).getD (j / m.val * outer.val + o.val) 0) ?_ fun l' ⟨ll', hl'⟩ => ?_
    · unfold check.dots.factors_loop1_loop0
      refine Roots.rewrite_loop _ (fun j v => elK v = (elsK w.val).getD (j / m.val * outer.val + o.val) 0) n l (by omega) ?_ ?_
      · intro j it it' v hj e lv _
        have := block_lt ((Nat.div_lt_iff_lt_mul h1).2 (en ▸ hj)) hlt
        simp only [check.dots.factors_loop1_loop0.body, e, bind_tc_ok]
        step as ⟨a, ea⟩
        rw [← ea] at this
        step as ⟨b, eb⟩
        step as ⟨c, ec⟩
        refine spec_bind (slice_at_spec w c (by omega)) fun u eu => ?_
        rw [Roots.vmut' v j (by omega)]
        simp only [bind_tc_ok, uncurry_apply_pair]
        exact (spec_ok _).2 ⟨u, by rw [eu, ← ea, ← eb, ← ec, elsK_getD _ (by omega)], rfl⟩
      · intro it it' x e
        simp [check.dots.factors_loop1_loop0.body, e]
    rw [en] at ll' hl'
    step as ⟨j1, f1⟩
    have b4 : o.val * j1.val ≤ (o.val + 1) * (rows.val * m.val) := f1 ▸ Nat.mul_le_mul_right _ (Nat.le_succ _)
    step as ⟨j2, f2⟩
    step as ⟨j3, f3⟩
    step as ⟨j4, f4⟩
    rw [← f3, ← f4] at b3
    step as ⟨j5, f5⟩
    rw [f1] at f2
    rw [f3, f4, Nat.succ_mul] at f5
    rw [f3, f4, Nat.succ_mul] at b3
    refine spec_bind (write_part x j2 j5 (by omega) (by omega)) ?_
    rintro ⟨s, back⟩ ⟨ls, hb⟩
    refine spec_bind (times_into_spec s l'.deref y.deref (by simp; omega) (by simp; omega)) fun t ht => ?_
    have lt : t.val.length = rows.val * m.val := by have := congrArg List.length ht; simp [elsK] at this; omega
    obtain ⟨hb1, hb⟩ := hb t (by omega)
    refine (spec_ok _).2 ⟨(l', back t), rfl, ll', hb1.trans lx, fun p hp j hj => ?_⟩
    show elK (back t).val[_]! = _
    rw [hb]
    by_cases c : p < o.val
    · have := block_lt c hj
      rw [if_neg (by omega)]
      exact hx p c j hj
    · obtain rfl : p = o.val := by omega
      rw [if_pos (by omega), f2, Nat.add_sub_cancel_left, ← elsK_getD _ (by omega), ht,
        Gaps.zip_getD _ _ _ (by simp; omega) (by simp; omega), deref_val, deref_val, hl' j hj, hy j hj]
  · rintro it it' ⟨l, x⟩ e ⟨-, lx, hx⟩
    simp only [check.dots.factors_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lx, hx⟩

end Refine.SeedEngine.Batch.Check.Proof.Dots
