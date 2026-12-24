import Refine.Ogive.Proof.Making.Coins
import Refine.Ogive.Proof.Circuit
import Refine.Ogive.Proof.Sets.Grid
/-! # The lengths of the levels -/
noncomputable section
namespace Refine.Ogive.Pooling
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
variable [X : ogive.Ext] {x : circuit.Program} {c : Program}

omit X in
theorem levelLen_le {ns : ℕ} (h : ns ≤ 2 ^ 24) (n : ℕ) : levelLen ns n ≤ 2 ^ 21 := by
  have f := Refine.Nunatak.Check.fits h
  unfold levelLen Nunatak.Engine.Check.count
  by_cases c : n ≤ 4
  · split_ifs with a b
    · omega
    · have := f 4 (by simp); omega
    · have := f n (by simp; omega); omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have w : Nunatak.Engine.Check.width ns (k + 1) ≤ 1 := by
      refine Nat.sInf_le ⟨le_rfl, ?_⟩
      rw [Nunatak.Engine.Check.before, if_neg (by omega), one_pow, show 4 - k = 0 by omega]
      generalize Nunatak.Engine.Check.before ns k = m
      obtain ⟨l1, l2⟩ : 1 ≤ Nunatak.Engine.Check.least 0 m ∧ m ≤ Nunatak.Engine.Check.least 0 m ^ (0 + 1) :=
        Nat.sInf_mem (s := {L | 1 ≤ L ∧ m ≤ L ^ (0 + 1)}) ⟨max m 1, by simp⟩
      rw [zero_add, pow_one] at l2
      exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul l1).2 (by omega))
    rw [if_neg (by omega), if_neg (by omega)]; omega
omit X in
theorem levelsTo_succ (ns n : ℕ) : levelsTo ns (n + 1) = levelsTo ns n + levelLen ns n := by simp [levelsTo, List.range_succ]
omit X in
theorem levelsTo_le {ns : ℕ} (h : ns ≤ 2 ^ 24) (n : ℕ) : levelsTo ns n ≤ n * 2 ^ 21 := by
  induction n with
  | zero => simp [levelsTo]
  | succ n ih => have := levelLen_le h n; rw [levelsTo_succ]; omega
theorem lens_spec (h : IsProgram x c) (hc : c.Sound) (kits : Usize) (hk : kits.val ≤ 4096) :
    prove.lens x kits ⦃ r => nats r.val = upTo 5 (levelLen (kits.val / 16 * c.slots)) ⦄ := by
  have := usize_big
  have k := hc.sizes.2.2.2.2.1
  have e16 : nunatak.params.LANES.val = 16 := by unfold nunatak.params.LANES; rfl
  have cap : kits.val / 16 * c.slots ≤ 2 ^ 24 := (Nat.mul_le_mul (show kits.val / 16 ≤ 256 by omega) k).trans (by norm_num)
  unfold prove.lens prove.lens_loop
  step as ⟨i, hi⟩
  refine spec_bind (slots_spec h hc) fun j hj => ?_
  rw [e16] at hi
  refine spec_bind (Usize.mul_spec (by rw [hi, hj]; scalar_tac)) fun n hn => ?_
  have hn : n.val = kits.val / 16 * c.slots := by rw [← hi, ← hj]; exact hn
  refine spec_bind (gf_proves.sent n (by omega)) fun v hv => ?_
  rw [hn] at hv
  generalize kits.val / 16 * c.slots = ns at hv cap
  have lv : v.val.length = 5 := by simpa using congrArg List.length hv
  have g (p : ℕ) (hp : p < 5) : (v.val[p]!).val = Nunatak.Engine.Check.count ns p := by
    have := congrArg (·[p]?) hv
    simp only [nats, List.getElem?_map, List.getElem?_range hp, List.getElem?_eq_getElem (show p < v.val.length by omega), Option.map_some,
      Option.some.injEq] at this
    rwa [getElem!_pos v.val p (by omega)]
  refine spec_mono (Rime.Tie.fill_list (·.val) _ (fun p (u : Usize) => u.val = levelLen ns p) _ _ v (by simp) (by simp) ?_ ?_) ?_
  · intro p it it' w _ hp e h1 _ h2
    have hp : p.val < 5 := by simpa [lv] using hp
    simp only [prove.lens_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (grid_put w p (by omega)) ?_
    rintro ⟨a, back⟩ ⟨ha, hb⟩
    have ea : a.val = Nunatak.Engine.Check.count ns p.val := by rw [ha, h2 _ (.inr le_rfl), g _ hp]
    have le := levelLen_le cap p.val
    unfold levelLen at le ⊢
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (Usize.mul_spec (by scalar_tac)) fun b eb => (spec_ok _).2 ⟨back b, b, ?_, hb b, rfl⟩
    have : b.val = a.val * 32 := eb
    omega
  · intro it it' w e
    simp [prove.lens_loop.body, e]
  · rintro r ⟨h1, h2, -⟩
    refine List.ext_getElem (by simp [h1, lv]) fun p g1 g2 => ?_
    have hp : p < 5 := by simpa using g2
    have := h2 p (by simp) (by simpa [lv] using hp)
    rw [getElem!_pos r.val p (by omega)] at this
    simpa [nats, upTo] using this
theorem levels_len_spec (h : IsProgram x c) (hc : c.Sound) (kits : Usize) (hk : kits.val ≤ 4096) :
    prove.levels_len x kits ⦃ r => r.val = levelsTo (kits.val / 16 * c.slots) 5 ⦄ := by
  have := usize_big
  have cap : kits.val / 16 * c.slots ≤ 2 ^ 24 :=
    (Nat.mul_le_mul (show kits.val / 16 ≤ 256 by omega) hc.sizes.2.2.2.2.1).trans (by norm_num)
  unfold prove.levels_len prove.levels_len_loop
  refine spec_bind (lens_spec h hc kits hk) fun v hv => ?_
  generalize kits.val / 16 * c.slots = ns at hv cap
  have lv : v.val.length = 5 := by simpa using congrArg List.length hv
  refine index_loop _ (fun k (u : Usize) => u.val = levelsTo ns k) _ _ _ _ (by simp) (by simp [levelsTo]) ?_ ?_
  · intro p it it' u hp e hu
    have hp : p.val < 5 := by simpa [lv] using hp
    simp only [prove.levels_len_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Rime.Tie.vec_index v p (by omega)) fun a ha => ?_
    have ea : a.val = levelLen ns p.val := by
      rw [← upTo_get (levelLen ns) hp, ← hv, ha, getElem!_pos (nats v.val) _ (by simp; omega), getElem!_pos v.val _ (by omega)]; simp [nats]
    have le := levelsTo_le cap (p.val + 1)
    rw [levelsTo_succ] at le ⊢
    refine spec_bind (Usize.add_spec (by scalar_tac)) fun b eb => (spec_ok _).2 ⟨b, rfl, ?_⟩
    have : b.val = u.val + a.val := eb
    omega
  · intro it it' u e hu
    simp only [prove.levels_len_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lv] using hu⟩
omit X in
/-- The shape of the wires of a pool is within the caps of the check. -/
theorem _root_.Refine.Ogive.IsWires.capped {ρ y W s} (h : IsWires ρ y W s) : W.shape.sum = W.J / 16 * W.program.slots ∧ W.shape.sum ≤ 2 ^ 24 ∧
    W.shape.length ≤ 2 ^ 24 := by
  obtain ⟨-, -, -, -, -, a, b⟩ := wires_lengths W h.count.2.1 0 0 0
  have k := h.sound.sizes; have j : W.J / 16 ≤ 256 := by have := h.count; omega
  refine ⟨a, a ▸ ?_, b ▸ ?_⟩
  · exact (Nat.mul_le_mul j k.2.2.2.2.1).trans (by norm_num)
  · exact (Nat.mul_le_mul j k.2.2.2.1).trans (by norm_num)
end Refine.Ogive.Pooling
