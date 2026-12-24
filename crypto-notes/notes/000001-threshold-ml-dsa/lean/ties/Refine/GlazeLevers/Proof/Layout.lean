import Refine.GlazeLevers.Proof.Layout.Fours
import Refine.GlazeLevers.Proof.Layout.Calls
import Refine.GlazeLevers.Proof.Layout.Fill
import Refine.GlazeLevers.Proof.Coin.Rounds
/-! # The layout meets its laws -/
noncomputable section
namespace Refine.GlazeLevers.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers ControlFlow Classical Layout
open Glaze (Words64)

theorem sum_spec (v : alloc.vec.Vec Usize) (hl : v.val.length ≤ 16) (hv : ∀ x ∈ v.val, x.val ≤ 64) :
    layout.Layout.new_loop ⟨0#usize, v.len⟩ v 0#usize ⦃ r => r.val = (nats v.val).sum ∧ r.val ≤ 1024 ⦄ := by
  unfold layout.Layout.new_loop
  refine index_loop _ (fun k (m : Usize) => m.val = ((nats v.val).take k).sum ∧ m.val ≤ 64 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro r it it' m hr nx ⟨h1, h2⟩
    have hr : r.val < v.val.length := by simpa using hr
    have := hv v.val[r.val] (List.getElem_mem _)
    simp only [layout.Layout.new_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨x, hx⟩
    rw [← hx] at this
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_, by omega⟩
    rw [List.take_add_one, List.sum_append, hy, h1, List.getElem?_eq_getElem (by simpa [nats] using hr)]
    simp [nats, hx]
  · rintro it it' m nx ⟨h1, h2⟩
    simp only [layout.Layout.new_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    have e : v.len.val = v.val.length := by simp
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp [nats])], by omega⟩
/-- values before the test of the caps. -/
theorem values_early (w : Words64) (l : layout.Layout) (hp : l.per_block.val * l.blocks.val ≤ 65536) (hb : l.blocks.val ≤ 65536) (hg : l.groups.val ≤ 64)
    (hc : l.chain.val ≤ 23) (hi : l.index.val ≤ 7) (hm : l.masks.val ≤ 1024) :
    l.values ⦃ r => r.val = (l.per_block.val * l.blocks.val + 5 * l.groups.val) * (l.chain.val + l.index.val + l.masks.val + 1) + 4 * l.blocks.val ∧ r.val ≤ 2 ^ 30 ⦄ := by
  have := big w; have := lanes_val; have := link_val
  have b : (l.per_block.val * l.blocks.val + 5 * l.groups.val) * (l.chain.val + l.index.val + l.masks.val + 1) ≤ 70000 * 2048 := Nat.mul_le_mul (by omega) (by omega)
  unfold layout.Layout.values layout.Layout.value layout.Layout.coins layout.Layout.squares layout.Layout.sources
  simp only [bind_assoc]
  step as ⟨c, h0⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨s, hs⟩; step as ⟨q, hq⟩; step as ⟨q1, hq1⟩
  have e : i2.val * q1.val = (l.per_block.val * l.blocks.val + 5 * l.groups.val) * (l.chain.val + l.index.val + l.masks.val + 1) := by simp [*]
  step as ⟨k, hk⟩; step as ⟨r, hr⟩
  scalar_tac

theorem new_spec [glaze_lasting_levers.Ext] [Class.Laws] (w : Words64) (per blocks groups chain comb : Usize) (tree : Bool) (cls) :
    layout.Layout.new per blocks groups chain comb tree cls ⦃ r => Option.Rel LayoutIs r (Layout.of per.val blocks.val groups.val chain.val comb.val tree cls) ⦄ := by
  have := big w; have := degree_val; have cl := cap_le cls
  have : glaze_lasting_samples.params.MOST_GROUPS.val = 64 := by simp [glaze_lasting_samples.params.MOST_GROUPS]
  set L : Layout := ⟨per.val, blocks.val, groups.val, chain.val, comb.val.log2, tree, cls, Coin.asked chain.val comb.val.log2 tree⟩ with hL
  have no (h : ¬ ((comb.val = 128 ∨ comb.val = 64) ∧ L.Fits)) :
      (ok none : Result (Option layout.Layout)) ⦃ r => Option.Rel LayoutIs r (Layout.of per.val blocks.val groups.val chain.val comb.val tree cls) ⦄ := by
    unfold Layout.of; dsimp only; rw [if_neg h]; exact (spec_ok _).2 .none
  unfold layout.Layout.new
  refine spec_bind (Class.Laws.constants cls) fun c ⟨ec, _⟩ => ?_
  refine spec_bind (Pₘ := fun b => (b = true ↔ 1 ≤ per.val ∧ 1 ≤ blocks.val ∧ per.val * blocks.val ≤ cap cls)) ?_ fun counts hc => ?_
  · split
    · split
      · split
        · step as ⟨i, hi⟩
          rw [decide_eq_true_eq, UScalar.le_equiv, hi, ec, Nat.le_div_iff_mul_le (by scalar_tac), Nat.mul_comm]
          exact ⟨fun x => ⟨by scalar_tac, by scalar_tac, x⟩, fun x => x.2.2⟩
        · exact (spec_ok _).2 (by simp; scalar_tac)
      · refine (spec_ok _).2 ⟨(by cases ·), fun ⟨_, b, d⟩ => ?_⟩
        have : per.val ≤ per.val * blocks.val := Nat.le_mul_of_pos_right _ b
        scalar_tac
    · exact (spec_ok _).2 (by simp; scalar_tac)
  have c0 : Array.index_usize layout.CHAIN 0#usize ⦃ r => r.val = 4 ⦄ := by step as ⟨r, hr⟩; simp [hr, layout.CHAIN]
  have c1 : Array.index_usize layout.CHAIN 1#usize ⦃ r => r.val = 23 ⦄ := by step as ⟨r, hr⟩; simp [hr, layout.CHAIN]
  step with c0 as ⟨i, hi⟩
  refine spec_bind (Pₘ := fun c => (c = true ↔ 4 ≤ chain.val ∧ chain.val ≤ 23 ∧ (comb.val = 128 ∨ comb.val = 64))) ?_ fun sized hs => ?_
  · split
    · step with c1 as ⟨i1, h1⟩
      split_ifs <;> refine (spec_ok _).2 ?_ <;> simp <;> scalar_tac
    · exact (spec_ok _).2 (by simp; scalar_tac)
  split
  case isFalse c =>
    refine no fun ⟨_, f⟩ => c (hc.2 ⟨f.1, f.2.1, ?_⟩)
    have := (sizes f).2.2.2.2.2.2.2.1; have := (values_le f).1; have := f.2.2.2.2.2.2.2.1
    show L.coins ≤ cap L.cls; omega
  rename_i c; have hc := hc.1 c
  split
  case isFalse c => exact no fun ⟨e, f⟩ => c (hs.2 ⟨f.2.2.2.2.1, f.2.2.2.2.2.1, e⟩)
  rename_i c; have hs := hs.1 c
  split
  · exact no fun ⟨_, f⟩ => by have : 1 ≤ groups.val := f.2.2.1; scalar_tac
  split
  · exact no fun ⟨_, f⟩ => by have : groups.val ≤ 64 := f.2.2.2.1; scalar_tac
  have hg : 1 ≤ groups.val ∧ groups.val ≤ 64 := by scalar_tac
  step with core.num.Usize.ilog2_spec comb (by omega) as ⟨i1, h1⟩
  have lg : comb.val.log2 = 6 ∨ comb.val.log2 = 7 := by rcases hs.2.2 with e | e <;> rw [e] <;> decide
  step as ⟨index, hx⟩
  have ex : index.val = comb.val.log2 := by rw [hx, UScalar.cast_val_eq, ← h1]; exact Nat.mod_eq_of_lt (by scalar_tac)
  refine spec_bind (Coin.asked_spec chain index tree ⟨hs.1, hs.2.1⟩ (ex ▸ lg)) fun asked ha => ?_
  obtain ⟨la, ba⟩ := Coin.asked_small ⟨hs.1, hs.2.1⟩ (ex ▸ lg) ha
  step with sum_spec asked la ba as ⟨masks, hm, hm'⟩
  have ea : nats asked.val = L.asked := by rw [ha, ex]
  have em : masks.val = L.masks := by rw [hm, ea]; rfl
  have ecs : L.coins = per.val * blocks.val := rfl
  have bl : blocks.val ≤ per.val * blocks.val := Nat.le_mul_of_pos_left _ hc.1
  unfold layout.Layout.coins layout.Layout.sevens layout.Layout.sources
  dsimp only
  step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
  refine spec_bind (units_raw w _ L rfl ex.symm rfl ⟨hs.1, hs.2.1⟩ lg) fun v hv => ?_
  have lv : v.val.length = L.units.length := by rw [← hv]; simp [twos]
  have ul : L.units.length = L.pairs + 2 ∧ L.pairs ≤ 22 := by
    have : (ends L).length ≤ L.chain - 1 := (List.length_filter_le ..).trans (by simp)
    have : L.chain ≤ 23 := hs.2.1
    unfold pairs; rw [units_length]; omega
  step as ⟨i7, h7⟩
  have e7 : i7.val = L.pairs := by scalar_tac
  have b8 : i5.val * i7.val ≤ 65536 * 22 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i8, h8⟩; step as ⟨i9, h9⟩; step as ⟨i10, h10⟩; step as ⟨fours, hf⟩
  have ef : fours.val = L.fours := by rw [hf, h10, h9, h8, h4, h3, h5, e7, Layout.fours, ecs]; simp [degree_val]
  refine spec_bind (values_early w _ (by dsimp only; omega) (by dsimp only; omega) hg.2 hs.2.1 (by dsimp only; omega) hm') fun i11 ⟨h11, b11⟩ => ?_
  have ev : i11.val = L.values := by rw [h11, ex, em]; rfl
  clear h11 hv
  have dv := degree_val
  step as ⟨i12, h12⟩
  rw [dv] at h12 hf
  have bf : fours.val ≤ 2 ^ 20 := by omega
  step as ⟨i13, h13⟩
  step as ⟨i14, h14⟩
  have mx : i14.val = max i12.val i13.val := by
    rw [h14, core.cmp.impls.OrdUsize.max]
    split
    · next z => have : i13.val < i12.val := z; omega
    · next z => have : ¬ i13.val < i12.val := z; omega
  have es : i14.val = L.samples := by rw [mx, h12, h13, ev, ef, samples]; congr 2
  have b14 : i14.val ≤ 2 ^ 30 := by omega
  have m15 : glaze_lasting_samples.params.DEGREE.val * i14.val = 256 * i14.val := by rw [dv]
  step as ⟨i15, h15⟩
  split
  · next z => exact no fun ⟨_, f⟩ => by have : 256 * L.samples ≤ cap cls := f.2.2.2.2.2.2.2.1; have : i15.val > _ := z; omega
  rename_i z1; have z1 : ¬ i15.val > _ := z1
  have : chain.val + index.val ≤ 30 := by omega
  step as ⟨i16, h16⟩; step as ⟨i17, h17⟩
  have e17 : i17.val = L.sources := by rw [h17, ex]; rfl
  split
  · next z => exact no fun ⟨_, f⟩ => by have := f.2.2.2.2.2.2.2.2; have : i16.val > i17.val := z; omega
  rename_i z2; have z2 : ¬ i16.val > i17.val := z2
  have f : L.Fits := ⟨hc.1, hc.2.1, hg.1, hg.2, hs.1, hs.2.1, lg, by show _ ≤ cap cls; omega, by omega⟩
  have sh : L = ⟨per.val, blocks.val, groups.val, chain.val, index.val, tree, cls, nats asked.val⟩ := by rw [ea, ex]
  refine spec_bind (fours_spec w (l := ⟨per, blocks, groups, chain, index, tree, cls, asked, masks, _, i14, _, _⟩) ⟨sh, em⟩ f es fours ef) fun ⟨taken, out⟩ ⟨v1, x1, e1, e2, e3, e4⟩ => ?_
  dsimp only at e1 e2 ⊢
  subst e1
  refine spec_bind (fill_spec w _ L sh em f _ (by rw [deref_val]; exact e2) e3) fun r ⟨v2, x2, e5, e6, e7⟩ => ?_
  subst e5
  unfold Layout.of; dsimp only; rw [if_pos ⟨hs.2.2, f⟩]
  exact (spec_ok _).2 (.some ⟨sh, ⟨em, es, e7⟩, e6, e4, ⟨f, by rw [rounds, ← ea]; simpa using la, by
    rw [← ea]; intro x m; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m; exact ba y hy⟩, rfl⟩)

end Refine.GlazeLevers.Lay
namespace Refine.GlazeLevers
open Lay
theorem Layout.claim : Layout.Claim := fun w =>
  { new := new_spec w
    counts := fun h => ⟨coins_spec w h, sources_spec w h, masks_spec h, squares_spec w h, sevens_spec h, rounds_spec h, units_spec w h, clone_eq⟩
    source := fun h => source_spec w h
    mask := fun h => mask_spec w h
    plain := fun h => plain_spec w h
    mu := fun h => mu_spec w h
    spare := fun h => spare_spec w h
    cross := fun h => cross_spec w h
    plan := fun h => plan_spec w h
    openings := fun h => openings_spec w h }
end Refine.GlazeLevers
