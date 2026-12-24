import Refine.SeedEngine.Proof.CheckBits.Wipe
import Refine.SeedEngine.Proof.Check.Base
/-! # K as a check ring -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Bits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Refine.SeedEngine.Proof _root_.SeedEngine
open Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open Refine.Mldsa (Gives read)

theorem read_part (t : Tape) {i n a : ℕ} (h : 32 * a + 32 ≤ n) : ((read t i n).drop (32 * a)).take 32 = read t (i + 32 * a) 32 := by
  refine List.ext_getElem (by simp [Refine.Mldsa.read]; omega) fun j h1 h2 => ?_
  simp only [Refine.Mldsa.read, List.getElem_take, List.getElem_drop, List.getElem_ofFn, Nat.add_assoc]

theorem draw_many_spec (W : Words64) {st t i} (n : Usize) (out : alloc.vec.Vec k.K) (hn : n.val < 2 ^ 40) (ho : out.val.length < 2 ^ 40)
    (h : Gives st t i) : k.K.Insts.Seed_engineCheckWhole.draw_many st n out ⦃ st' r =>
      (∃ v, r.val = out.val ++ v ∧ elsK v = (List.range n.val).map fun a => kOf (read t (i + 32 * a) 32)) ∧ Gives st' t (i + 32 * n.val) ⦄ := by
  unfold k.K.Insts.Seed_engineCheckWhole.draw_many
  have := umax W
  step as ⟨len, hl⟩
  refine spec_bind (fromElem_spec _ _ rfl len) fun b hb => ?_
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (Refine.Mldsa.squeeze_spec st _ h) ?_
  rintro ⟨st', y⟩ ⟨h1, h2, h3⟩
  have e : b.slice.val.length = 32 * n.val := by
    show b.val.length = _
    rw [hb, List.length_replicate, hl]
  rw [e] at h1 h2 h3
  dsimp only
  refine spec_bind (Pₘ := fun r => ∃ v, r.val = out.val ++ v ∧ elsK v = (List.range n.val).map fun a => kOf (read t (i + 32 * a) 32)) ?_
    fun r hr => (spec_ok _).2 ⟨hr, h3⟩
  unfold k.K.Insts.Seed_engineCheckWhole.draw_many_loop
  refine index_loop _ (fun m r => ∃ v, r.val = out.val ++ v ∧ elsK v = (List.range m).map fun a => kOf (read t (i + 32 * a) 32))
    _ _ _ _ (by simp) ⟨[], by simp, rfl⟩ ?_ ?_
  · rintro m it it' z hm e ⟨v, I1, I2⟩
    have lv : v.length = m.val := by simpa [elsK] using congrArg List.length I2
    have lz : z.val.length = out.val.length + m.val := by rw [I1, List.length_append, lv]
    simp only [k.K.Insts.Seed_engineCheckWhole.draw_many_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    step as ⟨c, hc⟩
    have ly : (⟨y⟩ : alloc.vec.Vec U8).val.length = 32 * n.val := h1
    step as ⟨p, hp, lp⟩
    step as ⟨q, hq⟩
    step as ⟨z', hz⟩
    refine ⟨_, rfl, v ++ [q], by rw [hz, I1, List.append_assoc], ?_⟩
    rw [List.range_succ, List.map_append, ← I2, elsK, List.map_append, List.map_singleton, List.map_singleton, hq, hp, List.slice,
      bytes_take, bytes_drop, vec_mk_val, h2, show c.val - a.val = 32 by omega, List.take_take, min_self, ha, read_part t (by omega)]
    rfl
  · rintro it it' z e I
    simp only [k.K.Insts.Seed_engineCheckWhole.draw_many_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem wholeK (W : Words64) : WholeLaws checkK (fun _ => True) elK k.K.Insts.Seed_engineCheckWhole where
  clone _ := rfl
  clone' _ := rfl
  zero := by
    obtain ⟨z, e, rfl⟩ := spec_imp_exists defaultK_spec
    exact ⟨_, e, trivial, elK_zero⟩
  plus a b _ _ := spec_mono (plusK_spec a b) fun _ h => ⟨trivial, h⟩
  minus a b _ _ := spec_mono (plusK_spec a b) fun _ h => ⟨trivial, h.trans (CharTwo.sub_eq_add _ _).symm⟩
  times a b _ _ := spec_mono (timesK_spec a b) fun _ h => ⟨trivial, h⟩
  draw st t i n out l j hn ho h e := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine spec_mono (draw_many_spec W n out hn ho h) ?_
    rintro ⟨st', r⟩ ⟨⟨v, h1, h2⟩, h3⟩
    exact ⟨⟨v, h1, fun _ _ => trivial, h2⟩, h3⟩
  draws t a b i l j e := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine ⟨by simp, i + 32 * a, congrArg some (Prod.ext ?_ rfl), congrArg some (Prod.ext ?_ (by dsimp only; omega))⟩
    · simp [← List.map_take, List.take_range]
    · refine List.ext_getElem (by simp) fun c h1 h2 => ?_
      simp [Nat.mul_add, Nat.add_assoc]
  none t i := rfl
  nodes := ⟨nodes_K, digits_one _⟩
  node m _ := spec_mono (nodeK_spec m) fun _ h => ⟨trivial, h⟩
  is_node a _ := is_nodeK_spec a
  basis n a h _ := spec_mono (basisK_spec n a h) fun _ h => ⟨fun _ _ => trivial, h⟩
  dot a b _ _ h := spec_mono (dotK_spec a b h) fun _ h => ⟨trivial, h⟩
  of m planes count d v h t := spec_mono (dataK_spec d) fun r e =>
    ⟨⟨fun _ _ => trivial, e ▸ (IsVec.ksOf h).1⟩, e ▸ (IsVec.ksOf h).2 t⟩
  wrap m planes v _ _ := (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  mix v w size count _ _ h1 h8 hc hv := spec_mono (mixK_spec v w size count h1 h8 hc hv) fun _ h => ⟨fun _ _ => trivial, h⟩

end Refine.SeedEngine.Batch.Proof.Bits
