import Refine.SeedEngineFirm.Proof.Slots.Lam.Dot
import Refine.SeedEngineFirm.Proof.Slots.Lam.Mix
import Refine.SeedEngineFirm.Proof.Slots.Laws
import Refine.SeedEngine.Proof.Ring.Bridge
import Refine.SeedEngine.Proof.ImageWeights
/-! # The laws of the levels in the ring over 2^n -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Slots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Polys Refine.SeedEngine.Polys.Ring
open Finset hiding fold
open Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open Refine.Mldsa (Gives read)
variable {n : ℕ}

theorem down_is (h : n ≤ 32) {f : Result lam.Lam} {y : Lam 32} (hf : f ⦃ r => IsL 32 r y ⦄) : f ⦃ r => elL n r = down h y ⦄ :=
  spec_mono hf fun r hr => by rw [← down_el h, hr.2]
theorem plus32 (h : n ≤ 32) (a b : lam.Lam) : lam.Lam.plus a b 32#usize ⦃ r => elL n r = elL n a + elL n b ⦄ :=
  spec_mono (down_is h (lam_plus a b 32#usize (by simp))) fun r e => e.trans ((map_add ..).trans (congrArg₂ _ (down_el h a) (down_el h b)))
theorem minus32 (h : n ≤ 32) (a b : lam.Lam) : lam.Lam.minus a b 32#usize ⦃ r => elL n r = elL n a - elL n b ⦄ :=
  spec_mono (down_is h (lam_minus a b 32#usize (by simp))) fun r e => e.trans ((map_sub ..).trans (congrArg₂ _ (down_el h a) (down_el h b)))
theorem times32 (h : n ≤ 32) (a b : lam.Lam) : lam.Lam.times a b 32#usize ⦃ r => elL n r = elL n a * elL n b ⦄ :=
  spec_mono (down_is h (lam_times a b 32#usize (by simp))) fun r e => e.trans ((map_mul ..).trans (congrArg₂ _ (down_el h a) (down_el h b)))
/-- A draw of 22 bits, read in any width. -/
theorem draw22 (W : Words64) (N : Usize) (hN : N.val = 22) {st t j} (g : Gives st t j) : lam.Lam.draw st N ⦃ r st' =>
    (∀ n, elL n r = along (genL n) 256 ((split 22 256 (number (read t j 704)))[·]!)) ∧ Gives st' t (j + 704) ⦄ := by
  refine spec_mono (lam_draw W N (by omega) g) ?_
  rintro ⟨r, st'⟩ ⟨h1, h2⟩
  rw [hN] at h1 h2
  refine ⟨fun n => along_congr _ fun i hi => congrArg _ ?_, h2⟩
  have := along_inj (monic_L 22) (degree_L (by norm_num)) h1.2 i hi
  rw [under_mod h1.1] at this
  rw [this, getElem!_pos _ i (by simpa [split] using hi)]
  simp [split]
theorem draw_many_spec (W : Words64) {st t i} (c : Usize) (out : alloc.vec.Vec lam.Lam) (hc : c.val < 2 ^ 40) (ho : out.val.length < 2 ^ 40)
    (g : Gives st t i) : lam.Lam.Insts.Seed_engineCheckWhole.draw_many st c out ⦃ st' r =>
      (∃ v, r.val = out.val ++ v ∧ v.map (elL n) = drawn n t c.val i) ∧ Gives st' t (i + 704 * c.val) ⦄ := by
  unfold lam.Lam.Insts.Seed_engineCheckWhole.draw_many lam.Lam.Insts.Seed_engineCheckWhole.draw_many_loop
  refine index_loop _ (fun k (s : mldsa.keccak.Stream × alloc.vec.Vec lam.Lam) =>
    (∃ v, s.2.val = out.val ++ v ∧ v.map (elL n) = drawn n t k i) ∧ Gives s.1 t (i + 704 * k)) _ _ _ _ (by simp) ⟨⟨[], by simp, rfl⟩, g⟩ ?_ ?_
  · rintro k it it' ⟨s, r⟩ hk e ⟨⟨v, e1, e2⟩, g'⟩
    have lv : v.length = k.val := by simpa [drawn] using congrArg List.length e2
    simp only [lam.Lam.Insts.Seed_engineCheckWhole.draw_many_loop.body, e, bind_tc_ok]
    refine spec_bind (draw22 W _ (by unfold check.lam.DRAWN; rfl) g') ?_
    rintro ⟨y, s'⟩ ⟨hy, g''⟩
    refine spec_bind (push_ok W r y (by rw [show r.val = _ from e1, List.length_append]; omega)) fun r' er => ?_
    refine (spec_ok _).2 ⟨_, rfl, ⟨v ++ [y], by rw [er, show r.val = _ from e1, List.append_assoc], ?_⟩, by rwa [Nat.mul_succ, ← Nat.add_assoc]⟩
    rw [List.map_append, e2, drawn, drawn, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, hy]
  · rintro it it' ⟨s, r⟩ e hr
    simp only [lam.Lam.Insts.Seed_engineCheckWhole.draw_many_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem basis_at_spec (W : Words64) (h : n ≤ 32) (b : Usize) (hb : b.val ≤ 15) (a : P32) :
    check.ring.firm.basis_at b a ⦃ r => r.val.length = b.val ∧ ∀ i < b.val, rd (el32 n) r.val i = lag (nodeL n) b.val i (el32 n a) ⦄ := by
  unfold check.ring.firm.basis_at
  refine spec_bind (denominators_spec W plain32 (by norm_num) b 32#usize (by simp) (by simp) hb) fun v hv => ?_
  have hv : Unders (w32 32) (genL 32) b.val v.val := hv
  refine Polys.Ring.basis_spec (laws32 h) (root_L n) hb _ ⟨by simpa using hv.1, fun i hi => ?_⟩ a
  rw [deref_val, ← rd_down h (down_el32 h), show rd (el32 32) v.val i = _ from hv.2 i hi, map_prod]
  refine prod_congr rfl fun k hk => ?_
  have := mem_range.1 (mem_erase.1 hk).2
  refine (map_unit_inverse (down h) (nodes_L (n := 32) (by norm_num) i (by omega) k (by omega) (mem_erase.1 hk).1.symm)).trans ?_
  rw [map_sub, nodeL, nodeL, digits_map, digits_map, down_gen]
theorem rd_list {T R : Type} [CommRing R] {f : T → R} {l : List T} {y : List R} (hl : l.length = y.length) (h : ∀ j, rd f l j = y.getD j 0) : l.map f = y :=
  ext_getD (by simpa using hl) fun k _ => by rw [rd_getD, h]

theorem wholeL (W : Words64) (m : ℕ) (h1 : 1 ≤ n) (h : n ≤ 32) :
    WholeLaws (fieldL m n).toChecks (fun _ => True) (elL n) lam.Lam.Insts.Seed_engineCheckWhole where
  clone _ := rfl
  clone' _ := rfl
  zero := ⟨_, rfl, trivial, (lam_zero n).2⟩
  plus a b _ _ := spec_mono (plus32 h a b) fun _ e => ⟨trivial, e⟩
  minus a b _ _ := spec_mono (minus32 h a b) fun _ e => ⟨trivial, e⟩
  times a b _ _ := spec_mono (times32 h a b) fun _ e => ⟨trivial, e⟩
  draw st t i c out l j hc ho g e := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine spec_mono (draw_many_spec (n := n) W c out hc ho g) ?_
    rintro ⟨st', r⟩ ⟨⟨v, h1, h2⟩, h3⟩
    exact ⟨⟨v, h1, fun _ _ => trivial, h2⟩, h3⟩
  draws t a b i l j e := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine ⟨by simp [drawn], i + 704 * a, congrArg some (Prod.ext ?_ rfl), congrArg some (Prod.ext ?_ (by dsimp only; omega))⟩
    · simp [drawn, ← List.map_take, List.take_range]
    · refine List.ext_getElem (by simp [drawn]) fun c h1 h2 => ?_
      simp [drawn, Nat.mul_add, Nat.add_assoc]
  none t i := rfl
  nodes := ⟨nodes_L h1, digits_one _⟩
  node k hk := spec_bind (node_spec (x := genL n) (laws32 h) k (by omega)) fun a ha => spec_mono (of_spec h a) fun _ e => ⟨trivial, e.trans ha.1⟩
  is_node a _ := spec_bind (low_spec plain64 a) fun k hk => spec_mono (is_nodeK_spec k) fun r e => by
    rw [e, hk n h1, ← meets_L h1, elL_ev]; rfl
  basis b a hb _ := read_el h a fun u eu => spec_bind (basis_at_spec W h b hb u) fun v hv => spec_bind (widen_spec W h v _ (by simp; omega)) <| by
    rintro ⟨_, r⟩ ⟨z, ez, hz⟩
    refine (spec_ok _).2 ⟨fun _ _ => trivial, ?_⟩
    rw [show r.val = z from ez, ← eu]; exact hz.map hv.1 hv.2
  dot a b _ _ e := spec_mono (dot_spec W h a b e.le) fun r er => ⟨trivial, by
    rw [er, dot_getD _ _ (n := a.val.length) (by simp)]; simp only [rd_getD]⟩
  of _ planes count d v hv t := by
    obtain ⟨l, rfl, ll, e⟩ := vec_L (n := n) hv t
    exact spec_mono (Batch.Proof.dataL_spec (.L l)) fun r er => by rw [show r.val = l.val from er]; exact ⟨⟨fun _ _ => trivial, e.symm⟩, ll⟩
  wrap _ _ _ _ c := absurd rfl (c _)
  mix v w size count _ _ _ h8 hc hv := spec_mono (mix_spec h W v w size count h8 hc hv) fun r hr => ⟨fun _ _ => trivial, by
    refine rd_list (by simp [mixed_length, hr.1]) fun j => ?_
    rw [hr.2, mixed_getD _ _ _ (by simp; omega)]
    simp only [rd_getD, List.length_map]⟩

theorem pairs_law (W : Words64) (h : n ≤ 32) (x y sums : Slice lam.Lam) (b size : Usize) (h1 : 1 ≤ b.val) (h8 : b.val ≤ 8) (hl : x.val.length < 2 ^ 56)
    (hs : size.val = upto x.val.length b.val) (ls : sums.val.length = b.val * b.val) : lam.Lam.Insts.Seed_engineCheckBig.pairs x y b size sums ⦃ r =>
      Paired (fun _ => True) (elL n) sums.val r.val (x.val.map (elL n)) (y.val.map (elL n)) b.val size.val ⦄ := by
  have L := laws32 h
  unfold lam.Lam.Insts.Seed_engineCheckBig.pairs lam.Lam.Insts.Seed_engineCheckBig.pairs_loop
  refine spec_bind (narrow_spec h x) fun u hu => spec_bind (narrow_spec h y) fun v hv => ?_
  refine spec_bind (pairs_spec W L (root_L n) _ _ b h1 h8 (by simpa [hu.1] using hl)) fun all ha => ?_
  refine spec_bind (put_loop (elL n) (·.val) _ 0 (fun i => rd (elL n) sums.val i + rd (el32 n) all.val i) _ _ _ (by simp) (by simp) ?_ ?_) fun r hr =>
    spec_bind (wipe_polys L _) fun _ _ => spec_bind (wipe_polys L _) fun _ _ => spec_bind (wipe_polys L _) fun _ _ => (spec_ok _).2 ?_
  · intro i it it' t _ hi e lt ht
    have hi : i.val < sums.val.length := by simpa using hi
    simp only [lam.Lam.Insts.Seed_engineCheckBig.pairs_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_at t i (by omega)) fun a ea => spec_bind (Polys.Ring.vec_at all i (by omega)) fun p ep => spec_bind (of_spec h p) fun q eq => ?_
    refine spec_bind (plus32 h a q) fun z ez => spec_bind (slice_put t i z (by omega)) fun s es => (spec_ok _).2 ⟨_, z, rfl, by simpa using es, ?_⟩
    rw [ez, eq, ep.rd, ← ht _ (.inr (by simp)), ea.rd]
  · intro it it' t e
    simp only [lam.Lam.Insts.Seed_engineCheckBig.pairs_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  refine ⟨hr.1, fun _ _ => trivial, fun i hi j hj => ?_⟩
  have lt := Polys.Ring.cell_lt hi hj
  rw [rd_getD, rd_getD, hr.2, if_pos (by simp; omega), Nat.sub_zero, show rd (el32 n) all.val _ = _ from ha.2 i hi j hj, pairOf, cross_crs, getD_rd,
    getD_rd, deref_val, deref_val, hu.1, hs, show rd (ev _ _) u.val = _ from funext hu.2, show rd (ev _ _) v.val = _ from funext hv.2]

theorem levelsL (W : Words64) (m : ℕ) {n : ℕ} (h1 : 1 ≤ n) (h : n ≤ 32) : Levels (fieldL m n) lam.Lam.Insts.Seed_engineCheckBig where
  whole := wholeL W m h1 h
  pack := ⟨⟨_, rfl, by unfold lam.Lam.Insts.Seed_engineCheckBig.PACK; rfl⟩, by simp [fieldL], le_rfl⟩
  wrap _ := rfl
  read := ⟨fun v => Batch.Proof.dataL_spec (.L v), Batch.Proof.dataL_spec .None⟩
  pairs x y sums b size _ _ _ h1 h8 hl hs ls _ := pairs_law W h x y sums b size h1 h8 hl hs ls

end Refine.SeedEngineFirm.Slots
