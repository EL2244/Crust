import Refine.SeedEngine.Proof.Fq.Base
import Refine.SeedEngine.Proof.Fq.Residues
import Refine.SeedEngine.Proof.Hash
/-! # Sums, differences, multiples, nodes and draws in F -/
noncomputable section
namespace Refine.SeedEngine.Proof.Residue
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset
open Refine.Mldsa (Gives read)

theorem _root_.Refine.SeedEngine.Proof.isF_zero : IsF fq.F.ZERO 0 := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [zero_val] at hx; rw [List.eq_of_mem_replicate hx]; decide
  · rw [elF_eq]; refine sum_eq_zero fun i hi => ?_
    rw [zero_val, replicate_zero rfl, Nat.cast_zero, zero_mul]
@[step] theorem _root_.Refine.SeedEngine.Proof.plusF_spec
    (a b : fq.F) (ha : Red a.val) (hb : Red b.val) : fq.F.plus a b ⦃ r => IsF r (elF a + elF b) ⦄ := by
  unfold fq.F.plus fq.F.plus_loop
  refine spec_bind (fill_with _ (fun x => (a, b, x)) id (fun i v => IsQ v (res a.val[i]! + res b.val[i]!)) 0 _ _
    (by simp [degree_val]) ?_ ?_) ?_
  · intro i it it' x hi e
    rw [degree_val] at hi
    simp only [fq.F.plus_loop.body, e, bind_tc_ok]
    refine spec_bind (at_spec a i hi) fun u eu => spec_bind (at_spec b i hi) fun v ev => ?_
    subst eu ev
    refine spec_bind (addQ_spec _ _ (isQ_self (red_get ha _)) (isQ_self (red_get hb _))) fun w hw => ?_
    step as ⟨y, ey⟩
    exact ⟨i, w, by simp, hw, by rw [ey]⟩
  · intro it it' x e
    simp [fq.F.plus_loop.body, e]
  · rintro _ ⟨x, rfl, h, -⟩
    refine (spec_ok _).2 (isF_filled h ?_)
    simp only [elF_eq, inF_add, inF_res]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
@[step] theorem _root_.Refine.SeedEngine.Proof.minusF_spec
    (a b : fq.F) (ha : Red a.val) (hb : Red b.val) : fq.F.minus a b ⦃ r => IsF r (elF a - elF b) ⦄ := by
  unfold fq.F.minus fq.F.minus_loop
  refine spec_bind (fill_with _ (fun x => (a, b, x)) id (fun i v => IsQ v (res a.val[i]! - res b.val[i]!)) 0 _ _
    (by simp [degree_val]) ?_ ?_) ?_
  · intro i it it' x hi e
    rw [degree_val] at hi
    simp only [fq.F.minus_loop.body, e, bind_tc_ok]
    refine spec_bind (at_spec a i hi) fun u eu => spec_bind (at_spec b i hi) fun v ev => ?_
    subst eu ev
    refine spec_bind (subQ_spec _ _ (isQ_self (red_get ha _)) (isQ_self (red_get hb _))) fun w hw => ?_
    step as ⟨y, ey⟩
    exact ⟨i, w, by simp, hw, by rw [ey]⟩
  · intro it it' x e
    simp [fq.F.minus_loop.body, e]
  · rintro _ ⟨x, rfl, h, -⟩
    refine (spec_ok _).2 (isF_filled h ?_)
    simp only [elF_eq, inF_sub, inF_res]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
@[step] theorem _root_.Refine.SeedEngine.Proof.scaleF_spec (a : fq.F) (c : U32) (ha : Red a.val) (hc : c.val < q) :
    fq.F.scale a c ⦃ r => IsF r (elF a * inF (res c)) ⦄ := by
  unfold fq.F.scale fq.F.scale_loop
  refine spec_bind (fill_with _ (fun x => (a, x)) id (fun i v => IsQ v (res a.val[i]! * res c)) 0 _ _
    (by simp [degree_val]) ?_ ?_) ?_
  · intro i it it' x hi e
    rw [degree_val] at hi
    simp only [fq.F.scale_loop.body, e, bind_tc_ok]
    refine spec_bind (at_spec a i hi) fun u eu => ?_
    subst eu
    refine spec_bind (mulQ_spec _ _ (isQ_self (red_get ha _)) (isQ_self hc)) fun w hw => ?_
    step as ⟨y, ey⟩
    exact ⟨i, w, by simp, hw, by rw [ey]⟩
  · intro it it' x e
    simp [fq.F.scale_loop.body, e]
  · rintro _ ⟨x, rfl, h, -⟩
    refine (spec_ok _).2 (isF_filled h ?_)
    simp only [elF_eq, inF_mul, inF_res]
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
@[step] theorem _root_.Refine.SeedEngine.Proof.embedF_spec
    (c : U32) (hc : c.val < q) : fq.F.embed c ⦃ r => IsF r (inF (res c)) ⦄ := by
  unfold fq.F.embed
  step as ⟨y, ey⟩
  have e : y.val = c :: List.replicate 10 0#u32 := by rw [ey, Array.set_val_eq, zero_val]; rfl
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [e] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hc
    · rw [List.eq_of_mem_replicate hx]; decide
  · rw [elF_eq, sum_range_succ', e, inF_res, sum_eq_zero fun i hi => ?_]
    · simp
    · rw [List.getElem!_cons_succ, replicate_zero rfl, Nat.cast_zero, zero_mul]
theorem eqF_spec (a b : fq.F) : fq.F.Insts.CoreCmpPartialEqF.eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold fq.F.Insts.CoreCmpPartialEqF.eq
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32 a.to_slice b.to_slice
    fun x y => by simp)
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a b = ok r := by
    rw [← e]; simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  rw [e', spec_ok, h, this]
theorem meets_F (z : F) : Meets nodeF z ↔ ∃ m < 15, z = (m : ℕ) := by
  let _ := isField_F.toField
  simp only [Meets, nodeF, isUnit_iff_ne_zero, not_not, sub_eq_zero]
@[step] theorem _root_.Refine.SeedEngine.Proof.is_nodeF_spec
    (a : fq.F) (ha : Red a.val) : fq.F.is_node a ⦃ r => (r = true ↔ Meets nodeF (elF a)) ⦄ := by
  unfold fq.F.is_node
  have key : ∀ m < 15, elF a = (m : ℕ) → (a.val[0]!).val = m := fun m hm e => by
    have r : ∀ x ∈ nats a.val, x < q := fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ha y hy
    have := fOf_inj (b := m :: List.replicate 10 0) (by simp) (by simp) r
      (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · show _ < 8380417; omega
        · rw [List.eq_of_mem_replicate hx]; decide) (e.trans (by simp [fOf]))
    rw [← nats_get, this]; rfl
  refine spec_bind (at_spec a 0#usize (by simp)) fun u eu => ?_
  have eu : u = a.val[0]! := by simpa using eu
  rw [meets_F]
  split <;> rename_i c
  · have c : u.val < 15 := c
    refine spec_bind (at_spec a 0#usize (by simp)) fun v ev => ?_
    have ev : v = u := by rw [eu]; simpa using ev
    subst ev
    refine spec_bind (embedF_spec v (by show _ < 8380417; omega)) fun f hf => spec_mono (eqF_spec a f) fun r hr => ?_
    rw [hr]
    refine ⟨fun e => ⟨v.val, c, by rw [e, hf.2, inF_res]⟩, fun ⟨m, hm, e⟩ => faithful.2.1 _ _ ha hf.1 ?_⟩
    rw [hf.2, inF_res, e, eu, key m hm e]
  · refine (spec_ok _).2 ⟨fun h => absurd h (by simp), fun ⟨m, hm, e⟩ => absurd ?_ c⟩
    show u.val < 15
    rw [eu, key m hm e]; exact hm
theorem _root_.Refine.SeedEngine.Proof.drawF_spec
    {t i l j} (st : mldsa.keccak.Stream) (h : Gives st t i) (e : manyBelowQ t 11 i = some (l, j)) :
    fq.F.draw st ⦃ r st' => nats r.val = l ∧ Gives st' t j ⦄ := by
  unfold fq.F.draw
  simp only [Array.to_slice_mut, lift, bind_tc_ok]
  refine spec_bind (residues_spec st fq.F.ZERO.to_slice h (l := l) (j := j) (by simpa using e)) ?_
  rintro ⟨s, o⟩ ⟨h1, h2⟩
  have hl : o.val.length = 11 := by rw [← nats_length, h1, (manyBelowQ_facts e).1]
  refine (spec_ok _).2 ⟨?_, h2⟩
  rw [Array.from_slice_val _ _ hl, h1]

end Refine.SeedEngine.Proof.Residue
