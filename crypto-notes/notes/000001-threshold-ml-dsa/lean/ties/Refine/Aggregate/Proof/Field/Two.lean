import Refine.Aggregate.Proof.Field.MathEq
import Refine.Aggregate.Proof.Field.Small
import Refine.Aggregate.Proof.Field.Wide
import Rust.AggregateVerify.Funs.OuterEmbed
open Aggregate.Iop.Fields Refine.Aggregate.Math aggregate_verify.outer.embed aggregate_verify.subfield

namespace Refine.Aggregate.Field
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate.Math.Field aggregate_verify
open Aggregate.Iop.Fields (K E2 E4 word)
open Aggregate.Circuit (xK)

def LamOk (l : Lam) (ρ : E2) : Prop := ∀ i < 4, toE2 l.val[i]! = lam ρ (Y ^ i)

theorem two_pt_map {α : Type} {E : Type} [Field E] (f : α → E) (l : List α) (i : ℕ) (h : i < l.length) :
    Field.pt (l.map f) i = f l[i] := by
  rw [pt_lt (by simpa using h), List.getElem_map]

theorem two_idx_spec {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (h : i.val < n.val) :
    a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec a i (by simpa using h)) fun x hx => by rw [hx, s2_arr_at]

theorem two_arr4_val {α : Type} [Inhabited α] (a : Array α 4#usize) :
    a.val = [a.val[0]!, a.val[1]!, a.val[2]!, a.val[3]!] := by
  have h : a.val.length = 4 := by simp
  match hl : a.val, h with
  | [_, _, _, _], _ => rfl

theorem two_toE4_limbs (e : field.E 4#usize) :
    toE4 e = Field.e4 (toK e.val[0]!) (toK e.val[1]!) (toK e.val[2]!) (toK e.val[3]!) := rfl

theorem two_dotL2 {E : Type} [Field E] (a b c d : E) : dotL [a, b] [c, d] = a * c + b * d := by simp [dotL]
theorem two_dotL4 {E : Type} [Field E] (a b c d a' b' c' d' : E) :
    dotL [a, b, c, d] [a', b', c', d'] = a * a' + b * b' + c * c' + d * d' := by simp [dotL, add_assoc]

@[step] theorem two_dot_spec (a b : Slice S2) :
    dot a b ⦃ z => toE2 z = dotL (a.val.map toE2) (b.val.map toE2) ⦄ := by
  unfold dot dot_loop
  step as ⟨s, hs, hz⟩
  refine spec_bind (min_usize_spec _ _) fun n hn => ?_
  have hn : n.val = min a.val.length b.val.length := by simpa using hn
  refine spec_bind (range_loop _ n.val
    (fun i s => W2Ok s ∧ toW2 s = dotN i (Field.pt (a.val.map toE2)) (Field.pt (b.val.map toE2)))
    (fun s => W2Ok s ∧ toW2 s = dotN n.val (Field.pt (a.val.map toE2)) (Field.pt (b.val.map toE2)))
    _ _ rfl (by simp) ⟨hs, hz⟩ ?_ ?_) fun s h => ?_
  · rintro i it it' s hi eq ⟨h1, h2⟩
    unfold dot_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    refine spec_bind (Wide2_add_mul_spec s x y h1) fun s' h => (spec_ok _).2 ⟨s', rfl, h.1, ?_⟩
    rw [h.2, h2, dotN_succ, two_pt_map _ _ _ (by omega), two_pt_map _ _ _ (by omega), hx, hy]
  · rintro it s eq h
    unfold dot_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, h⟩
  · refine spec_mono (Wide2_reduce_spec s h.1) fun z hz => ?_
    rw [hz, h.2, dotL_eq, List.length_map, List.length_map, hn]

@[step] theorem two_dot_k_spec (a : Slice S2) (k : Slice U64) :
    dot_k a k ⦃ z => toE2 z = dotL (a.val.map toE2) (k.val.map fun x => algebraMap K E2 (toK x)) ⦄ := by
  unfold dot_k dot_k_loop
  step as ⟨s, hs, hz⟩
  refine spec_bind (min_usize_spec _ _) fun n hn => ?_
  have hn : n.val = min a.val.length k.val.length := by simpa using hn
  refine spec_bind (range_loop _ n.val
    (fun i s => W2Ok s ∧ toW2 s = dotN i (Field.pt (a.val.map toE2)) (Field.pt (k.val.map (fun x => algebraMap K E2 (toK x)))))
    (fun s => W2Ok s ∧ toW2 s = dotN n.val (Field.pt (a.val.map toE2)) (Field.pt (k.val.map (fun x => algebraMap K E2 (toK x)))))
    _ _ rfl (by simp) ⟨hs, hz⟩ ?_ ?_) fun s h => ?_
  · rintro i it it' s hi eq ⟨h1, h2⟩
    unfold dot_k_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    refine spec_bind (Wide2_add_mul_k_spec s x y h1) fun s' h => (spec_ok _).2 ⟨s', rfl, h.1, ?_⟩
    rw [h.2, h2, dotN_succ, two_pt_map _ _ _ (by omega), two_pt_map _ _ _ (by omega), hx, hy]
  · rintro it s eq h
    unfold dot_k_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, h⟩
  · refine spec_mono (Wide2_reduce_spec s h.1) fun z hz => ?_
    rw [hz, h.2, dotL_eq, List.length_map, List.length_map, hn]

@[step] theorem two_iota_spec (z : S2) :
    outer.embed.iota z ⦃ e => toE4 e = Fields.iota (toE2 z) ⦄ := by
  unfold outer.embed.iota
  refine spec_bind (two_idx_spec z _ (by simp)) fun x hx => spec_bind (E_from_k_spec x) fun e he => ?_
  refine spec_bind (two_idx_spec z _ (by simp)) fun y hy => ?_
  refine spec_bind (E_mul_k_spec _ y) fun e1 he1 => spec_mono (E_add_spec e e1) fun r hr => ?_
  have hU : toE4 outer.embed.U =
      of4 0x8e599c5a232d87bc 0x2adec2f6fb57d3df 0xaab608238858a420 0xc034656ab987bbf2 := by
    unfold outer.embed.U; rfl
  rw [hr, he, he1, hU, toE2_limbs, iota_e2, hx, hy]; rfl

@[step] theorem two_parts_spec (e : field.E 4#usize) :
    outer.embed.parts e ⦃ p => toE2 p.val[0]! = Fields.p0 (toE4 e) ∧ toE2 p.val[1]! = Fields.p1 (toE4 e) ⦄ := by
  unfold outer.embed.parts
  have hP0 : P0.val.map toE2 =
      [of2 0xc5c2c5b07b6f896c 0xc034656ab987bbf2, of2 0x39f6a163d13b42e7 0x4034656ab987bbfe] := by
    unfold P0; rfl
  have hP1 : P1.val.map toE2 =
      [of2 0x18ef95c0b8a653e4 0x800000000000000d, of2 0x5d459aa5b0c6ad77 0x4034656ab987bbff] := by
    unfold P1; rfl
  have hi : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFromUsizeSlice U64)) e
      { start := 2#usize } ⦃ s => s.val = [e.val[2]!, e.val[3]!] ⦄ := by
    clear hP0 hP1
    step as ⟨s1, hs1⟩
    rw [hs1, Array.val_to_slice, two_arr4_val e]; rfl
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (two_idx_spec e _ (by simp)) fun x hx => spec_bind hi fun s1 hs1 => ?_
  refine spec_bind (two_dot_k_spec _ _) fun s2 hs2 => spec_bind (S2_add_spec _ _) fun s3 hs3 => ?_
  refine spec_bind (two_idx_spec e _ (by simp)) fun y hy => spec_bind hi fun s5 hs5 => ?_
  refine spec_bind (two_dot_k_spec _ _) fun s6 hs6 => spec_bind (S2_add_spec _ _) fun s7 hs7 => (spec_ok _).2 ?_
  rw [Array.val_to_slice, hs1, hP0] at hs2
  rw [Array.val_to_slice, hs5, hP1] at hs6
  simp only [List.map_cons, List.map_nil, two_dotL2] at hs2 hs6
  have hk : ∀ w : U64, toE2 (Array.make 2#usize [w, 0#u64]) = algebraMap K E2 (toK w) := fun w => of2_k w.val
  refine ⟨?_, ?_⟩
  · show toE2 s3 = _
    rw [hs3, hs2, hk, two_toE4_limbs, p0_e4, hx]; rfl
  · show toE2 s7 = _
    rw [hs7, hs6, hk, two_toE4_limbs, p1_e4, hy]; rfl

@[step] theorem Lam_new_spec (rho : S2) :
    Lam.new rho ⦃ l => LamOk l (toE2 rho) ⦄ := by
  unfold Lam.new Lam.new_loop
  refine spec_bind (range_loop _ 4 (fun i (v : Array S2 4#usize) =>
    ∀ j < i, toE2 v.val[j]! = lam (toE2 rho) (Y ^ j)) (fun l => LamOk l (toE2 rho)) _ _ rfl (by simp)
    (fun j hj => absurd hj (Nat.not_lt_zero _)) ?_ ?_) fun l hl => (spec_ok _).2 hl
  · rintro i it it' v hi eq h
    unfold Lam.new_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    refine spec_bind (E_basis_spec i hi) fun e he => spec_bind (two_parts_spec e) fun a ha => ?_
    refine spec_bind (two_idx_spec a _ (by simp)) fun p0 hp0 => spec_bind (two_idx_spec a _ (by simp)) fun p1 hp1 => ?_
    refine spec_bind (S2_mul_spec _ _) fun s hs => spec_bind (S2_add_spec _ _) fun s1 hs1 => ?_
    refine spec_bind (Array.update_spec v i s1 (by simpa using hi)) fun v' hv => (spec_ok _).2 ⟨v', rfl, fun j hj => ?_⟩
    have hl : i.val < v.val.length := by simpa using hi
    rw [hv, Array.set_val_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [← h j hj]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Nat.ne_of_gt hj)]
    · have : (v.val.set i.val s1)[i.val]! = s1 := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl]; rfl
      rw [this, hs1, hs, hp0, hp1, lam, ← he, ← ha.1, ← ha.2]; rfl
  · rintro it v eq h
    unfold Lam.new_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, h⟩

@[step] theorem Lam_of_spec (l : Lam) (e : field.E 4#usize) :
    Lam.of l e ⦃ z => ∀ ρ, LamOk l ρ → toE2 z = lam ρ (toE4 e) ⦄ := by
  unfold Lam.of
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (two_dot_k_spec _ _) fun z hz ρ h => ?_
  rw [Array.val_to_slice, Array.val_to_slice, two_arr4_val l, two_arr4_val e] at hz
  simp only [List.map_cons, List.map_nil, two_dotL4] at hz
  rw [hz, two_toE4_limbs, lam_e4, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

@[step] theorem two_squared_spec (v : U64) (n : Usize) :
    squared v n ⦃ r => toK r = toK v ^ 2 ^ n.val ⦄ := by
  unfold squared squared_loop
  refine range_loop _ n.val (fun i r => toK r = toK v ^ 2 ^ i) _ _ _ rfl (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi eq h
    unfold squared_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    refine spec_bind (kmul_spec s s) fun s' h' => (spec_ok _).2 ⟨s', rfl, ?_⟩
    rw [h', h, pow_two_pow_succ]
  · rintro it s eq h
    unfold squared_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, h⟩

theorem two_inverse_loop_spec (norm : U64) :
    inverse_loop norm norm 1#usize ⦃ r => toK r = toK norm ^ (2 ^ 63 - 1) ⦄ := by
  unfold inverse_loop
  refine loop.spec_decr_nat (fun x => 63 - x.2.val)
    (fun x => x.2.val ∈ [1, 3, 7, 15, 31, 63] ∧ toK x.1 = toK norm ^ (2 ^ x.2.val - 1)) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro ⟨r, n⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold inverse_loop.body
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  split
  · have hn : n.val < 63 := by scalar_tac
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨m, hm⟩
    step as ⟨m1, hm1⟩
    refine ⟨?_, ?_, by omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    · rw [hd, hc, hb, ha, hm1, hm]
      exact chain_odd _ _ _ h2
  · have hn : n.val = 63 := by scalar_tac
    exact (spec_ok _).2 (hn ▸ h2)

@[step] theorem two_inverse_spec (z : S2) :
    inverse z ⦃ r => toE2 r = (toE2 z)⁻¹ ⦄ := by
  unfold inverse
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨xy, hxy⟩
  step as ⟨c, hc⟩
  step as ⟨y', hy'⟩
  rw [s2_arr_at] at hx hy hy'
  have hcj : toE2 (Array.make 2#usize [c, y']) =
      Field.e2 (word z.val[0]!.val + xK * word z.val[1]!.val) (word z.val[1]!.val) := by
    have : c = x ^^^ xy := UScalar.eq_of_val_eq hc
    show Field.e2 (toK c) (toK y') = _
    rw [this, toK_xor, hxy, hx, hy, hy']; rfl
  refine spec_bind (S2_mul_spec _ _) fun s hs => ?_
  refine spec_bind (two_idx_spec s _ (by simp)) fun nm hnm => ?_
  refine spec_bind (two_inverse_loop_spec nm) fun r hr => spec_bind (kmul_spec r r) fun q hq => ?_
  refine spec_mono (S2_mul_k_spec _ q) fun o ho => ?_
  have hN : toK nm = limb2 (toE2 s) 0 := by rw [hnm]; exact (limb2_of2 _ _).1.symm
  rw [ho, hq, K_inv _ _ hr, hN, hs, hcj, toE2_limbs, e2_inverse]

@[step] theorem two_eq_spec (a b : Slice S2) :
    outer.embed.eq a b ⦃ z => toE2 z = eqPt (min a.length b.length) (pt2 a.val) (pt2 b.val) ⦄ := by
  unfold outer.embed.eq eq_loop
  refine spec_bind (min_usize_spec _ _) fun n hn => ?_
  have hn : n.val = min a.val.length b.val.length := by simpa using hn
  refine range_loop _ n.val (fun i s => toE2 s = eqPt i (pt2 a.val) (pt2 b.val)) _ _ _ rfl (by simp) toE2_ONE ?_ ?_
  · rintro i it it' s hi eq h
    unfold eq_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨x1, hx1⟩
    step as ⟨y, hy⟩
    step as ⟨y1, hy1⟩
    refine spec_bind (S2_mul_spec s y1) fun s' h' => (spec_ok _).2 ⟨s', rfl, ?_⟩
    have ha : pt2 a.val i.val = toE2 x := by rw [hx]; exact two_pt_map toE2 _ _ (by omega)
    have hb : pt2 b.val i.val = toE2 y := by rw [hy]; exact two_pt_map toE2 _ _ (by omega)
    rw [h', h, eqPt_succ, hy1, hx1, toE2_ONE, ha, hb]
  · rintro it s eq h
    unfold eq_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, by rw [h, hn]⟩

theorem two_eq_table_inner (p : ℕ → E2) (k : ℕ) (hk : k ≤ 30) (x : S2) (hx : toE2 x = p k)
    (t : alloc.vec.Vec S2) (ht : t.val.map toE2 = tabState (2 ^ k + 0) 1 p k 0) :
    eq_table_loop0_loop0 { start := 0#usize, «end» := t.len } t x ⦃ t' =>
      t'.val.map toE2 = tabState (2 ^ (k + 1) + 0) 1 p (k + 1) 0 ⦄ := by
  have hl : t.len.val = 2 ^ k := by simpa [length_tabState] using congrArg List.length ht
  have hb : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hk
  unfold eq_table_loop0_loop0
  refine range_loop _ (2 ^ k) (fun i (t : alloc.vec.Vec S2) =>
    t.val.map toE2 = tabState (2 ^ k + i) 1 p k i) _ _ _ hl (by simp) ht ?_ ?_
  · rintro i it it' u hi eq h
    have hu : u.val.length = 2 ^ k + i.val := by simpa [length_tabState] using congrArg List.length h
    unfold eq_table_loop0_loop0.body
    dsimp only; rw [eq]
    simp only [bind_tc_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    have hi' : i.val < u.length := by show i.val < u.val.length; omega
    have hat : toE2 u.val[i.val] = tabAt 1 p k i.val i.val := by
      rw [← two_pt_map toE2 _ _ hi', h, pt_tabState _ _ _ _ (by omega)]
    refine spec_bind (alloc.vec.Vec.index_usize_spec u i hi') fun s hs => spec_bind (S2_mul_spec s x) fun hg hh => ?_
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec u i hi') ?_
    rintro ⟨s1, back⟩ ⟨hs1, rfl⟩
    refine spec_bind (S2_add_assign_spec s1 hg) fun s2 hs2 => ?_
    have hm : 2 ^ 31 ≤ Usize.max := by scalar_tac
    refine spec_bind (alloc.vec.Vec.push_spec _ hg (by simp only [alloc.vec.Vec.set_val_eq, List.length_set]; omega))
      fun u' hu' => (spec_ok _).2 ⟨u', rfl, ?_⟩
    rw [hu', alloc.vec.Vec.set_val_eq, List.map_append, List.map_set, h, List.map_singleton, hs2, hh, hs1, hs, hat, hx,
      push_step _ _ hi]
  · rintro it u eq h
    unfold eq_table_loop0_loop0.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨u, rfl, by rw [h, push_end]⟩

@[step] theorem two_eq_table_spec (r : Slice S2) (h : r.length ≤ 31) :
    eq_table r ⦃ v => v.val.map toE2 = eqTab 1 r.length (pt2 r.val) ⦄ := by
  unfold eq_table eq_table_loop0
  have hr : r.val.length ≤ 31 := h
  refine spec_bind (UScalar.ShiftLeft_spec 1#usize r.len _ ?_ rfl) fun c _ => ?_
  · have := System.Platform.numBits_eq
    simp only [UScalarTy.numBits, Slice.len_val, Slice.length]; omega
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)) fun t1 ht1 => ?_
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
  refine loop.spec_decr_nat (fun x => r.val.length - x.1.i)
    (fun x => x.1.slice = r ∧ x.1.i ≤ r.val.length ∧
      x.2.val.map toE2 = tabState (2 ^ x.1.i + 0) 1 (pt2 r.val) x.1.i 0) _ _ _ ?_ ⟨rfl, Nat.zero_le _, ?_⟩
  · rintro ⟨it, t⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold eq_table_loop0.body
    by_cases hi : it.i < r.val.length
    · rw [iter_next_some it (by rw [h1]; exact hi)]; simp only [bind_tc_ok]
      have hx : toE2 it.slice.val[it.i]! = pt2 r.val it.i := by
        rw [h1, getElem!_pos r.val it.i hi]; exact (two_pt_map toE2 _ _ hi).symm
      refine spec_bind (two_eq_table_inner _ it.i (by omega) _ hx t h3) fun t' ht' => (spec_ok _).2 ?_
      exact ⟨⟨h1, hi, ht'⟩, by dsimp only; omega⟩
    · rw [iter_next_none it (by rw [h1]; omega)]; simp only [bind_tc_ok]
      have : it.i = r.val.length := by omega
      exact (spec_ok _).2 (by rw [this] at h3; exact h3.trans (tabState_done _ _ _))
  · show t1.val.map toE2 = tabState (2 ^ 0 + 0) 1 (pt2 r.val) 0 0
    rw [push_start, ht1]; simp [alloc.vec.Vec.with_capacity]

end Refine.Aggregate.Field

namespace Aggregate.Reader
export Refine.Aggregate.Field (LamOk two_dot_spec two_dot_k_spec two_iota_spec two_parts_spec Lam_new_spec Lam_of_spec two_inverse_spec two_eq_spec two_eq_table_spec)
end Aggregate.Reader
