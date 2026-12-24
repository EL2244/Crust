import Refine.GlazeLasting.Proof.Check.Lanes
/-! # The product with beta -/
noncomputable section
namespace Refine.GlazeLasting.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset

@[simp] theorem timesX_length (v : List ZQ) : (timesX v).length = v.length := by simp [timesX]
@[simp] theorem powers_length (v : List ZQ) (m) : (timesX^[m] v).length = v.length := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', timesX_length, ih]
/-- Column m holds beta X^m. -/
def PowersAre (p : List (alloc.vec.Vec zq.Zq)) (beta : List ZQ) : Prop :=
  p.length = beta.length ∧ ∀ m < beta.length, AreZ p[m]!.val (timesX^[m] beta)
theorem zclone (x) : zq.Zq.Insts.CoreCloneClone.clone x = ok x := by simp [zq.Zq.Insts.CoreCloneClone.clone]

theorem set_z {v : alloc.vec.Vec zq.Zq} {u z a} (h : AreZ v.val u) (hz : IsZ z a) (i : Usize) : AreZ (v.set i z).val (u.set i.val a) := by
  rw [alloc.vec.Vec.set_val_eq]; exact h.set hz _

variable [Arith.Laws]
theorem powers_spec (b : Slice zq.Zq) {beta} (h : AreZ b.val beta) (two : 2 ≤ beta.length) : check.powers b ⦃ r => PowersAre r.val beta ⦄ := by
  have hl := h.length
  unfold check.powers check.powers_loop
  simp only [to_vec_of zq.Zq.Insts.CoreCloneClone zclone, lift, bind_tc_ok]
  refine index_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec zq.Zq)) => 1 ≤ k ∧ r.val.length = k ∧ ∀ m < k, AreZ r.val[m]!.val (timesX^[m] beta)) _ _ _ _ (by simp; omega)
    ⟨le_rfl, by simp [alloc.slice.Slice.into_vec], fun m hm => ?_⟩ ?_ ?_
  · obtain rfl : m = 0 := by simpa using hm
    simpa [alloc.slice.Slice.into_vec] using h
  · rintro i it it' y hi e ⟨h0, h1, h2⟩
    have hi' : i.val < beta.length := by simpa [hl] using hi
    simp only [check.powers_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨j, hj⟩
    have t := h2 j.val (by omega)
    rw [getElem!_pos y.val _ (by omega)] at t
    have lt := t.length
    rw [powers_length] at lt
    simp only [vec_at' y j (by omega), bind_tc_ok]
    step as ⟨k, hk⟩
    have ek : k.val = beta.length - 1 := by simpa [hl] using hk
    simp only [vec_at' y.val[j.val] k (by omega), bind_tc_ok]
    refine spec_bind (alloc.vec.from_elem_spec _ _ _ (zclone _)) fun nx hn => ?_
    have ln : nx.val.length = beta.length := by simp [hn.1, hl]
    step as ⟨s, back, hs, hs', hb⟩
    step as ⟨j', hj'⟩
    obtain rfl : j' = j := by scalar_tac
    simp only [vec_at' y j' (by omega), bind_tc_ok]
    step as ⟨k', hk'⟩
    obtain rfl : k' = k := by scalar_tac
    step as ⟨s1, hs1, hs1'⟩
    step as ⟨s2, hs2⟩
    step as ⟨z, hz⟩
    refine spec_bind (Arith.Laws.mul (t.get (by omega)) hz) fun z1 hz1 => ?_
    have a0 : AreZ (back s2).val (0 :: (timesX^[j'.val] beta).take (beta.length - 1)) := by
      have : (back s2).val = zq.Zq.ZERO :: y.val[j'.val].val.take (beta.length - 1) := by
        rw [hb, hs2, hs1, hn.1, List.slice_zero_j, ek, Slice.len_val, Slice.length, hl]
        obtain ⟨n, en⟩ : ∃ n, beta.length = n + 1 := ⟨beta.length - 1, by omega⟩
        simp [List.setSlice!, en, List.replicate_succ, lt]
      rw [this]; exact .cons isZ_zero (t.take _)
    have l0 : (back s2).val.length = beta.length := by rw [a0.length]; simp; omega
    simp only [vec_mut' (back s2) 0#usize (by simp; omega), bind_tc_ok, uncurry_apply_pair]
    have a1 := set_z a0 hz1 0#usize
    have l1 : (1#usize).val < ((back s2).set 0#usize z1).val.length := by simp; omega
    simp only [vec_mut' _ _ l1, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Arith.Laws.add_assign (a1.get l1) (t.get (by omega))) fun z3 hz3 => ?_
    have a2 := set_z a1 hz3 1#usize
    step as ⟨o, ho⟩
    refine ⟨_, rfl, by omega, by simp [ho, h1], fun m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with c | rfl
    · rw [ho, getElem!_pos _ m (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos y.val m (by omega)]; exact h2 m c
    · rw [ho, getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega), List.getElem_singleton,
        show i.val = j'.val + 1 by omega, Function.iterate_succ_apply']
      refine AreZ.congr a2 ?_
      have lu := powers_length beta j'.val
      rw [ek, ← lu]
      generalize timesX^[j'.val] beta = u at lu ⊢
      refine List.ext_getElem (by simp; omega) fun n h1 h2 => ?_
      have hn : n < u.length := by simpa using h2
      obtain _ | _ | n := n
      · simp [timesX, mul_comm]
      · simp [timesX, List.getElem?_take, show 0 < u.length - 1 by omega, show 0 < u.length by omega]
      · simp [timesX, show n + 1 < u.length by omega]
  · rintro it it' y e ⟨-, h1, h2⟩
    simp only [check.powers_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    simp only [Slice.len_val, Slice.length, hl] at h1 h2
    exact ⟨_, rfl, h1, h2⟩

theorem joined_spec (p : Slice (alloc.vec.Vec zq.Zq)) {beta} (hp : PowersAre p.val beta) (b : Slice zq.Zq) {both} (hb : AreZ b.val both)
    (hl : both.length = 2 * beta.length) (l : Usize) (lt : l.val < beta.length) : check.joined p b l ⦃ r => IsZ r (joined beta both l.val) ⦄ := by
  have := hb.length
  have := hp.1
  unfold check.joined check.joined_loop joined
  simp only [slice_at b l (by omega), bind_tc_ok]
  refine index_loop _ (fun k r => IsZ r (both[l.val]! + ∑ m ∈ range k, (timesX^[m] beta)[l.val]! * both[beta.length + m]!)) _ _ _ _ (by simp)
    (by simpa using hb.get (by omega)) ?_ ?_
  · rintro i it it' y hi e h
    have hi' : i.val < beta.length := by simpa [hp.1] using hi
    have hp' : i.val < p.val.length := by omega
    have t := hp.2 i.val hi'
    rw [getElem!_pos p.val _ (by omega)] at t
    have := t.length
    rw [powers_length] at this
    simp only [check.joined_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at p i hp']
    simp only [vec_at p.val[i.val] l (by omega), bind_tc_ok]
    step as ⟨j, hj⟩
    have ej : j.val = beta.length + i.val := by simpa [hp.1] using hj
    simp only [slice_at b j (by omega), bind_tc_ok]
    refine spec_bind (Arith.Laws.mul (t.get (by omega)) (hb.get (by omega))) fun z hz => spec_bind (Arith.Laws.add_assign h hz) fun o ho => ?_
    exact (spec_ok _).2 ⟨_, rfl, ho.congr (by rw [sum_range_succ, ej, add_assoc])⟩
  · rintro it it' y e h
    simp only [check.joined_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [hp.1] using h⟩
end Refine.GlazeLasting.Check
