import Refine.SeedEngine.Proof.Link.Base
/-! # The exponents that the second coin gives -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
open Groups (get_set get_at)
open Refine.Mldsa (Gives read)
open ControlFlow

theorem draw_whole {T : Tape} {j : ℕ} (st : mldsa.keccak.Stream) (h : Gives st T (32 * j)) :
    k.K.draw st ⦃ r st' => wide r.val = wholeAt T j ∧ Gives st' T (32 * (j + 1)) ⦄ := by
  refine spec_mono (drawK_spec st h) ?_
  rintro ⟨r, st'⟩ ⟨h1, h2⟩
  refine ⟨digits_gen_inj (wide_four r) ?_ h1, h2⟩
  have := number_lt (read T (32 * j) 32)
  rwa [show (read T (32 * j) 32).length = 32 by simp [Refine.Mldsa.read], show (256 : ℕ) ^ 32 = 2 ^ 256 by norm_num] at this

theorem is_top (a : Array U64 4#usize) : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a (Array.repeat 4#usize core.num.U64.MAX)
    ⦃ b => (b = true ↔ wide a.val = 2 ^ 256 - 1) ⦄ := by
  have e : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a (Array.repeat 4#usize core.num.U64.MAX) =
      k.K.Insts.CoreCmpPartialEqK.eq a (Array.repeat 4#usize core.num.U64.MAX) := by simp [k.K.Insts.CoreCmpPartialEqK.eq]
  have top : wide (Array.repeat 4#usize core.num.U64.MAX).val = 2 ^ 256 - 1 := by decide +kernel
  rw [e]
  refine spec_mono (eqK_spec _ _) fun b hb => hb.trans ?_
  rw [elK_inj.eq_iff, ← top]
  exact ⟨fun h => by rw [h], fun h => Aeneas.Std.Array.ext _ _ (wide_inj (by simp) h)⟩

theorem redraw {T : Tape} {n t j : ℕ} (hn : t < Nat.count (Taken T) n) (st : mldsa.keccak.Stream) (x : Array U64 4#usize)
    (h : Gives st T (32 * (j + 1))) (hx : wide x.val = wholeAt T j) (hj : Nat.count (Taken T) j = t) :
    link.State.expand_loop1_loop0_loop0 st x ⦃ st' y => ∃ i, Gives st' T (32 * (i + 1)) ∧ wide y.val = wholeAt T (Nat.nth (Taken T) t) ∧
      Nat.count (Taken T) (i + 1) = t + 1 ⦄ := by
  unfold link.State.expand_loop1_loop0_loop0
  refine ghost_loop _ (fun m (s : mldsa.keccak.Stream × Array U64 4#usize) => ∃ i, m = n - i ∧ Gives s.1 T (32 * (i + 1)) ∧
    wide s.2.val = wholeAt T i ∧ Nat.count (Taken T) i = t) _ ?_ _ _ ⟨j, rfl, h, hx, hj⟩
  rintro _ ⟨s, y⟩ ⟨i, rfl, h1, h2, h3⟩
  dsimp only at h1 h2
  have hi : i < n := by
    by_contra c
    have := Nat.count_monotone (Taken T) (show n ≤ i by omega)
    omega
  simp only [link.State.expand_loop1_loop0_loop0.body]
  step with is_top as ⟨b, hb⟩
  split
  · rename_i c
    have bad : ¬ Taken T i := fun g => g (h2 ▸ hb.1 c)
    step with draw_whole s h1 as ⟨z, s', z1, z2⟩
    exact .inl ⟨_, n - (i + 1), rfl, by omega, i + 1, rfl, z2, z1, by rw [Nat.count_succ, if_neg bad, h3, Nat.add_zero]⟩
  · rename_i c
    have good : Taken T i := fun g => c (hb.2 (h2.trans g))
    refine (spec_ok _).2 (.inr ⟨_, rfl, i, h1, ?_, by rw [Nat.count_succ, if_pos good, h3]⟩)
    rw [← h3, Nat.nth_count good]; exact h2

theorem pushed_els {v w : List k.K} {x : k.K} {t : ℕ} {f : ℕ → K} (h : elsK v = (List.range t).map f) (e : w = v ++ [x]) (hx : elK x = f t) :
    elsK w = (List.range (t + 1)).map f := by
  rw [e, List.range_succ, List.map_append, ← h]; simp [elsK, hx]

theorem chis_spec {T : Tape} {n j : ℕ} (st : mldsa.keccak.Stream) (m top : Usize) (hm : m.val ≤ 1) (ht : top.val = sumCount m.val)
    (hn : 9 * m.val + sumCount m.val ≤ Nat.count (Taken T) n) (h : Gives st T (32 * j)) (hj : Nat.count (Taken T) j = 9 * m.val) :
    link.State.expand_loop1_loop0 ⟨0#usize, top⟩ st m (alloc.vec.Vec.new k.K) (alloc.vec.Vec.new k.K) (alloc.vec.Vec.new k.K)
      ⦃ st' bases inv scaled => (∃ j, Gives st' T (32 * j) ∧ Nat.count (Taken T) j = 9 * m.val + sumCount m.val) ∧
        elsK bases.val = (List.range (sumCount m.val)).map (fun t => gen ^ (chi T (9 * m.val + t)).val) ∧
        elsK inv.val = (List.range (sumCount m.val)).map (fun t => gen ^ (-chi T (9 * m.val + t)).val) ∧
        elsK scaled.val = (List.range (sumCount m.val)).map fun t => (gen ^ (-chi T (9 * m.val + t)).val) ^ modValue m.val ⦄ := by
  have sz := sizes hm
  unfold link.State.expand_loop1_loop0
  refine index_loop _ (fun t (s : mldsa.keccak.Stream × alloc.vec.Vec k.K × alloc.vec.Vec k.K × alloc.vec.Vec k.K) =>
    (∃ j, Gives s.1 T (32 * j) ∧ Nat.count (Taken T) j = 9 * m.val + t) ∧
      elsK s.2.1.val = (List.range t).map (fun t => gen ^ (chi T (9 * m.val + t)).val) ∧
      elsK s.2.2.1.val = (List.range t).map (fun t => gen ^ (-chi T (9 * m.val + t)).val) ∧
      elsK s.2.2.2.val = (List.range t).map fun t => (gen ^ (-chi T (9 * m.val + t)).val) ^ modValue m.val) _ _ _ _ (by simp)
    ⟨⟨j, h, hj⟩, rfl, rfl, rfl⟩ ?_ ?_
  · rintro t it it' ⟨s, a, b, c⟩ hlt e ⟨⟨j, g1, g2⟩, h1, h2, h3⟩
    dsimp only at g1 h1 h2 h3
    have la := (elK_of_elsK h1).1
    have lb := (elK_of_elsK h2).1
    have lc := (elK_of_elsK h3).1
    have := @usize_big
    simp only [link.State.expand_loop1_loop0.body, e, bind_tc_ok]
    step with draw_whole s g1 as ⟨x, s1, x1, x2⟩
    step with redraw (n := n) (by omega) s1 x x2 x1 g2 as ⟨s2, y, i, y1, y2, y3⟩
    step as ⟨p, hp⟩
    have ep : elK p = gen ^ (chi T (9 * m.val + t.val)).val := by rw [hp, elK_gen, y2, chi, pw_nat]
    step as ⟨a1, ha1⟩
    step as ⟨p', hp'⟩
    have e1 : p' = p := by rw [hp']; simp [ha1, la]
    step as ⟨v, hv⟩
    have ev : elK v = gen ^ (-chi T (9 * m.val + t.val)).val := by rw [hv, e1, ep, pw_neg]
    step as ⟨b1, hb1⟩
    step as ⟨v', hv'⟩
    have e2 : v' = v := by rw [hv']; simp [hb1, lb]
    step with moduli_spec m hm as ⟨M, _, M1, _⟩
    step with short_power_spec v' M.value (by rw [M1]; omega) as ⟨z, hz⟩
    step as ⟨c1, hc1⟩
    exact ⟨_, rfl, ⟨i + 1, y1, y3⟩, pushed_els h1 ha1 ep, pushed_els h2 hb1 ev, pushed_els h3 hc1 (by rw [hz, e2, ev, M1])⟩
  · rintro it it' ⟨s, a, b, c⟩ e h
    simp only [link.State.expand_loop1_loop0.body, e, bind_tc_ok]
    rw [ht] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem gammas_spec : link.State.expand_loop0 ⟨0#usize, 23#usize⟩ (alloc.vec.Vec.new U32)
    ⦃ r => nats r.val = (List.range 23).map fun i => gammaWeight (.ofNat 23 i) ⦄ := by
  unfold link.State.expand_loop0
  refine index_loop _ (fun t (r : alloc.vec.Vec U32) => nats r.val = (List.range t).map fun i => gammaWeight (.ofNat 23 i))
    _ _ _ _ (by simp) rfl ?_ ?_
  · intro t it it' r ht e I
    have ht : t.val < 23 := ht
    have l : r.val.length = t.val := by simpa using congrArg List.length I
    have := @usize_big
    simp only [link.State.expand_loop0.body, e, bind_tc_ok]
    step with Roots.gamma_weight_spec t ht as ⟨x, hx⟩
    step as ⟨z, hz⟩
    refine ⟨_, rfl, ?_⟩
    rw [hz, nats_append, I, List.range_succ, List.map_append]
    simp only [nats, List.map_cons, List.map_nil, hx]
    congr 3
    exact Fin.ext (Nat.mod_eq_of_lt ht).symm
  · intro it it' r e I
    simp only [link.State.expand_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem counts_spec (W : Words64) (v : alloc.vec.Vec Numbers) (m : Usize) (hl : v.val.length < cap) (hc : ∀ n ∈ v.val, n.count.val ≤ 2 ^ 20) :
    link.State.expand_loop1_loop1 ⟨0#usize, v.len⟩ v m 0#usize ⦃ _ => True ⦄ := by
  unfold link.State.expand_loop1_loop1
  refine index_loop _ (fun t (c : Usize) => c.val ≤ t * 2 ^ 20) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro t it it' c ht e I
    have ht : t.val < v.val.length := by simpa using ht
    have := umax W
    rw [cap_eq] at hl
    simp only [link.State.expand_loop1_loop1.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨i, hi⟩
    step as ⟨b, hb⟩
    have h1 : b.count.val ≤ 2 ^ 20 := hb ▸ hc _ (List.getElem_mem ht)
    have h2 : i.val ≤ 1 := by rw [hi]; exact Bool.toNat_le _
    have h3 : i.val * b.count.val ≤ 1 * 2 ^ 20 := Nat.mul_le_mul h2 h1
    step as ⟨j, hj⟩
    step as ⟨z, hz⟩
    exact ⟨_, rfl, by omega⟩
  · intro it it' c e _
    simp only [link.State.expand_loop1_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩

end Refine.SeedEngine.Batch.Proof.Link
