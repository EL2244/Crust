import Refine.Pingo.Proof.Ramp.Lex
import Refine.Pingo.Proof.Rows.Derive
import Refine.Pingo.Proof.Memory
/-! # The call subsets -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Rp
open List (range range')

theorem at_val (v : alloc.vec.Vec Usize) (i : ℕ) (h : i < v.val.length) : (nats v.val)[i]! = v.val[i].val := by
  rw [nats, getElem!_pos _ _ (by simpa using h), List.getElem_map]
theorem mask_loop (c : Usize) (pick : alloc.vec.Vec Usize) (hl : pick.val.length = c.val) (h2 : (nats pick.val).Pairwise (· < ·))
    (h3 : ∀ x ∈ nats pick.val, x < 64) : ramp.subsets_in_loop1_loop0 ⟨0#usize, c⟩ pick 0#u64 ⦃ s => s.val = mask (nats pick.val) ⦄ := by
  unfold ramp.subsets_in_loop1_loop0
  refine index_loop _ (fun k (s : U64) => s.val = mask ((nats pick.val).take k)) _ _ _ _ (by simp) (by simp [mask]) ?_ ?_
  · rintro i it it' s hi e h
    simp only [ramp.subsets_in_loop1_loop0.body, e, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    have li : i.val < (nats pick.val).length := by simp [nats]; omega
    have ex : (nats pick.val)[i.val] = x.val := by simp [nats, hx]
    have b := h3 _ (ex ▸ List.getElem_mem li)
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    have lt := mask_lt ((nats pick.val).take i.val) (h2.sublist (List.take_sublist _ _)) 0 x.val (by omega) fun z hz => ⟨by omega, by
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hz
      rw [← ex]; exact List.pairwise_iff_getElem.1 h2 _ _ _ _ (by omega)⟩
    have y2 : y.val = 2 ^ x.val := by
      rw [hy, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by rw [U64.size, U64.numBits]; exact Nat.pow_lt_pow_right (by norm_num) b)
    rw [List.take_succ_eq_append_getElem li, ex, UScalar.val_or, h, y2, Nat.or_comm, ← Nat.mul_one (2 ^ x.val),
      ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    simp [mask]; omega
  · rintro it it' s e h
    simp only [ramp.subsets_in_loop1_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [nats]; omega)] at h⟩
theorem find_loop (n c : Usize) (hn : n.val ≤ 25) (h : c.val ≤ n.val) (pick : alloc.vec.Vec Usize) (hl : pick.val.length = c.val) :
    ramp.subsets_in_loop1_loop1 n c pick c ⦃ a => a.val ≤ c.val ∧ (∀ i, a.val ≤ i → i < c.val → (nats pick.val)[i]! + c.val = n.val + i) ∧
      (a.val = 0 ∨ (nats pick.val)[a.val - 1]! + c.val ≠ n.val + (a.val - 1)) ⦄ := by
  unfold ramp.subsets_in_loop1_loop1
  refine loop.spec_decr_nat (fun a : Usize => a.val)
    (fun a => a.val ≤ c.val ∧ ∀ i, a.val ≤ i → i < c.val → (nats pick.val)[i]! + c.val = n.val + i) _ _ _ ?_ ⟨le_rfl, fun i _ _ => by omega⟩
  rintro a ⟨h1, h2⟩
  unfold ramp.subsets_in_loop1_loop1.body
  have big := @usize_big
  split_ifs with c0
  · have c1 : 0 < a.val := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨x, hx⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have ex : (nats pick.val)[a.val - 1]! = x.val := by rw [← hi, at_val _ _ (by omega), hx]
    split_ifs with c2
    · step as ⟨a1, e5⟩
      have : x.val = i4.val := by rw [c2]
      refine ⟨by omega, fun j j1 j2 => ?_, by omega⟩
      by_cases c3 : j = a.val - 1
      · rw [c3, ex]; omega
      · exact h2 j (by omega) j2
    · have : x.val ≠ i4.val := fun e => c2 (UScalar.eq_of_val_eq e)
      exact (spec_ok _).2 ⟨h1, h2, .inr (by rw [ex]; omega)⟩
  · exact (spec_ok _).2 ⟨h1, h2, .inl (by scalar_tac)⟩
theorem fill_loop (a c : Usize) (ha : 0 < a.val) (h : a.val ≤ c.val) (pick : alloc.vec.Vec Usize) (hl : pick.val.length = c.val) (q : List ℕ)
    (lq : q.length = c.val) (h1 : ∀ i < a.val, (nats pick.val)[i]! = q[i]!) (h2 : ∀ i, a.val ≤ i → i < c.val → q[i]! = q[i - 1]! + 1)
    (h3 : ∀ x ∈ q, x < 64) : ramp.subsets_in_loop1_loop2 ⟨a, c⟩ pick ⦃ r => nats r.val = q ⦄ := by
  unfold ramp.subsets_in_loop1_loop2
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => a.val ≤ k ∧ r.val.length = c.val ∧ ∀ i < k, (nats r.val)[i]! = q[i]!) _ _ _ _ h
    ⟨le_rfl, hl, h1⟩ ?_ ?_
  · rintro b it it' r hb e ⟨k0, k1, k2⟩
    simp only [ramp.subsets_in_loop1_loop2.body, e, bind_tc_ok]
    have big := @usize_big
    step as ⟨i, hi⟩
    step as ⟨x, hx⟩
    have ex : q[b.val - 1]! = x.val := by rw [← k2 _ (by omega), ← hi, at_val _ _ (by omega), hx]
    have : x.val < 64 := by rw [← ex, getElem!_pos q _ (by omega)]; exact h3 _ (List.getElem_mem _)
    step as ⟨y, hy⟩
    step as ⟨z, back, hz, eb⟩
    refine ⟨_, rfl, by omega, by simpa [eb] using k1, fun j hj => ?_⟩
    rw [at_val _ _ (by simp [eb]; omega)]
    simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set]
    split_ifs with c1
    · rw [← c1, h2 _ k0 hb, ex, hy]
    · rw [← k2 j (by omega), at_val _ _ (by omega)]
  · rintro it it' r e ⟨-, k1, k2⟩
    simp only [ramp.subsets_in_loop1_loop2.body, e, bind_tc_ok]
    refine ⟨_, rfl, List.ext_getElem (by simp [nats]; omega) fun i i1 i2 => ?_⟩
    have := k2 i (by omega)
    rwa [getElem!_pos (nats r.val) i i1, getElem!_pos q i i2] at this
end Rp

open Rp in
theorem subsets_in_spec (n c : Usize) (hn : n.val ≤ 25) (hc : 0 < c.val) (h : c.val ≤ n.val) (i : Usize) :
    ramp.subsets_in n c (alloc.vec.Vec.with_capacity U64 i) ⦃ v => nats v.val = lex (List.range n.val) c.val ⦄ := by
  have big := @usize_big
  unfold ramp.subsets_in
  refine spec_bind (Pₘ := fun p : alloc.vec.Vec Usize => nats p.val = List.range' 0 c.val) ?_ fun pick hp => ?_
  · unfold ramp.subsets_in_loop0
    refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => nats r.val = List.range' 0 k) _ _ _ _ (by simp) (by simp [nats, alloc.vec.Vec.with_capacity]) ?_ ?_
    · rintro a it it' r ha e k
      simp only [ramp.subsets_in_loop0.body, e, bind_tc_ok]
      have : r.val.length = a.val := by simpa [nats] using congrArg List.length k
      step as ⟨r', hr⟩
      exact ⟨_, rfl, by rw [List.range'_concat, ← k]; simp [nats, hr]⟩
    · rintro it it' r e k
      simp only [ramp.subsets_in_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, k⟩
  rw [List.range_eq_range', lex_picks]
  have len := picks_length 0 n.val c.val
  have : 2 ^ n.val ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) hn
  unfold ramp.subsets_in_loop1
  refine loop.spec_decr_nat (fun x : alloc.vec.Vec U64 × alloc.vec.Vec Usize => (picks 0 n.val c.val).length - x.1.val.length)
    (fun x => ∃ L, Walk n.val (nats x.2.val) L ∧ nats x.1.val ++ L.map mask = (picks 0 n.val c.val).map mask ∧ ∀ q ∈ L, q ∈ picks 0 n.val c.val) _ _ _ ?_
    ⟨_, by simpa [hp] using walk_picks 0 n.val c.val h, by simp [nats, alloc.vec.Vec.with_capacity], fun _ h => h⟩
  rintro ⟨out, p⟩ ⟨L, w, e, m⟩
  dsimp only at w e
  have hd : ∃ L', L = nats p.val :: L' := by cases w <;> exact ⟨_, rfl⟩
  obtain ⟨L', rfl⟩ := hd
  obtain ⟨p1, p2, p3⟩ := picks_mem (m _ (List.mem_cons_self ..))
  have lp : p.val.length = c.val := by simpa [nats] using p1
  have lo : out.val.length + (L'.length + 1) = (picks 0 n.val c.val).length := by simpa [nats] using congrArg List.length e
  simp only [ramp.subsets_in_loop1.body]
  step with mask_loop c p lp p2 (fun x hx => by have := p3 x hx; omega) as ⟨s, hs⟩
  step as ⟨out1, ho⟩
  step with find_loop n c hn h p lp as ⟨a, a1, a2, a3⟩
  have nx := next_at n.val (nats p.val) a.val (by omega) (by rw [p1]; exact a2) (by rw [p1]; exact a3)
  have eo : nats out1.val = nats out.val ++ [mask (nats p.val)] := by simp [nats, ho, hs]
  split_ifs with c0
  · rw [if_pos (by simp [c0])] at nx
    cases w with
    | last => exact (spec_ok _).2 (show nats out1.val = _ by rw [eo, ← e]; simp)
    | step e' => rw [nx] at e'; cases e'
  · have a0 : a.val ≠ 0 := fun e => c0 (UScalar.eq_of_val_eq (by simpa using e))
    rw [if_neg a0] at nx
    cases w with
    | last e' => rw [nx] at e'; cases e'
    | @step _ q _ e' w' =>
      have eq : q = _ := (Option.some.inj (nx.symm.trans e')).symm
      have hq : ∃ L2, L' = q :: L2 := by cases w' <;> exact ⟨_, rfl⟩
      obtain ⟨L2, rfl⟩ := hq
      obtain ⟨q1, -, q3⟩ := picks_mem (m q (by simp))
      step as ⟨j, hj⟩
      step as ⟨x, back, hx, eb⟩
      have ex : (nats p.val)[a.val - 1]! = x.val := by rw [← hj, at_val _ _ (by omega), hx]
      have : x.val < n.val := by have := p3 x.val (by rw [← ex, getElem!_pos _ _ (by omega)]; exact List.getElem_mem _); omega
      step as ⟨y, hy⟩
      have lt : (List.take (a.val - 1) (nats p.val)).length = a.val - 1 := by rw [List.length_take]; omega
      have qv (k : ℕ) (k1 : a.val - 1 ≤ k) (k2 : k < c.val) : q[k]! = x.val + 1 + (k - (a.val - 1)) := by
        rw [getElem!_pos q k (by omega)]
        simp only [eq, ex]
        rw [List.getElem_append_right (by omega), List.getElem_range']; simp only [lt]; omega
      step with fill_loop a c (by omega) a1 (back y) (by simpa [eb] using lp) q q1 (fun k hk => by
        rw [at_val _ _ (by simp [eb]; omega)]
        simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set]
        split_ifs with c1
        · rw [qv k (by omega) (by omega), hy]; omega
        · rw [getElem!_pos q k (by omega)]
          simp only [eq]
          rw [List.getElem_append_left (by omega), List.getElem_take]; simp [nats])
        (fun k k1 k2 => by rw [qv k (by omega) k2, qv _ (by omega) (by omega)]; omega) (fun z hz => by have := q3 z hz; omega) as ⟨r, hr⟩
      refine ⟨⟨_, hr ▸ w', by rw [eo, ← e]; simp, fun z hz => m z (List.mem_cons_of_mem _ hz)⟩, ?_⟩
      simp only [ho, List.length_append, List.length_singleton]; simp only [List.length_cons] at lo; omega
theorem try_subsets_spec (n c : Usize) (hn : n.val ≤ 25) (hc : 0 < c.val) (h : c.val ≤ n.val) :
    ramp.try_subsets n c ⦃ r => ∃ v, r = .Ok v ∧ nats v.val = lex (List.range n.val) c.val ⦄ := by
  unfold ramp.try_subsets
  step with choose_spec n c h hn as ⟨i, hi⟩
  simp only [Mem.space_eq, branch_ok, bind_tc_ok]
  step with subsets_in_spec n c hn hc h i as ⟨v, hv⟩
  exact ⟨_, rfl, hv⟩

end Refine.Pingo
