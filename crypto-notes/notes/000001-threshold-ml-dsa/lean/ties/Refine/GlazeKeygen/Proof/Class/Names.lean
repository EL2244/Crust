import Refine.GlazeKeygen.Proof.Class.Base
/-! # All sets of a party, the digest of a class and the head of a description -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
namespace Cl

/-- Each set with the party is the group of a word. -/
theorem grp_onto {k : Held} (hN : k.c.N ≤ 25) (hi : k.i < k.c.N) {S : Finset ℕ} (hS : S ⊆ Finset.range k.c.N) (h : k.i ∈ S) :
    ∃ w < 2 ^ (k.c.N - 1), k.grp w = S := by
  let A := (Finset.range (k.c.N - 1)).filter (other k.i · ∈ S)
  have lt : word A < 2 ^ (k.c.N - 1) := (members_word (Finset.filter_subset ..)).2
  obtain ⟨-, -, own, rest⟩ := grp_facts hN hi lt
  refine ⟨_, lt, Finset.ext fun u => ?_⟩
  by_cases e : u = k.i
  · simp [e, own, h]
  by_cases b : u < k.c.N
  · obtain ⟨p, hp, rfl⟩ : ∃ p < k.c.N - 1, other k.i p = u := by
      by_cases c : u < k.i
      · exact ⟨u, by omega, if_pos c⟩
      · exact ⟨u - 1, by omega, by rw [other, if_neg (by omega)]; omega⟩
    rw [rest p hp, testBit_word]; simp [A, hp]
  · exact ⟨fun c => absurd (mem_members.1 c).1 b, fun c => absurd (Finset.mem_range.1 (hS c)) b⟩

variable [pingo.Keys]
theorem line_spec {y l M} (hy : Hx y l M) (s : Slice I32) : class.absorb_line y s ⦃ z => Hx z l (M ++ Glaze.Listed.signed 4 (ints s.val)) ⦄ := by
  unfold class.absorb_line class.absorb_line_loop
  refine index_loop _ (fun k z => Hx z l (M ++ Glaze.Listed.signed 4 (ints (s.val.take k)))) _ _ _ _ (by simp) (by simpa [ints, Glaze.Listed.signed] using hy) ?_ ?_
  · intro i it it' z hi e q
    have hi : i.val < s.val.length := by simpa using hi
    simp only [class.absorb_line_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨w, hw⟩
    step with hx_absorb q as ⟨z', hz⟩
    refine ⟨_, rfl, ?_⟩
    rw [to_slice_val, Glaze.Listed.four_signed, List.append_assoc, ← Glaze.Listed.signed_append] at hz
    rw [List.take_succ_eq_append_getElem hi, ← hw]
    simpa [ints] using hz
  · intro it it' z e q
    simp only [class.absorb_line_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at q⟩
theorem pair_spec {y l M} (hy : Hx y l M) (v : Std.Array U64 2#usize) (a b : ℕ) (hv : nats v.val = [a, b]) :
    class.absorb_pair y v ⦃ z => Hx z l (M ++ (le 8 a ++ le 8 b)) ⦄ := by
  obtain ⟨w0, w1, ew⟩ := List.length_eq_two.1 (show v.val.length = 2 by simp)
  obtain ⟨rfl, rfl⟩ : w0.val = a ∧ w1.val = b := by simpa [ew, nats] using hv
  simp only [class.absorb_pair, lift, bind_tc_ok]
  step as ⟨p, hp⟩
  step with hx_absorb hy as ⟨y1, h1⟩
  step as ⟨r, hr⟩
  refine spec_mono (hx_absorb h1 _) fun z hz => ?_
  rw [to_slice_val, to_slice_val, u64_to_le, u64_to_le, List.append_assoc] at hz
  simpa [hp, hr, ew] using hz

variable {x c} (h : IsClass x c)
include h
theorem _root_.Refine.GlazeKeygen.IsClass.all_sets (hw : Words64) (i : Usize) (hi : i.val < c.N) : x.all_sets i ⦃ r => ∃ sets : List (Finset ℕ), nats r.val = sets.map word ∧
    sets.length ≤ 2 ^ 30 ∧ ∀ S, S ∈ sets ↔ S ⊆ Finset.range c.N ∧ i.val ∈ S ∧ S.card ∈ c.sizes ⦄ := by
  have f := h.facts
  have s1 := f.sizes
  have l9 := f.listed.2.2.1
  have ls := h.sizes_length
  have hn : class.Class.n ⟨x.list, x.rows, x.sizes, x.levels, x.centre⟩ = ok c.first.n := h.n_eq
  have N : c.first.n.val = c.N := rfl
  have big := usize_big
  let k : Held := ⟨c, [], [], i.val, fun _ => []⟩
  have hN : k.c.N ≤ 25 := s1.2.2.1
  have hk : k.i < k.c.N := hi
  let words (n : ℕ) := (c.sizes.take n).flatMap fun s => lex (range (c.N - 1)) (s - 1)
  have below {w s} (m : w ∈ lex (range (c.N - 1)) s) : w < 2 ^ (c.N - 1) ∧ pop w = s := (mem_lex_range (by omega)).1 m
  unfold class.Class.all_sets class.Class.all_sets_loop0
  refine index_loop _ (fun n (v : Vec U32) => nats v.val = (words n).map (up i.val) ∧ v.val.length ≤ n * 2 ^ 24) _ _ _ _
    (by simp) (by simp [words, nats]) ?_ ?_
  · rintro j it it' v hj e ⟨q, b⟩
    have hj : j.val < x.sizes.val.length := by simpa using hj
    simp only [class.Class.all_sets_loop0.body, e, hn, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step with h.size_at j hj as ⟨s, hs, ms⟩
    have := f.listed.2.2.2.1 _ ms
    step as ⟨u, hu⟩
    step with subsets_spec hw a u (by omega) (by omega) as ⟨o, ho⟩
    have lo : o.val.length ≤ 2 ^ 24 := by rw [← nats_length, ho, lex_length]; exact choose_small (by omega)
    have inner : class.Class.all_sets_loop0_loop0 ⟨0#usize, o.len⟩ i v o ⦃ r => nats r.val = nats v.val ++ (nats o.val).map (up i.val) ⦄ := by
      unfold class.Class.all_sets_loop0_loop0
      refine index_loop _ (fun n (r : Vec U32) => nats r.val = nats v.val ++ ((nats o.val).take n).map (up i.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro y it it' r hy e q
        have hy : y.val < o.val.length := by simpa using hy
        have lr : r.val.length ≤ v.val.length + y.val := by have := congrArg List.length q; simp at this; omega
        simp only [class.Class.all_sets_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
        step as ⟨w, ew⟩
        have mw : w.val ∈ lex (range (c.N - 1)) u.val := by
          rw [← N, ← ha, ← ho, ew]; exact List.mem_map_of_mem (List.getElem_mem hy)
        step with with_spec i w (by omega) ((below mw).1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))) as ⟨z, ez⟩
        step as ⟨r', er⟩
        refine ⟨_, rfl, ?_⟩
        rw [take_snoc _ _ (by simpa using hy), nats_at _ _ hy, ← ew, List.map_append, ← List.append_assoc, ← q, er]
        simp [nats, ez]
      · intro it it' r e q
        simp only [class.Class.all_sets_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at q⟩
    step with inner as ⟨r, hr⟩
    refine ⟨_, rfl, ?_, by have := congrArg List.length hr; simp at this; omega⟩
    simp only [words]
    rw [take_snoc _ _ (by omega), List.flatMap_append, List.map_append, ← q, hr, ho, ha, hu, hs, N]; simp
  · rintro it it' v e ⟨q, b⟩
    simp only [class.Class.all_sets_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    simp only [words] at q
    rw [List.take_of_length_le (by simp [ls])] at q
    refine (spec_ok _).2 ⟨_, rfl, (c.sizes.flatMap fun s => lex (range (c.N - 1)) (s - 1)).map k.grp, ?_, ?_, fun S => ?_⟩
    · rw [q, List.map_map]
      refine List.map_congr_left fun w m => ?_
      obtain ⟨s, -, m⟩ := List.mem_flatMap.1 m
      exact ((grp_facts hN hk (below m).1).1).symm
    · have := congrArg List.length q
      rw [nats_length, List.length_map] at this
      rw [List.length_map, ← this]
      have : (alloc.vec.Vec.len x.sizes).val ≤ 9 := by simp; omega
      omega
    · simp only [List.mem_map, List.mem_flatMap]
      constructor
      · rintro ⟨w, ⟨s, ms, m⟩, rfl⟩
        obtain ⟨-, a, b, -⟩ := grp_facts hN hk (below m).1
        have := f.listed.2.2.2.1 _ ms
        exact ⟨fun u m => Finset.mem_range.2 (mem_members.1 m).1, b, by rwa [a, (below m).2, Nat.sub_add_cancel (by omega)]⟩
      · rintro ⟨a, b, ms⟩
        obtain ⟨w, lt, rfl⟩ := grp_onto hN hk a b
        exact ⟨w, ⟨_, ms, (mem_lex_range (by omega)).2 ⟨lt, by rw [(grp_facts hN hk lt).2.1]; rfl⟩⟩, rfl⟩
theorem _root_.Refine.GlazeKeygen.IsClass.digest (hw : Words64) : x.digest ⦃ r => bytes r.val = c.digest ⦄ := by
  have f := h.facts
  unfold class.Class.digest
  simp only [lift, bind_tc_ok]
  step with hash_spec "glaze/key-class" _ (labels _ (by decide)) as ⟨y0, h0⟩
  have one : class.Class.digest_loop0 ⟨0#usize, x.rows.len⟩ x.rows y0 ⦃ y => Hx y "glaze/key-class"
      (c.rows.flatMap fun r => Glaze.Centred.record r.1 r.2) ⦄ := by
    have lr : x.rows.val.length = c.rows.length := by rw [h.rows.1, List.length_map]
    unfold class.Class.digest_loop0
    refine index_loop _ (fun n y => Hx y "glaze/key-class" ((c.rows.take n).flatMap fun r => Glaze.Centred.record r.1 r.2)) _ _ _ _ (by simp)
      (by simpa [Std.Array.empty] using h0) ?_ ?_
    · intro i it it' y hi e q
      have hi : i.val < x.rows.val.length := by simpa using hi
      have hc : i.val < c.rows.length := lr ▸ hi
      obtain ⟨a1, a2, -⟩ := f.rows _ (List.getElem_mem hc)
      have a3 := Glaze.numbered.2.1.1 _ a1
      rw [a2, spec_ok] at a3
      simp only [class.Class.digest_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      step as ⟨r, er⟩
      obtain rfl : r = c.rows[i.val].1 := by simp [er, h.rows.1]
      step with Glaze.Centred.record_spec _ _ a2 a3.2 as ⟨a, ea⟩
      step with hx_absorb q as ⟨y', hy⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem hc, List.flatMap_append, List.flatMap_singleton, ← ea]
      simpa using hy
    · intro it it' y e q
      simp only [class.Class.digest_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lr])] at q⟩
  step with one as ⟨y1, h1⟩
  generalize eM0 : (c.rows.flatMap fun r => Glaze.Centred.record r.1 r.2) = M at h1
  have two : class.Class.digest_loop1 ⟨0#usize, x.levels.len⟩ x.levels y1 ⦃ y => Hx y "glaze/key-class"
      (M ++ ((List.range' 1 c.m).map c.level).flatMap fun v => le 8 v.1 ++ le 8 v.2) ⦄ := by
    have ll := h.levels_length
    unfold class.Class.digest_loop1
    refine index_loop _ (fun n y => Hx y "glaze/key-class" (M ++ ((List.range' 1 n).map c.level).flatMap fun v => le 8 v.1 ++ le 8 v.2)) _ _ _ _
      (by simp) (by simpa using h1) ?_ ?_
    · intro i it it' y hi e q
      have hi : i.val < x.levels.val.length := by simpa using hi
      simp only [class.Class.digest_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨v, ev⟩
      have : nats v.val = [(c.level (1 + i.val)).1, (c.level (1 + i.val)).2] := by
        have := congrArg (·[i.val]?) h.levels
        simpa [ev, hi, ll ▸ hi] using this
      step with pair_spec q v _ _ this as ⟨y', hy⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.range'_concat, List.map_append, List.flatMap_append, ← List.append_assoc]
      simpa using hy
    · intro it it' y e q
      simp only [class.Class.digest_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [ll] using q⟩
  step with two as ⟨y2, h2⟩
  have own : nats (core.option.Option.unwrap_or x.centre (Array.repeat 2#usize 0#u64)).val =
      [(if c.Recentred then c.own else (0, 0)).1, (if c.Recentred then c.own else (0, 0)).2] := by
    have := h.centre
    cases e : x.centre <;> rw [e] at this <;> split at this <;> simp_all [core.option.Option.unwrap_or, nats]
  step with pair_spec h2 _ _ _ own as ⟨y3, h3⟩
  generalize eM : (M ++ _ ++ _ : Bytes) = M' at h3
  have four : class.Class.digest_loop2 ⟨0#usize, x.sizes.len⟩ x.list x.rows x.sizes x.levels x.centre y3 ⦃ y => Hx y "glaze/key-class"
      (M' ++ c.sizes.flatMap fun s => Glaze.Listed.signed 4 (GlazeKeygen.weights (c.T, c.N, s))) ⦄ := by
    have ls := h.sizes_length
    unfold class.Class.digest_loop2
    refine index_loop _ (fun n y => Hx y "glaze/key-class" (M' ++ (c.sizes.take n).flatMap fun s => Glaze.Listed.signed 4 (GlazeKeygen.weights (c.T, c.N, s))))
      _ _ _ _ (by simp) (by simpa using h3) ?_ ?_
    · intro i it it' y hi e q
      have hi : i.val < x.sizes.val.length := by simpa using hi
      simp only [class.Class.digest_loop2.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
      step with h.size_at i hi as ⟨s, hs, ms⟩
      step with h.weights s ms as ⟨w, ew⟩
      step with line_spec q as ⟨y', hy⟩
      refine ⟨_, rfl, ?_⟩
      rw [take_snoc _ _ (ls ▸ hi), List.flatMap_append, ← List.append_assoc, List.flatMap_singleton, ← hs, ← ew]
      simpa using hy
    · intro it it' y e q
      simp only [class.Class.digest_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ls])] at q⟩
  step with four as ⟨y4, h4⟩
  refine spec_mono (Pingo.Kg.digest64_spec h4) fun r e => ?_
  rw [e, ← eM, ← eM0, Class.digest, List.flatMap_append, List.flatMap_singleton]
  simp only [List.append_assoc]
theorem _root_.Refine.GlazeKeygen.IsClass.head (hw : Words64) (level : U8) : store.head x level ⦃ r => text r = c.head level.val ⦄ := by
  have f := h.facts
  obtain ⟨n1, n2⟩ := h.names
  have l1 : x.list.rows.val.length = c.rows.length := by rw [← nats_length, n1, Class.numbers, List.length_map]
  have l2 : x.list.sets.val.length = c.sets.length := by rw [← nats_length, n2]
  have b1 := f.counts.2.1
  have b2 := f.counts.2.2.1
  have big := usize_big
  unfold store.head
  simp only [glaze.list.List.impl.rows, glaze.list.List.impl.sets, lift, bind_tc_ok]
  refine spec_bind (extend_spec _ _ ?_) fun o1 e1 => ?_
  · simp [alloc.slice.Slice.into_vec]; omega
  have k1 : o1.val.length = 3 + c.rows.length := by simp [e1, alloc.slice.Slice.into_vec, l1]; omega
  refine spec_bind (extend_spec _ _ ?_) fun o2 e2 => ?_
  · simp; omega
  have k2 : o2.val.length = 7 + c.rows.length := by simp [e2, k1]; omega
  have loop : store.head_loop ⟨0#usize, (alloc.vec.Vec.deref x.list.sets).len⟩ x.list o2 ⦃ o => text o = text o2 ++ c.sets.flatMap (le 4) ∧
      o.val.length = o2.val.length + 4 * c.sets.length ⦄ := by
    unfold store.head_loop
    refine index_loop _ (fun n (o : Vec U8) => text o = text o2 ++ (c.sets.take n).flatMap (le 4) ∧ o.val.length = o2.val.length + 4 * n) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · rintro i it it' o hi e ⟨q, l⟩
      have hi : i.val < x.list.sets.val.length := by simpa using hi
      have : i.val < (alloc.vec.Vec.deref x.list.sets).val.length := by simpa using hi
      simp only [store.head_loop.body, e, glaze.list.List.impl.sets, bind_tc_ok, uncurry_apply_pair, lift]
      step as ⟨w, ew⟩
      refine spec_bind (extend_spec _ _ ?_) fun o' eo => ?_
      · simp; omega
      refine (spec_ok _).2 ⟨_, rfl, ?_, by simp [eo, l]; omega⟩
      rw [take_snoc _ _ (l2 ▸ hi), List.flatMap_append, ← List.append_assoc, ← q, ← n2, nats_at _ _ hi, text, eo, bytes_append, to_slice_val, u32_to_le]
      simp [ew, text]
    · rintro it it' o e ⟨q, l⟩
      simp only [store.head_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [l2])] at q, by simpa [l2] using l⟩
  step with loop as ⟨o3, e3, k3⟩
  step with h.digest hw as ⟨a, ea⟩
  refine spec_mono (extend_spec _ _ ?_) fun r er => ?_
  · simp; omega
  have c8 : (UScalar.cast .U8 (alloc.vec.Vec.deref x.list.rows).len).val = c.rows.length := by
    rw [UScalar.cast_val_eq]; simp [l1]; omega
  have c32 : (UScalar.cast .U32 (alloc.vec.Vec.deref x.list.sets).len).val = c.sets.length := by
    rw [UScalar.cast_val_eq]; simp [l2]; omega
  have rows : c.numbers.flatMap (le 1) = bytes x.list.rows.val := by
    rw [← n1]; induction x.list.rows.val <;> simp_all [nats, le_one]
  rw [text, er, bytes_append, to_slice_val, ea, ← text, e3, text, e2, e1, bytes_append, bytes_append, to_slice_val, u32_to_le, c32, Class.head, rows, ← c8]
  have v1 : le 1 1 = [byte store.VERSION] := by rw [← le_one]; simp [store.VERSION]
  simp only [List.flatMap_cons, List.flatMap_nil, v1, le_one]
  simp [alloc.slice.Slice.into_vec, Array.make]
end Cl
end Refine.GlazeKeygen
