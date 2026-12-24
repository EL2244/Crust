import Refine.PingoHelped.Proof.Plans.Calls
import Refine.PingoHelped.Proof.Plans.First
/-! # Pieces and the sets for the key check -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo
open ControlFlow

theorem clone_words (v : alloc.vec.Vec U64) : alloc.vec.CloneVec.clone core.clone.CloneU64 v = ok v := by
  obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem xor_of {x y : U64} {a b : ℕ} (ab : a ≠ b) (h : ∀ p, (p ∈ members x.val ∧ p ∉ members y.val ∨ p ∉ members x.val ∧ p ∈ members y.val) ↔ p = a ∨ p = b) :
    (x ^^^ y).val = 2 ^ a + 2 ^ b := Nat.eq_of_testBit_eq fun p => by
  rw [Bool.eq_iff_iff, pair_bit ab, ← h, ← bit_mem (u64_lt x), ← bit_mem (u64_lt y), xor_val, Nat.testBit_xor]
  cases x.val.testBit p <;> cases y.val.testBit p <;> simp
theorem eq_pair {x : U64} {a b : ℕ} (ab : a ≠ b) (h : members x.val = [a, b]) : x.val = 2 ^ a + 2 ^ b := Nat.eq_of_testBit_eq fun p => by
  rw [Bool.eq_iff_iff, pair_bit ab, bit_mem (u64_lt x), h]; simp
theorem eq_one {x : U64} {a : ℕ} (h : members x.val = [a]) : x.val = 2 ^ a := Nat.eq_of_testBit_eq fun p => by
  rw [Bool.eq_iff_iff, bit_mem (u64_lt x), h, Nat.testBit_two_pow]; simp [eq_comm]
theorem meets {x me : U64} {i : ℕ} (h : me.val = 2 ^ i) : (x &&& me != 0#u64) = x.val.testBit i := by
  rw [Bool.eq_iff_iff, bne_iff_ne, Ne, UScalar.eq_equiv, UScalar.val_and, h, Nat.and_two_pow]
  cases x.val.testBit i <;> simp

variable {p : rows.Plan} {x : Plan} (h : IsPlan p x) (hv : x.Valid)
include h hv
theorem holders_at : rows.Plan.holders p ⦃ r => ∃ v, r = .Ok v ∧ nats v.val = x.holders ⦄ := by
  have := h.nums; have := hv.rowed; have := hv.small.level
  obtain ⟨k0, k1, k2⟩ := h.1.kind
  unfold rows.Plan.holders
  simp only [clone_words, kind_eq, bind_tc_ok, lift, alloc.vec.Vec.index_slice_index]
  cases e : p.row.kind <;> simp only [decide_true, decide_false, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
  · step with widest_at h (by omega) as ⟨w, hw⟩
    exact spec_mono (try_subsets_spec p.row.base.n w (by omega) (by omega) (by omega)) fun _ ⟨v, q, ev⟩ =>
      ⟨v, q, by rw [ev, hw, h.nums.2.1, Plan.holders, if_pos (k0.1 e)]⟩
  · exact (spec_ok _).2 ⟨_, rfl, by simp [Plan.holders, k1.1 e, h.2.2.2.1]⟩
  · obtain ⟨l, t, a, b, c, el, m, ab, bc, cN, -⟩ := hv.triangle (k2.1 e)
    have ln : p.lists.val.length = l.length + 1 := by rw [h.len, el]; simp
    have small : l.length + 1 ≤ 25 := by
      have := hv.parted.1; rw [el, Line.count, if_neg (by have := k2.1 e; omega), if_neg (by have := k2.1 e; omega)] at this
      simp only [List.length_append, List.length_singleton] at this; simp only [Plan.row] at *; omega
    step as ⟨i, hi⟩
    have vi : i.val = l.length := by simp [ln] at hi; omega
    step with nats_at h.2.2.2.1 i (by rw [el, vi]; simp) as ⟨T, hT⟩
    have mT : members T.val = [a, b, c] := by rw [hT, el, vi, ← m]; simp
    step as ⟨j, hj⟩
    step as ⟨s2, h2⟩
    have e2 : nats s2.val = l := by
      rw [h2, show j.val = l.length by simp [ln] at hj; omega, nats, List.map_take, ← nats, h.2.2.2.1, el]; simp
    have l2 : s2.val.length = l.length := by rw [← e2]; simp [nats]
    step with tail_spec T as ⟨u, hu⟩
    step with tail_spec u as ⟨w, hw⟩
    have big := @usize_big
    step as ⟨s3, h3⟩
    have l3 : s3.val.length = l.length + 1 := by simp [h3, l2]
    step with tail_spec T as ⟨u', hu'⟩
    rw [mT, List.tail_cons] at hu hu'
    rw [hu, List.tail_cons] at hw
    step with least_spec u' (by simp [hu']) as ⟨y, hy⟩
    step as ⟨s4, h4⟩
    have l4 : s4.val.length = l.length + 2 := by simp [h4, l3]
    step with tail_spec T as ⟨z, hz⟩
    step as ⟨s5, h5⟩
    rw [mT, List.tail_cons] at hz
    have my : members y.val = [b] := by rw [hy, hu']; exact members_pow (p := b) (by omega)
    refine ⟨_, rfl, ?_⟩
    rw [Plan.holders_triangle (k2.1 e) el m, h5, h4, h3, ← e2, ← xor_of (x := T) (y := w) ab.ne fun q => by simp [mT, hw]; omega,
      ← xor_of (x := T) (y := y) (ab.trans bc).ne fun q => by simp [mT, my]; omega, ← eq_pair bc.ne hz]
    simp [nats]
theorem pieces_at : rows.Plan.pieces p ⦃ r => ∃ v, r = .Ok v ∧ v.val.map (fun y => (y.1.val, y.2.val)) = x.pieces ⦄ := by
  have := hv.rowed; have lv := hv.small.level; have hs := hv.small.holders
  have big := @usize_big
  unfold rows.Plan.pieces
  refine spec_bind (holders_at h hv) ?_
  rintro _ ⟨v, rfl, ev⟩
  simp only [branch_ok, bind_tc_ok, Mem.space_eq]
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec (U64 × Usize) => o.val.map (fun y => (y.1.val, y.2.val)) = x.pieces) ?_ fun o q => (spec_ok _).2 ⟨o, rfl, q⟩
  have ln : v.val.length = x.holders.length := by rw [← ev]; simp [nats]
  unfold rows.Plan.pieces_loop
  refine index_loop _ (fun n (o : alloc.vec.Vec (U64 × Usize)) => o.val.map (fun y => (y.1.val, y.2.val)) = x.pieces.take n) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro m it it' o hm e q
    have hm : m.val < x.holders.length := by simpa [ln] using hm
    have lo : o.val.length = m.val := by simpa [Plan.pieces, hm.le] using congrArg List.length q
    obtain ⟨-, g1, g2⟩ := hs.2.2 _ (List.getElem_mem hm)
    simp only [rows.Plan.pieces_loop.body, e, bind_tc_ok, uncurry_apply_pair, kind_eq, alloc.vec.Vec.index_slice_index]
    refine spec_bind (Pₘ := fun k : Usize => k.val = (if x.line.kind = 0 then m.val % x.widest else 0) ∧ k.val < size x.holders[m.val]) ?_ fun k hk => ?_
    · split
      · rename_i c
        have c := h.1.kind.1.1 (by simpa using c)
        step with widest_at h (by omega) as ⟨w, hw⟩
        step as ⟨k, hk⟩
        have : size x.holders[m.val] = x.widest := by
          have := List.getElem_mem hm
          generalize x.holders[m.val] = G at this
          rw [Plan.holders, if_pos c] at this
          exact ((mem_lex_iff (by omega) ..).1 this).2
        rw [if_pos c, hk, hw, this]; exact ⟨rfl, Nat.mod_lt _ (by omega)⟩
      · rename_i c
        rw [if_neg fun z => c (by simpa using h.1.kind.1.2 z)]; exact (spec_ok _).2 ⟨rfl, g1⟩
    step with nats_at ev m hm as ⟨G, hG⟩
    step with nats_at ev m hm as ⟨G', hG'⟩
    rw [getElem!_pos x.holders _ hm] at hG hG'
    step with member_spec G' k (hG' ▸ hk.2) as ⟨c, hc⟩
    step as ⟨o', ho⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa [Plan.pieces] using hm), ← q, ho]
    simp [Plan.pieces, hG, hc, hG', hk.1]
  · rintro it it' o e q
    simp only [rows.Plan.pieces_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [Plan.pieces, ln])] at q⟩
theorem rests_at (i : Usize) : rows.Plan.rests p i ⦃ r => ∃ v, r = .Ok v ∧ nats v.val = if i.val < x.row.N then x.rests i.val else [] ⦄ := by
  have := h.nums; have := hv.rowed
  have big := @usize_big
  obtain ⟨k0, k1, k2⟩ := h.1.kind
  unfold rows.Plan.rests
  split
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  have hi : i.val < x.row.N := by scalar_tac
  rw [if_pos hi]
  step with shl_one i (by omega) as ⟨me, hme⟩
  simp only [kind_eq, bind_tc_ok, lift]
  split
  · rename_i c
    have c := k0.1 (by simpa using c)
    refine spec_bind (try_subsets_spec p.row.base.n p.row.base.active (by omega) (by omega) (by omega)) ?_
    rintro _ ⟨v, rfl, ev⟩
    simp only [branch_ok, bind_tc_ok, Mem.space_eq]
    rw [h.nums.2.1, h.nums.2.2.2] at ev
    rw [Plan.rests, if_pos c]
    generalize lex (range x.row.N) x.row.active = L at ev
    have ln : v.val.length = L.length := by rw [← ev]; simp [nats]
    refine spec_bind (Pₘ := fun o : alloc.vec.Vec U64 => nats o.val = L.filter (·.testBit i.val)) ?_ fun o q => (spec_ok _).2 ⟨o, rfl, q⟩
    unfold rows.Plan.rests_loop0
    refine index_loop _ (fun n (o : alloc.vec.Vec U64) => nats o.val = (L.take n).filter (·.testBit i.val)) _ _ _ _ (by simp) rfl ?_ ?_
    · rintro m it it' o hm e q
      have hm : m.val < L.length := by simpa [ln] using hm
      have lo : o.val.length ≤ m.val := by
        have := congrArg List.length q; simp only [nats, List.length_map] at this
        rw [this]; exact (List.length_filter_le ..).trans (by simp)
      have := v.property
      simp only [rows.Plan.rests_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.index_slice_index]
      step with nats_at ev m hm as ⟨G, hG⟩
      rw [meets hme, Kg.take_filter _ _ _ hm, ← hG, ← q]
      split
      · step with nats_at ev m hm as ⟨G', hG'⟩
        step as ⟨o', ho⟩
        exact ⟨_, rfl, by simp [ho, nats, hG', hG]⟩
      · exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    · rintro it it' o e q
      simp only [rows.Plan.rests_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ln])] at q⟩
  rename_i c
  have c : x.line.kind ≠ 0 := fun z => c (by simpa using k0.2 z)
  have lp : rows.Plan.rests_loop1 ⟨0#usize, p.lists.len⟩ p.lists me 0#u64 ⦃ s =>
      s.val = setOf (x.lists.map fun G => if G.testBit i.val then i.val else (members G)[0]!) ⦄ := by
    unfold rows.Plan.rests_loop1
    refine index_loop _ (fun n (s : U64) => s.val = setOf ((x.lists.take n).map fun G => if G.testBit i.val then i.val else (members G)[0]!))
      _ _ _ _ (by simp) rfl ?_ ?_
    · rintro m it it' s hm e q
      have hm : m.val < x.lists.length := by simpa [h.len] using hm
      simp only [rows.Plan.rests_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.index_slice_index]
      step with nats_at h.2.2.2.1 m hm as ⟨G, hG⟩
      rw [getElem!_pos x.lists _ hm] at hG
      refine spec_bind (Pₘ := fun y : U64 => y.val = 2 ^ if G.val.testBit i.val then i.val else (members G.val)[0]!) ?_ fun y hy => ?_
      · rw [meets hme]
        split
        · exact (spec_ok _).2 hme
        · step with nats_at h.2.2.2.1 m hm as ⟨G', hG'⟩
          rw [getElem!_pos x.lists _ hm, ← hG] at hG'
          rw [← hG']
          exact least_spec G' (List.ne_nil_of_length_pos (size_pos (u64_lt _) (by rw [hG', hG]; exact hv.parted.2.1 _ (List.getElem_mem hm))))
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem hm, List.map_append, setOf, List.foldl_append, ← setOf, ← q, UScalar.val_or, hy, ← hG]; rfl
    · rintro it it' s e q
      simp only [rows.Plan.rests_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [h.len])] at q⟩
  step with lp as ⟨A, hA⟩
  rw [Plan.rests, if_neg c]
  simp only [← hA]
  split
  · rename_i k
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by rw [if_pos (k1.1 (by simpa using k)), ho]; rfl⟩
  rename_i k
  have k : x.line.kind = 2 := by
    have := hv.fine.2.1
    have : x.line.kind ≠ 1 := fun z => k (by simpa using k1.2 z)
    omega
  obtain ⟨l, t, a, b, c', el, m, ab, bc, cN, hl⟩ := hv.triangle k
  have ln : p.lists.val.length = l.length + 1 := by rw [h.len, el]; simp
  have last : x.lists.getLast! = t := by rw [el]; simp
  rw [if_neg (by omega), last]
  step as ⟨j, hj⟩
  have vj : j.val = l.length := by simp [ln] at hj; omega
  step with nats_at h.2.2.2.1 j (by rw [el, vj]; simp) as ⟨T, hT⟩
  have eT : T.val = t := by rw [hT, el, vj]; simp
  have mo : members (T &&& ~~~A).val = (members t).filter (¬ A.val.testBit ·) := by
    rw [members, members, List.filter_filter]
    refine List.filter_congr fun q hq => ?_
    rw [UScalar.val_and, Nat.testBit_and, not_bit _ _ (List.mem_range.1 hq), eT]
    cases t.testBit q <;> simp
  obtain ⟨u, w, two, -⟩ := Plan.corners hv i.val el m ab bc
  rw [show x.first i.val = A.val from hA.symm] at two
  rw [two] at mo ⊢
  step with least_spec (T &&& ~~~A) (by rw [mo]; simp) as ⟨y, hy⟩
  step as ⟨o, ho⟩
  step as ⟨j', hj'⟩
  step with nats_at h.2.2.2.1 j' (by rw [el]; simp [ln] at hj' ⊢; omega) as ⟨T', hT'⟩
  have eT' : T'.val = t := by rw [hT', el, show j'.val = l.length by simp [ln] at hj'; omega]; simp
  rw [meets hme, eT']
  rw [mo] at hy
  split
  · step with tail_spec (T &&& ~~~A) as ⟨z, hz⟩
    step as ⟨o', ho'⟩
    rw [mo] at hz
    exact ⟨_, rfl, by simp [ho', ho, nats, hy, eq_one hz]⟩
  · exact (spec_ok _).2 ⟨_, rfl, by simp [ho, nats, hy]⟩

end Refine.PingoHelped
