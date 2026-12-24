import Refine.LargeEngine.Proof.List.Open
import Refine.LargeEngine.Proof.Macs.Sums
/-! # The replies of the coordinator -/
noncomputable section
namespace Refine.LargeEngine.Proof.Pairs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.list (Part)
open seed_engine (Abort)
open Common (Bytes)
open Calls
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable [W : Fact Words64]

theorem concat_spec (a b : Slice U8) (h : a.val.length + b.val.length ≤ Usize.max) :
    alloc.slice.Slice.concat (large_engine.Slice.Insts.AllocSliceConcatTVec core.clone.CloneU8 (large_engine.Shared0T.Insts.CoreBorrowBorrow (Slice U8)))
      (Array.make 2#usize [a, b]).to_slice ⦃ v => v.val = a.val ++ b.val ⦄ := by
  have cl (s : Slice U8) : Slice.clone core.clone.CloneU8.clone s = ok s := by
    obtain ⟨s', e, g⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) fun _ _ => rfl)
    rw [e, g]
  simp only [alloc.slice.Slice.concat, Slice.Insts.AllocSliceConcatTVec.concat]
  rw [show (Array.make 2#usize [a, b]).to_slice.val = [a, b] by simp]
  simp only [alloc.slice.joined, Shared0T.Insts.CoreBorrowBorrow.borrow, bind_tc_ok, cl, List.append_nil]
  rw [dif_pos (by rwa [List.length_append])]
  simp
variable (m : Slice (alloc.vec.Vec U8))
theorem gather_inner (l : Slice Part) (given : alloc.vec.Vec U8) (a i e : Usize) (hi : i.val < l.val.length) (he : e.val ≤ m.val.length)
    (hp : l.val[i.val].count.val < 2 ^ 35) (room : ∀ j < m.val.length, a.val + partBytes l.val[i.val] ≤ m.val[j]!.val.length)
    (small : given.val.length + e.val * partBytes l.val[i.val] ≤ Usize.max) :
    list.relay_loop1_loop0 ⟨0#usize, e⟩ l m given a i ⦃ r => r.val.length = given.val.length + e.val * partBytes l.val[i.val] ∧
      bytes r.val = bytes given.val ++ (List.range e.val).flatMap fun j => (((owned m.val).getD j []).drop a.val).take (partBytes l.val[i.val]) ⦄ := by
  unfold list.relay_loop1_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec U8) => x.val.length = given.val.length + k * partBytes l.val[i.val] ∧ bytes x.val =
    bytes given.val ++ (List.range k).flatMap fun j => (((owned m.val).getD j []).drop a.val).take (partBytes l.val[i.val])) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · rintro j it it' x hj e' ⟨h1, h2⟩
    have := room j.val (by omega)
    have := m.val[j.val]!.property
    have : (j.val + 1) * partBytes l.val[i.val] ≤ e.val * partBytes l.val[i.val] := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at this
    simp only [list.relay_loop1_loop0.body, e', bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index]
    step as ⟨v, hv⟩
    rw [← getElem!_pos m.val j.val (by omega)] at hv
    subst hv
    step as ⟨p, hp'⟩
    subst hp'
    step with part_bytes_spec _ hp as ⟨b, hb⟩
    step as ⟨c, hc⟩
    have : c.val ≤ m.val[j.val]!.slice.val.length := (show _ ≤ m.val[j.val]!.val.length by omega)
    step as ⟨s, hs, ls⟩
    have ls : s.val.length = partBytes l.val[i.val] := by scalar_tac
    step with extend_spec x s (by omega) as ⟨y, hy⟩
    refine ⟨_, rfl, by rw [hy, List.length_append, Nat.succ_mul]; omega, ?_⟩
    rw [hy, bytes_append, h2, List.range_succ, List.flatMap_append, List.append_assoc, List.flatMap_singleton, owned_at _ (by omega), hs, hc, hb,
      List.slice, Nat.add_sub_cancel_left, bytes_take, bytes_drop]
    rfl
  · rintro it it' x e' h
    simp only [list.relay_loop1_loop0.body, e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem gather_spec (t : Terms) (l : Slice Part) (given : alloc.vec.Vec U8) (hg : given.val = []) (hl : PartsOk l.val) (hm : m.val.length = t.n.val)
    (room : ∀ j < m.val.length, ownBytes l.val ≤ m.val[j]!.val.length) : list.relay_loop1 ⟨0#usize, l.len⟩ t.n l m given 0#usize ⦃ r =>
      r.val.length = capped t.n.val l.val ∧ bytes r.val = handed t.n.val l.val (owned m.val) ⦄ := by
  have := umax; have := sizes_le hl; have := capped_le t.n.val l.val
  unfold list.relay_loop1
  refine index_loop _ (fun i (x : alloc.vec.Vec U8 × Usize) => x.2.val = ownBytes (l.val.take i) ∧ x.1.val.length = capped t.n.val (l.val.take i) ∧
    bytes x.1.val = (l.val.zipIdx.take i).flatMap fun p => (List.range (min t.n.val (p.1.degree.val + 1))).flatMap fun j =>
      (((owned m.val).getD j []).drop (ownBytes (l.val.take p.2))).take (partBytes p.1)) _ _ _ _ (by simp) ⟨rfl, by simp [hg, capped], by simp [hg]⟩ ?_ ?_
  · rintro i it it' ⟨x, a⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hi : i.val < l.val.length := by simpa using hi
    have ok := hl.2 _ (List.getElem_mem hi)
    have e1 := sum_take (fun p => min t.n.val (p.degree.val + 1) * partBytes p) l.val hi
    have b1 := take_le (fun p => min t.n.val (p.degree.val + 1) * partBytes p) l.val (i.val + 1)
    have e2 := sum_take partBytes l.val hi
    have b2 := take_le partBytes l.val (i.val + 1)
    simp only [list.relay_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, hp⟩
    subst hp
    step as ⟨d, hd⟩
    step as ⟨u, hu⟩
    have hu : u.val = min t.n.val (l.val[i.val].degree.val + 1) := by rw [hu, ← hd]; simp
    unfold capped ownBytes at *
    step with gather_inner m l x a i u hi (by omega) ok.1 (fun j hj => by have := room j hj; omega) (by rw [hu]; omega) as ⟨y, y1, y2⟩
    step as ⟨p, hp⟩
    subst hp
    step with part_bytes_spec _ ok.1 as ⟨b, hb⟩
    step as ⟨a', ha'⟩
    refine ⟨_, rfl, by dsimp only; omega, by rw [hu] at y1; dsimp only; omega, ?_⟩
    rw [y2, h3, flat_take _ _ (by simpa using hi), List.getElem_zipIdx, hu, h1, Nat.zero_add]
  · rintro it it' ⟨x, a⟩ e ⟨-, h2, h3⟩
    simp only [list.relay_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (by simp)] at h2 h3
    exact (spec_ok _).2 ⟨_, rfl, h2, h3⟩
theorem toward_inner (each v j : Usize) (sum : Array U8 32#usize) (hj : j.val < m.val.length) (ne : j.val ≠ v.val)
    (room : each.val + 32 * (if j.val < v.val then v.val - 1 else v.val) + 32 ≤ m.val[j.val]!.val.length) :
    list.relay_loop2_loop0_loop0 ⟨0#usize, 32#usize⟩ m each v sum j ⦃ r =>
      bytes r.val = xorBytes (bytes sum.val) (part j.val (fun _ => 32) (((owned m.val).getD j.val []).drop each.val) v.val) ⦄ := by
  have := umax; have := m.val[j.val]!.property
  obtain ⟨a, ea⟩ : ∃ a, a = each.val + 32 * (if j.val < v.val then v.val - 1 else v.val) := ⟨_, rfl⟩
  rw [part, total_const, List.drop_drop, ← ea, owned_at _ hj, ← bytes_drop, ← bytes_take]
  rw [← ea] at room
  unfold list.relay_loop2_loop0_loop0
  refine index_loop _ (fun i (x : Array U8 32#usize) => Xored i sum.val ((m.val[j.val]!.val.drop a).take 32) x.val) _ _ _ _ (by simp)
    (Xored.zero _ _) ?_ ?_
  · intro i it it' x hi e h
    have hi : i.val < 32 := by simpa using hi
    simp only [list.relay_loop2_loop0_loop0.body, e, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨y, hy⟩
    rw [← getElem!_pos m.val j.val hj] at hy
    have one : (UScalar.cast_fromBool .Usize (decide (v > j))).val = if j.val < v.val then 1 else 0 := by
      split <;> rename_i c <;> simp [c]
    step with Usize.sub_spec (x := v) (y := UScalar.cast_fromBool .Usize (decide (v > j))) (by rw [one]; split <;> omega) as ⟨b, hb⟩
    have hb : b.val = if j.val < v.val then v.val - 1 else v.val := by rw [hb, one]; split <;> rfl
    rw [← hb] at ea
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step with alloc.vec.Vec.index_usize_spec y f (by rw [hy]; scalar_tac) as ⟨g, hg⟩
    step as ⟨z, hz⟩
    step as ⟨u, hu⟩
    refine ⟨_, rfl, ?_⟩
    rw [hu, Array.set_val_eq]
    refine h.step (by simpa using hi) ?_
    rw [piece_at _ hi room, hz, hg, getElem!_pos x.val i.val (by simpa using hi)]
    simp only [hy, hf, hd, hc, ea]
  · intro it it' x e h
    simp only [list.relay_loop2_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.done (n := 32) sum.property (by rw [List.length_take, List.length_drop]; omega)⟩
theorem toward_spec (each v n : Usize) (hn : m.val.length = n.val) (hv : v.val < n.val)
    (room : ∀ j < m.val.length, each.val + 32 * (n.val - 1) ≤ m.val[j]!.val.length) :
    list.relay_loop2_loop0 ⟨0#usize, n⟩ m each v (Array.repeat 32#usize 0#u8) ⦃ r => bytes r.val = sumToward (owned m.val) each.val v.val ⦄ := by
  unfold list.relay_loop2_loop0
  refine index_loop _ (fun i (x : Array U8 32#usize) => bytes x.val =
    xorAll ((others i v.val).map fun j => part j (fun _ => 32) (((owned m.val).getD j []).drop each.val) v.val)) _ _ _ _ (by simp) (zero_bytes _) ?_ ?_
  · intro j it it' x hj e h
    simp only [list.relay_loop2_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    split <;> rename_i c
    · have : list.relay_loop2_loop0_loop0 ⟨0#usize, 0#usize⟩ m each v x j ⦃ r => r = x ⦄ := by
        unfold list.relay_loop2_loop0_loop0
        refine index_loop _ (fun _ y => y = x) _ _ _ _ le_rfl rfl (fun _ _ _ _ h => by simp at h) fun it it' y e h => ?_
        simp only [list.relay_loop2_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, h⟩
      simp only [bind_tc_ok]
      step with this as ⟨y, hy⟩
      exact ⟨_, rfl, by rw [hy, h, others_succ, if_pos (congrArg _ c), List.append_nil]⟩
    · have c : j.val ≠ v.val := by scalar_tac
      simp only [bind_tc_ok]
      step with toward_inner m each v j x (by omega) c (by have := room j.val (by omega); split <;> omega) as ⟨y, hy⟩
      exact ⟨_, rfl, by rw [hy, h, others_succ, if_neg c, List.map_append, List.map_singleton, xorAll_snoc]⟩
  · intro it it' x e h
    simp only [list.relay_loop2_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h, sumToward, ← hn]; simp [owned]⟩
theorem replies_spec (t : Terms) (each : Usize) (given : alloc.vec.Vec U8) (out : alloc.vec.Vec (alloc.vec.Vec U8)) (ho : out.val = [])
    (hn : m.val.length = t.n.val) (small : given.val.length < 2 ^ 60)
    (room : ∀ j < m.val.length, each.val + 32 * (t.n.val - 1) ≤ m.val[j]!.val.length) : list.relay_loop2 ⟨0#usize, t.n⟩ t.n m each given out ⦃ r =>
      owned r.val = (List.range t.n.val).map fun v => bytes given.val ++ sumToward (owned m.val) each.val v ⦄ := by
  have := umax
  unfold list.relay_loop2
  refine index_loop _ (fun i (x : alloc.vec.Vec (alloc.vec.Vec U8)) =>
    owned x.val = (List.range i).map fun v => bytes given.val ++ sumToward (owned m.val) each.val v) _ _ _ _ (by simp) (by simp [ho, owned]) ?_ ?_
  · intro v it it' x hv e h
    have lx : x.val.length = v.val := by simpa [owned] using congrArg List.length h
    simp only [list.relay_loop2.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step with toward_spec m each v t.n hn hv room as ⟨s, hs⟩
    rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) given () = ok given.slice from rfl, bind_tc_ok]
    step with concat_spec given.slice s.to_slice (by rw [show given.slice.val = given.val from rfl]; simp; omega) as ⟨y, hy⟩
    step as ⟨z, hz⟩
    refine ⟨_, rfl, ?_⟩
    rw [hz, List.range_succ, List.map_append, ← h, List.map_singleton, ← hs, ← bytes_append]
    simp [owned, hy]; rfl
  · intro it it' x e h
    simp only [list.relay_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
omit m in
theorem relay_refuses (t : Terms) (l : Slice Part) (m) (hb : t.base.val < 2 ^ 63) (ht : ¬ Valid t) : list.relay t l m = ok (.Err .Order) := by
  obtain ⟨b, e, h⟩ := spec_imp_exists (Terms.valid_spec t hb)
  rw [list.relay, e, bind_tc_ok, if_neg fun c => ht (h.1 c)]
theorem relay_spec (t : Terms) (l : Slice Part) (ht : Valid t) (hl : PartsOk l.val) : list.relay t l m ⦃ r =>
    Matches (fun a b => owned a.1.val = b.1 ∧ AreData a.2.val b.2) r (listRelayed t l.val (owned m.val)) ⦄ := by
  have := umax; have := sizes_le hl; have := capped_le t.n.val l.val
  have L0 (s : Bool) : list.relay_loop0 ⟨0#usize, m.len⟩ t.n t.f t.slots t.base t.numbers l m s ⦃ r => (r = true ↔ s = true ∧
      ∀ j, 0 ≤ j → j < m.val.length → m.val[j]!.val.length = ownBytes l.val + 32 * (t.n.val - 1)) ⦄ := by
    unfold list.relay_loop0
    refine all_loop _ (fun j => m.val[j]!.val.length = ownBytes l.val + 32 * (t.n.val - 1)) _ _ _ (by simp) ?_ ?_
    · intro j it it' x _ hj e
      have hj : j.val < m.val.length := by simpa using hj
      simp only [list.relay_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨v, hv⟩
      step with bytes_spec t l ht hl as ⟨a, b, ha, _⟩
      refine ⟨_, rfl, ?_⟩
      rw [Bool.and_eq_true, getElem!_pos m.val j.val hj, ← hv, ← ha, decide_eq_true_iff]
      exact and_congr_right fun _ => by scalar_tac
    · intro it it' x e
      simp only [list.relay_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
  have key : ((owned m.val).length = t.n.val ∧ ∀ x ∈ owned m.val, x.length = ownBytes l.val + 32 * (t.n.val - 1)) ↔
      (decide (m.len = t.n) = true ∧ ∀ j, 0 ≤ j → j < m.val.length → m.val[j]!.val.length = ownBytes l.val + 32 * (t.n.val - 1)) := by
    simp only [owned, List.forall_mem_map, List.length_map, bytes_length, decide_eq_true_iff]
    refine and_congr (by scalar_tac) ⟨fun a j _ hj => by rw [getElem!_pos m.val j hj]; exact a _ (List.getElem_mem hj), fun a x hx => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simpa [hj] using a j (by omega) hj
  unfold list.relay listRelayed
  have := ht.small
  step as ⟨valid, hv⟩
  rw [if_pos (hv.2 ht)]
  step with sizes_spec l hl as ⟨each, _, he, _⟩
  step with L0 as ⟨good, hg⟩
  rw [← key] at hg
  split <;> rename_i c
  swap
  · rw [if_neg (by rwa [← hg])]; exact (spec_ok _).2 rfl
  rw [if_pos (hg.1 c)]
  obtain ⟨hn, room⟩ := key.1 (hg.1 c)
  have hn : m.val.length = t.n.val := by simp at hn; scalar_tac
  step with sizes_spec l hl as ⟨_, b, _, hb⟩
  step as ⟨i, hi⟩
  step with gather_spec m t l (.with_capacity _ i) rfl hl hn (fun j hj => by have := room j (by omega) hj; omega) as ⟨given, g1, g2⟩
  step with open_spec t l given.deref ht hl (by simp [g1]) as ⟨r, hr⟩
  rw [deref_val, g2] at hr
  generalize openParts t l.val _ = y at hr ⊢
  rcases r with ⟨slots, all⟩ | why <;> rcases y with y | y
  · exact hr.elim
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Except.map, uncurry_apply_pair]
    step with replies_spec m t each given (.with_capacity _ t.n) rfl hn (by omega) (fun j hj => by have := room j (by omega) hj; omega) as ⟨out, ho⟩
    exact ⟨by rw [ho, g2, he], hr.1⟩
  · simpa [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      Matches, Except.map] using hr
  · exact hr.elim

end Refine.LargeEngine.Proof.Pairs
