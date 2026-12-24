import Refine.RimeStamped.Proof.BatchBegin
import Refine.RimeStamped.Proof.Content
import Refine.RimeStamped.Proof.ContentBytes
/-! # batch.rs: the Commit and Bind values, and the Sign requests -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Batch
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Mldsa87.Encoding Sess
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {S : SignerSet (G φ κ)} {y : group.Group} {g : Group (G φ κ)}

theorem ne_gid (a b : Array U8 64#usize) : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok (decide (dig a ≠ dig b)) := by
  rw [array_ne]; congr 2
  exact propext (not_congr (Iff.trans ⟨fun h => by rw [h], Aeneas.Std.Array.ext _ _⟩ dig_inj))
theorem commit_parts (hρ : ρ ∈ served) (c : Dig × Wh ρ × Dig) : (commitBytes c).take 64 = c.1.bytes ∧
    ((commitBytes c).drop 64).take (2560 * ρ.K + 4608 * ρ.m) = totalBytes c.2.1 ∧
    (commitBytes c).drop (64 + (2560 * ρ.K + 4608 * ρ.m)) = c.2.2.bytes := by
  have := totalBytes_length hρ c.2.1
  rw [commitBytes]
  exact ⟨by rw [List.append_assoc, List.take_left' (length_B _)], by
    rw [List.append_assoc, List.drop_left' (length_B _), List.take_left' this], List.drop_left' (by rw [List.length_append, length_B, this])⟩
theorem commit_iff (hρ : ρ ∈ served) (b : Bytes) :
    (∃ c : Dig × Wh ρ × Dig, b = commitBytes c) ↔ b.length = 128 + (2560 * ρ.K + 4608 * ρ.m) := by
  refine ⟨fun ⟨c, e⟩ => by simp only [e, commitBytes, List.length_append, length_B, totalBytes_length hρ]; omega, fun h => ?_⟩
  obtain ⟨x, hx⟩ := totalBytes_of hρ ((b.drop 64).take (2560 * ρ.K + 4608 * ρ.m)) (by simp; omega)
  refine ⟨⟨fix 64 b, x, fix 64 (b.drop (64 + (2560 * ρ.K + 4608 * ρ.m)))⟩, ?_⟩
  rw [commitBytes, hx, bytes_fix _ (by omega), bytes_fix_self _ (by simp; omega), ← List.drop_drop,
    List.append_assoc, List.take_append_drop, List.take_append_drop]
/-- The strings f 0, .., f (t - 1) in a row are those of the signers. -/
theorem flat_range {f : ℕ → Bytes} {e : Fin ρ.n → Bytes} (h : ∀ m (hm : m < (listOf S.1).length), f m = e (listOf S.1)[m]) :
    (List.range ρ.t).flatMap f = (listOf S.1).flatMap e := by
  rw [List.flatMap_def, List.flatMap_def]; congr 1
  exact List.ext_getElem (by simp [count S]) fun m h1 h2 => by simpa using h m (by simpa using h2)
theorem listed_length (hρ : ρ ∈ served) (c : Stamped.Batch ρ) : (listedBytes S c).length = 64 * ρ.t + (2560 * ρ.K + 4608 * ρ.m) := by
  rw [listedBytes, List.length_append, totalBytes_length hρ, members_eq, List.length_flatMap]
  simp [length_B, count S, mul_comm]

variable [rime.Ext]
theorem committed_spec (hy : Keyed O y g) {x : batch.Batch} {hd} (hx : IsBegun g x S hd) (v : Slice (alloc.vec.Vec U8)) :
    batch.Batch.committed x y v ⦃ r => OnValues S v r (fun _ b => ∃ c : Dig × Wh ρ × Dig, b = commitBytes c)
      (∀ c : Fin ρ.n → Dig × Wh ρ × Dig, (∀ j ∈ S.1, entry v.val (listOf S.1) j = commitBytes (c j)) →
        Gives r fun z => Each z.2.val (listOf S.1) (fun j => (c j).2.2.bytes) ∧
          IsListed g z.1 S hd ⟨fun j => (c j).1, totalOf S fun j => (c j).2.1⟩) ⦄ := by
  have hρ := hy.row.mem
  obtain ⟨-, tn, n5, -, -, K33, -, m48, -⟩ := sizes ρ hρ
  have := big
  unfold batch.Batch.committed
  rw [ne_gid, hx.gid, hy.gid]
  simp only [ne_eq, not_true_eq_false, decide_false, bind_tc_ok, Bool.false_eq_true, if_false]
  refine spec_bind (total_len_spec hy.row) fun len hlen => ?_
  step as ⟨i, hi⟩
  refine after_sized _ (by rw [deref_val]; exact hx.signers) v i (fun _ b => by rw [commit_iff hρ, hi, hlen]) _ (fun e => residual e) fun c1 hv => ?_
  let I (k : ℕ) (s : alloc.vec.Vec U8 × alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (alloc.vec.Vec U8)) : Prop :=
    (bytes s.1.val = (List.range k).flatMap (fun m => (bytes (v.val[m]!).val).take 64) ∧ s.1.val.length = 64 * k) ∧
      Kept (fun m a => bytes a.val = ((bytes (v.val[m]!).val).drop 64).take len.val) k s.2.1.val ∧
      Kept (fun m a => bytes a.val = (bytes (v.val[m]!).val).drop (64 + len.val)) k s.2.2.val
  unfold batch.Batch.committed_loop
  refine spec_bind (index_loop _ I (I ρ.t) _ _ _ (by simp) ⟨by simp, by simp [Kept], by simp [Kept]⟩ ?_ ?_) ?_
  · rintro m it it' ⟨l, all, next⟩ hm e ⟨⟨a1, a2⟩, b, c⟩
    have hm : m.val < ρ.t := by simpa [c1] using hm
    have len' := hv _ hm
    have b1 := b.1; have c1' := c.1
    dsimp only at a1 a2 b1 c1'
    unfold batch.Batch.committed_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine spec_bind (slice_index _ m (by omega)) fun w hw => ?_
    rw [← hw] at len'
    step as ⟨s, hs⟩
    step as ⟨l1, hl1⟩
    refine spec_bind (slice_index _ m (by omega)) fun w1 hw1 => ?_
    obtain rfl : w1 = w := hw1.trans hw.symm
    step as ⟨j, hj⟩
    step as ⟨s1, hs1⟩
    step as ⟨v2, hv2⟩
    step as ⟨all1, h1⟩
    refine spec_bind (slice_index _ m (by omega)) fun w2 hw2 => ?_
    obtain rfl : w2 = w1 := hw2.trans hw.symm
    step as ⟨j1, hj1⟩
    step as ⟨s2, hs2⟩
    step as ⟨v4, hv4⟩
    step as ⟨next1, h2⟩
    refine ⟨_, rfl, ⟨?_, ?_⟩, h1 ▸ b.push ?_, h2 ▸ c.push ?_⟩
    · rw [hl1, bytes_append, a1, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← hw, hs]; simp [bytes]
    · rw [hl1, List.length_append, a2, hs]; simp; omega
    · rw [hv2, hs1, ← hw, hj]; simp [List.slice, bytes]
    · rw [hv4, hs2, ← hw, hj1]; simp [bytes]
  · rintro it it' ⟨l, all, next⟩ e h
    unfold batch.Batch.committed_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [c1] using h⟩
  rintro ⟨l, all, next⟩ ⟨⟨a1, a2⟩, b, c⟩
  dsimp only at a1 a2 b c ⊢
  have ok' : ∀ j : Fin ρ.n, ∃ c : Dig × Wh ρ × Dig, j ∈ S.1 → entry v.val (listOf S.1) j = commitBytes c := fun j => by
    by_cases hj : j ∈ S.1
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((mem_listOf ..).2 hj)
      obtain ⟨z, e⟩ := (commit_iff hρ (bytes (v.val[m]!).val)).2 (by rw [Rust.bytes_length, hv m (count S ▸ hm), hi, hlen])
      exact ⟨z, fun _ => (entry_at c1 hm).trans e⟩
    · exact ⟨⟨0, ⟨fun _ _ => 0, fun _ _ => 0⟩, 0⟩, fun c => absurd c hj⟩
  choose c₀ h₀ using ok'
  have parts (c : Fin ρ.n → Dig × Wh ρ × Dig) (h : ∀ j ∈ S.1, entry v.val (listOf S.1) j = commitBytes (c j)) m (hm : m < (listOf S.1).length) :=
    ((entry_at c1 hm).symm.trans (h _ (mem_at hm))).symm ▸ commit_parts hρ (c (listOf S.1)[m])
  refine spec_bind (total_spec (S := S) hy.row _ (x := fun j => (c₀ j).2.1) (by
    rw [deref_val]
    exact map_eq (f := fun x : alloc.vec.Vec U8 => bytes x.val) b.1 fun m hm => by
      rw [b.2 m (count S ▸ hm), hlen, (parts c₀ h₀ m hm).2.1])) fun t ht => ?_
  have tl : t.val.length = 2560 * ρ.K + 4608 * ρ.m := by rw [← Rust.bytes_length, ht, totalBytes_length hρ]
  refine spec_bind (Rust.extend_spec _ _ (by rw [deref_val]; omega)) fun l1 hl1 => (spec_ok _).2 fun z hz => ⟨_, rfl, ?_, hx, ?_⟩
  · exact map_eq (f := fun x : alloc.vec.Vec U8 => bytes x.val) c.1 fun m hm => by rw [c.2 m (count S ▸ hm), hlen, (parts z hz m hm).2.2]
  · have same : totalOf S (fun j => (c₀ j).2.1) = totalOf S fun j => (z j).2.1 := by
      have (j) (hj : j ∈ S.1) : (c₀ j).2.1 = (z j).2.1 :=
        totalBytes_inj ((commit_parts hρ _).2.1.symm.trans (((h₀ j hj).symm.trans (hz j hj)) ▸ (commit_parts hρ _).2.1))
      unfold totalOf
      congr 1 <;> funext k i <;> congr 2 <;> exact Finset.sum_congr rfl fun j hj => by dsimp only; rw [this j hj]
    rw [hl1, bytes_append, deref_val, ht, same, a1, listedBytes, members_eq, flat_range (e := fun j => (z j).1.bytes) fun m hm => (parts z hz m hm).1]
theorem bind_spec (hρ : ρ ∈ served) {x : batch.Listed} {hd c} (hx : IsListed g x S hd c) :
    batch.Listed.bind x ⦃ out => Each out.val (listOf S.1) fun j => (hd j).bytes ++ listedBytes S c ⦄ := by
  obtain ⟨-, tn, n5, -, -, K33, -, m48, -⟩ := sizes ρ hρ
  have := big
  have l := listed_length (S := S) hρ c
  rw [← hx.listed, Rust.bytes_length] at l
  unfold batch.Listed.bind
  refine spec_mono (requests_spec _ (by rw [deref_val]; exact hx.b.handles) _ (by rw [deref_val]; omega)) fun r h => ?_
  rwa [deref_val, hx.listed] at h
theorem bound_spec (hX : Computes φ O) (hy : Keyed O y g) {x : batch.Listed} {hd c} (hx : IsListed g x S hd c) (v : Slice (alloc.vec.Vec U8)) :
    batch.Listed.bound x y v ⦃ r =>
    let sd (j : Fin ρ.n) : Seed := fix 48 (entry v.val (listOf S.1) j)
    OnValues S v r (fun _ b => b.length = 48) <| OnValues S v r (fun j _ => (hs O (.commit g.gid j (sd j))).1 = c.cms j)
      (Gives r (IsReady O g · S hd c sd)) ⦄ := by
  obtain ⟨-, tn, n5, -⟩ := sizes ρ hy.row.mem
  have := big
  obtain ⟨sd, hsd'⟩ : ∃ sd : Fin ρ.n → Seed, ∀ j, fix 48 (entry v.val (listOf S.1) j) = sd j := ⟨_, fun _ => rfl⟩
  simp only [hsd']
  unfold batch.Listed.bound
  rw [ne_gid, hx.b.gid, hy.gid, hy.row.form]
  simp only [ne_eq, not_true_eq_false, decide_false, bind_tc_ok, Bool.false_eq_true, if_false, ne_of_eq params.Form.Insts.CoreCmpPartialEqForm (form_eq _ _), decide_true, Bool.not_true]
  refine after_sized _ (by rw [deref_val]; exact hx.b.signers) v _ (fun _ _ => .rfl) _ (fun e => residual e) fun c1 hv => ?_
  unfold batch.Listed.bound_loop
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U8) => bytes s.val = (List.range k).flatMap (fun m => bytes (v.val[m]!).val) ∧
    s.val.length = 48 * k) (fun s => bytes s.val = (List.range ρ.t).flatMap fun m => bytes (v.val[m]!).val) _ _ _ (by simp) (by simp) ?_ ?_)
    fun sds hsd => ?_
  · rintro m it it' s hm e ⟨a1, a2⟩
    have hm : m.val < ρ.t := by simpa [c1] using hm
    have len : (v.val[m.val]!).val.length = 48 := hv _ hm
    unfold batch.Listed.bound_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine spec_bind (slice_index _ m (by omega)) fun w hw => spec_bind (Rust.extend_spec _ _ (by rw [deref_val, hw]; omega)) fun s' h' =>
      (spec_ok _).2 ⟨_, rfl, ?_, by rw [h', List.length_append, deref_val, hw]; omega⟩
    rw [h', bytes_append, deref_val, hw, a1, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  · rintro it it' s e h
    unfold batch.Listed.bound_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [c1] using h.1⟩
  have e : bytes sds.val = (listOf S.1).flatMap fun j => (sd j).bytes := by
    rw [hsd, flat_range (e := fun j => (sd j).bytes) fun m hm => ?_]
    dsimp only
    rw [← hsd', entry_at c1 hm, bytes_fix_self _ (by rw [Rust.bytes_length]; exact hv m (count S ▸ hm))]
  refine spec_bind (opened_batch_spec (q' := ⟨sd, 0, [], []⟩) hX hy _ hx.b.set _ _ (by rw [deref_val]; exact hx.listed) (by rwa [deref_val])) ?_
  rintro ⟨dg, failed⟩ ⟨h1, h2⟩
  dsimp only at h2 ⊢
  have key (r : Res batch.Ready) (next : Prop) : OnValues S v r (fun j _ => (hs O (.commit g.gid j (sd j))).1 = c.cms j) next ↔
      ((listOf S.1).find? fun j => decide ((hs O (.commit g.gid j (sd j))).1 ≠ c.cms j)).elim next fun j => Refuses r (.party (j.val + 1)) := by
    have heard : ¬ ∃ b ∈ v.val, b.val = [] := fun ⟨b, hb, e⟩ => by
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hb
      have := hv m (c1 ▸ hm)
      rw [getElem!_pos v.val m hm, e] at this; cases this
    rw [OnValues, if_neg (not_not.2 c1), judging]
    simp only [if_neg heard, Option.map_id']
    rw [show naming _ _ = ((listOf S.1).find? fun j =>
      decide ((hs O (.commit g.gid j (sd j))).1 ≠ c.cms j)).map fun j => .party (j.val + 1) by
      unfold naming; congr 2; exact funext fun _ => decide_eq_decide.2 .rfl]
    cases (listOf S.1).find? fun j => decide ((hs O (.commit g.gid j (sd j))).1 ≠ c.cms j) <;> rfl
  refine spec_mono (P₀ := fun r => ((listOf S.1).find? fun j => decide ((hs O (.commit g.gid j (sd j))).1 ≠ c.cms j)).elim
    (Gives r (IsReady O g · S hd c sd)) fun j => Refuses r (.party (j.val + 1))) ?_ fun r h => by
      obtain rfl : sd = fun j => fix 48 (entry v.val (listOf S.1) j) := (funext hsd').symm
      exact (key r _).2 h
  revert h2
  cases (listOf S.1).find? fun j => decide ((hs O (.commit g.gid j (sd j))).1 ≠ c.cms j) with
  | none => exact fun h2 => spec_ite (fun _ => (spec_ok _).2 ⟨_, rfl, hx, e, h1⟩) fun z => absurd ((UScalar.eq_equiv ..).2 h2) z
  | some j => exact fun h2 => spec_ite (fun z => by rw [z] at h2; cases h2) fun _ => (spec_ok _).2 ⟨_, rfl, congrArg MaskedForm.Tie.Why.party h2⟩
theorem plain_spec (hr : IsRow y.row ρ) (x : batch.Listed) (salt ctx msg) : batch.Listed.sign_plain x y salt ctx msg ⦃ r => Refuses r .refused ⦄ := by
  unfold batch.Listed.sign_plain
  rw [ne_gid, hr.form]
  simp only [bind_tc_ok, ne_of_eq params.Form.Insts.CoreCmpPartialEqForm (form_eq _ _), reduceCtorEq, decide_false, Bool.not_false, if_true, ite_self]
  exact (spec_ok _).2 ⟨_, rfl, rfl⟩
end Rime.Mldsa87.StampedTie.Batch
