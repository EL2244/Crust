import Refine.Pingo.Proof.Bound.Frame
/-! # Answer -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Bound
variable {Γ : Family} [Keys] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)

set_option linter.unusedSectionVars false

/-- The plain step on the inner pool, with block b in the state kept. -/
def rest (K : Signer Γ) (O : Outside) (x : Pool) (tr : Bytes) (m : List Roots) (b : ℕ) (kept : Block) (request : Bytes) : P (Bytes × Held) := do
  match ← ends (Pingo.blocking (fun y tr r b => K.answer O y tr r b) request (.ready { x with blocks := x.blocks.set b kept } tr m)) with
  | (.ok out, _) => pure (out, .used)
  | (.error e, _) => throw e
theorem closes {f request} {x : Pool} {tr m b y} (e : Pingo.blocking f request (.ready x tr m) = some y)
    (hb : request.length < 2 ∨ number (request.take 2) = b) : Pingo.close b y.2 = .ready { x with blocks := x.blocks.set b .used } tr m := by
  simp only [Pingo.blocking] at e
  split_ifs at e with c1 c2
  any_goals cases e; rfl
  obtain ⟨z, -, e⟩ := Option.map_eq_some_iff.1 e
  rw [hb.resolve_left c1] at e
  rcases z with z | z <;> cases e <;> simp [Pingo.close]
theorem split_spec (s : Slice U8) : core.slice.Slice.split_last_chunk 32#usize s ⦃ o => o.elim (s.val.length < 32)
    fun y => 32 ≤ s.val.length ∧ y.1.val = s.val.take (s.val.length - 32) ∧ y.2.val = s.val.drop (s.val.length - 32) ⦄ := by
  unfold core.slice.Slice.split_last_chunk
  split
  · rename_i h
    have h : 32 ≤ s.val.length := h
    simp only [spec_ok, Option.elim_some, arrayAt_val, part_val, List.drop_zero]
    exact ⟨h, by simp, List.take_of_length_le (by simp; omega)⟩
  · rename_i h; simpa using h
theorem concat_spec (hw : Words64) (a b : Slice U8) (h : a.val.length + b.val.length < 2 ^ 40) :
    alloc.slice.Slice.concat (Slice.Insts.AllocSliceConcatTVec core.clone.CloneU8 (Shared0T.Insts.CoreBorrowBorrow (Slice U8)))
      (Array.make 2#usize [a, b]).to_slice ⦃ v => v.val = a.val ++ b.val ⦄ := by
  have := hw.max
  have cl (s : Slice U8) : Slice.clone core.clone.CloneU8.clone s = ok s := by
    obtain ⟨s', e, g⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) fun _ _ => rfl)
    rw [e, g]
  simp only [alloc.slice.Slice.concat, Slice.Insts.AllocSliceConcatTVec.concat]
  rw [show (Array.make 2#usize [a, b]).to_slice.val = [a, b] by simp]
  simp only [alloc.slice.joined, Shared0T.Insts.CoreBorrowBorrow.borrow, bind_tc_ok, cl, List.append_nil]
  rw [dif_pos (by rw [List.length_append]; omega)]
  simp

include c
theorem rest_runs {p pool ready x tr m h} (st : Stands K O live key p (.ready x tr m, h)) (hp : p.plain.stage = .Ready pool ready) {b : Usize} {u q s1}
    (t : Took K O p pool x tr h b.val u q s1) (ne : h[b.val]! ≠ .used) {u' kept} (hu : @BlockIs Γ K O x.pid tr b.val loose u' kept)
    (req : Slice U8) (hb : req.val.length < 2 ∨ number ((bytes req.val).take 2) = b.val) (v : alloc.vec.Vec _) (hv : v.val = s1.val) (s) :
    Runs (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice session.Block) q.blocks b >>= fun (_, back) =>
        session.bound.answered { p.plain with stage := .Ready { q with blocks := back u' } ready } p.late req >>= fun (out, p1) =>
        session.Pool.close p1 b >>= fun p2 => ok (out, { p with plain := p2, blocks := v }))
      (rest K O x tr m b.val kept (bytes req.val) s).run fun r y => Gave (Stands K O live key) r (next x tr m h b.val y) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := parts st hp
  have := t.lt; have := t.inner
  refine Runs.step ?_
  step as ⟨z, _, hback⟩
  obtain ⟨z, back⟩ := z
  have ins : @Pingo.Stands Γ K O live loose key { p.plain with stage := .Ready { q with blocks := back u' } ready }
      (.ready { x with blocks := x.blocks.set b.val kept } tr m) :=
    ⟨a1, a2, @RootedIs.put Γ _ loose K O tr q x b.val t.rooted t.lt u' kept hu (.inr (t.ahead ne)) _ (by simp [show back = _ from hback]), a4,
      a5.1, a5.2.1, fun a => ⟨by have := (a5.2.2 a).1; unfold KappaIs at this ⊢; dsimp only; rw [t.kappa]; exact this, (a5.2.2 a).2⟩⟩
  simp only [session.bound.answered, a6, Bool.false_eq_true, if_false, rest, run_bind, run_ends, Option.bind_eq_bind,
    Option.bind_map]
  refine Runs.bind (@Pingo.answer_step Γ _ loose _ _ _ _ c _ _ ins req rfl) ?_
  rintro ⟨out, p1⟩ y e ⟨g1, g2⟩
  have cl := @Pingo.close_step Γ _ loose _ _ _ _ c _ _ g2 b
  rw [closes e (by rwa [bytes_length]), List.set_set] at cl
  have fin (p2) (g : @Pingo.Stands Γ K O live loose key p2 (.ready { x with blocks := x.blocks.set b.val .used } tr m)) :
      Stands K O live key { p with plain := p2, blocks := v } (.ready { x with blocks := x.blocks.set b.val .used } tr m, h.set b.val .used) :=
    ⟨g, a6, wait_none a7, (t.fails st hp hv).2.2.2⟩
  obtain ⟨y, s0⟩ := y
  rcases y with a | o <;> exact Runs.some (spec_bind cl fun p2 g => (spec_ok _).2 ⟨g1, a6 ▸ fin p2 g⟩)

theorem answer_step {p s} (h : Stands K O live key p s) (x : Slice U8) :
    Runs (session.bound.Pool.answer p x) (blocking (answer K O) (bytes x.val) s) (Gave (Stands K O live key)) := by
  unfold session.bound.Pool.answer
  rw [arc_deref, bind_tc_ok]
  split <;> try exact unready h (by simp [*]) _ _
  rename_i pool ready hp
  obtain ⟨y, tr, m, hs, rfl⟩ := ready_of h hp
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine frame c h hp x _ _ rfl _ (fun e q s1 r => ⟨_, rfl, by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]⟩) ?_
  intro b u q s1 r l2 hb l t
  have no (e : Abort) : Runs (ok (.Err e, moved p q ready ⟨s1⟩)) (some (.error e)) fun r z => Gave (Stands K O live key) r (next y tr m hs b.val z) :=
    Runs.ok ⟨rfl, t.fails h hp rfl⟩
  have l2' : 2 ≤ (bytes x.val).length := by rwa [bytes_length]
  have all : two b.val ++ (bytes x.val).drop 2 = bytes x.val := by
    have := le_number ((bytes x.val).take 2)
    rw [List.length_take_of_le l2'] at this
    rw [hb, two, this, List.take_append_drop]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, answer, run_bind, run_get, Option.bind_eq_bind, Option.bind_some, all]
  refine (number_reads l).bind (fun k r2 k' s2 _ ⟨ek, _⟩ _ _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact no _
  subst ek
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have hu := t.held
  generalize hz : hs[b.val]! = z at hu
  cases u <;> cases z <;> first | exact hu.elim | exact no _ | skip
  · rename_i ct k0 ct' k0'
    obtain ⟨na, rfl, rfl⟩ := hu
    simp only [run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i e
      rw [if_pos (congrArg _ e)]
      simp only [run_pure, Option.bind_some]
      have := rest_runs c h hp t (by rw [hz]; nofun) (u' := .Approved ct) (kept := .approved (bytes ct.val)) ⟨na, rfl⟩ x (.inr hb.symm) ⟨s1⟩ rfl s2
      rw [rest, run_bind] at this
      exact this
    · rename_i e
      rw [if_neg fun g => e (by scalar_tac)]
      exact no _
  rename_i sl pv masked leaf
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := hu
  have lx : ((bytes x.val).drop 2).length = x.val.length - 2 := by rw [List.length_drop, bytes_length]
  have l2 : 2 ≤ x.val.length := l2
  simp only [run_bind, run_need, Option.bind_eq_bind, Option.bind_some, lx]
  refine Runs.step (spec_mono (split_spec x) fun o ho => ?_)
  rcases o with _ | ⟨pl, salt⟩
  · rw [if_neg (by have : x.val.length < 32 := ho; omega)]
    simp only [core.option.Option.ok_or, bind_tc_ok, branch_err, residual_err]; exact no _
  obtain ⟨o1, o2, o3⟩ := ho
  dsimp only at o2 o3
  rw [if_pos (by omega), show x.val.length - 2 - 30 = x.val.length - 32 by omega, ← bytes_take, ← bytes_drop, ← o2, ← o3]
  simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, uncurry_apply_pair, (parts h hp).1, Option.bind_eq_bind,
    Option.bind_some, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, ct.open, ct.open_slice, Nm.full_index]
  refine Runs.step (spec_mono (c.set_spec K.j key.place c.isKey.set.2) fun party hq => ?_)
  refine Runs.step (spec_mono (input_spec c.words q.pid _ (by simp)) fun nm hn => ?_)
  have en : bytes nm.val = input y.pid [b.val, K.party K.j] := by rw [hn, ← hq, t.pid]; simp [nats]
  have ln : nm.val.length = 68 := by
    have := congrArg List.length hn; simpa [input, two] using this
  refine Runs.step (spec_mono (leaf_spec c.laws c.words _ sl.kept.k salt _ (by simp [Short, ln]) (by rw [show loose.leaf = Signer.sizes.take 258 from rfl] at u4; simp [u4, sizes_length])) fun a ha => ?_)
  refine Runs.step (spec_mono (equal_spec _ _ (by simp)) fun op ho => ?_)
  have l32 : (bytes salt.val).length = 32 := by simp
  have ek : sl.kept.k.val = pv.k := by
    obtain ⟨v, -, e⟩ := spec_imp_exists (concat_spec c.words salt.to_slice sl.rest.val.deref (by
      have := congrArg List.length u2; simp at this ⊢; omega))
    exact (u1 v _ l32 (by rw [e, bytes_append, to_slice_val, deref_val, u2])).2.2.1
  rw [to_slice_val, to_slice_val, ha, deref_val, deref_val, en, ek, show bytes sl.leaf.val = List.ofFn leaf by
    rw [← u5, dig, ofFn_fixed _ _ (by simp)]] at ho
  have pass : ¬ (op &&& sl.good.val = 0#u8) ↔ ∃ v ∈ masked, leafName (input y.pid [b.val, K.party K.j]) pv.k (bytes salt.val) v = List.ofFn leaf := by
    rw [show (op &&& sl.good.val = 0#u8) ↔ op.val &&& sl.good.val.val = 0 from by rw [← UScalar.val_and]; scalar_tac, ho]
    rcases masked with _ | v
    · simp [show sl.good.val.val = 0 from u6]
    · rw [u6.2, u6.1]
      simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
      split <;> rename_i g
      · exact iff_of_true (by decide) g
      · exact iff_of_false (by decide) g
  split
  · rename_i e
    rw [if_neg (mt pass.2 (not_not.2 e))]; exact no _
  rename_i e
  rw [if_pos (pass.1 e)]
  simp only [run_pure, Option.bind_some]
  refine Runs.step (spec_mono (concat_spec c.words _ _ (by have := congrArg List.length u2; simp at this ⊢; omega)) fun v hv => ?_)
  suffices g : _ by
    have := rest_runs c h hp t (by rw [hz]; nofun) (u' := .Proved { sl.kept with proof := v })
      (kept := .proved { pv with proof := bytes salt.val ++ pv.proof })
      (u1 v _ l32 (by rw [hv, bytes_append, to_slice_val, deref_val, u2])) pl g ⟨s1⟩ rfl s2
    rw [rest, run_bind] at this
    exact this
  by_cases g : pl.val.length < 2
  · exact .inl g
  · rw [hb, o2, bytes_take, List.take_take, min_eq_left (by rw [o2, List.length_take] at g; omega)]; exact .inr rfl

end Bound
end Refine.Pingo
