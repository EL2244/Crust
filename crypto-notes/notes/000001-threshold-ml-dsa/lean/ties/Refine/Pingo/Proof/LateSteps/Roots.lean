import Refine.Pingo.Proof.LateSteps.Roots.Tree
import Refine.Pingo.Proof.LateSteps.Roots.Ahead
/-! # Roots, Ready, Echo and work ahead -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Late
open Refine.Pingo.Bound (Kind Wait Free State)
open Refine.Pingo.Bound (others stands_iff)
attribute [local instance] kind
variable {Γ : Family} [Keys] [Wait] {key : key.Key} {K : Signer Γ} {O : Outside} {D : Draws} {live}
set_option linter.unusedSectionVars false
theorem xor_loop (want g : zeroize.Zeroizing (Std.Array U8 32#usize)) :
    session.bound.late.Pool.echoed_loop0_loop0 ⟨0#usize, 32#usize⟩ want g ⦃ r => bytes r.val.val = Bound.xor (bytes want.val.val) (bytes g.val.val) ⦄ := by
  unfold session.bound.late.Pool.echoed_loop0_loop0
  refine index_loop _ (fun k (v : zeroize.Zeroizing (Std.Array U8 32#usize)) => ∀ j < 32,
    v.val.val[j]! = if j < k then want.val.val[j]! ^^^ g.val.val[j]! else want.val.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' v hi e q
    have hi : i.val < 32 := by simpa using hi
    simp only [session.bound.late.Pool.echoed_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, Cm.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step with Mldsa.read_spec g.val i (by simpa using hi) as ⟨a, ha⟩
    step with Mldsa.read_spec v.val i (by simpa using hi) as ⟨d, hd⟩
    simp only [lift, bind_tc_ok]
    step as ⟨z, hz⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    dsimp only
    by_cases e : j = i.val
    · subst e
      rw [hz, if_pos (by omega), hd, ha, q _ hj, if_neg (by omega), getElem!_pos _ _ (by simpa using hj)]; simp
    · rw [hz, Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), ← List.getElem!_eq_getElem?_getD, q j hj]
      exact if_congr (by omega) rfl rfl
  · rintro it it' v e q
    simp only [session.bound.late.Pool.echoed_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, List.ext_getElem (by simp [Bound.xor]) fun i h1 h2 => ?_⟩
    have hi : i < 32 := by simpa using h1
    have := q i hi
    rw [if_pos (by simpa using hi), getElem!_pos _ _ (by simpa using hi), getElem!_pos _ _ (by simpa using hi), getElem!_pos _ _ (by simpa using hi)] at this
    simp only [Bound.xor, bytes, List.getElem_map, List.getElem_zipWith, this]
    refine Fin.ext ?_
    simp only [byte_val, UScalar.val_xor]
    rw [Fin.xor_val_of_two_pow (w := 8)]; rfl

variable (c : Ctx key K O live)
include c
theorem tag_spec (o i j : Place Γ) (x y z : Usize) (tr : Digest) (hx : x.val = o) (hy : y.val = K.party i) (hz : z.val = K.party j) :
    session.bound.late.tag key x tr y z ⦃ g => bytes g.val.val = tag K o (bytes tr.val) i j ⦄ := by
  unfold session.bound.late.tag
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.new]
  step with input_spec c.words tr as ⟨v, hv⟩
  step with c.pairs_spec o _ hx as ⟨a, ha⟩
  step with pair_spec c o _ hx as ⟨g, hg⟩
  have nm : Named (Rust.toStr "pingo/echo") "pingo/echo" := ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
  step with one_spec nm a g as ⟨t, ht⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair, core.array.Array.index_mut,
    core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.SliceIndexRangeFullSlice.index_mut]
  step with Mldsa.squeeze_spec t _ ht as ⟨t', w, h1, h2, h3⟩
  rw [Glaze.back_val _ _ (by simpa using h1), h2]
  simp [tag, Signer.ofPair, ha, hg, hv, nats, hy, hz]
theorem tags_spec (r : session.Ready) (out : alloc.vec.Vec U8) (ho : out.val = []) :
    session.bound.late.Pool.tags_loop ⟨0#usize, key.set.len⟩ r key.group key.set key.place key.seeds key.pairs key.turns out ⦃ r' w =>
      r' = r ∧ bytes w.val = (others K).flatMap fun p => tag K p (bytes r.tr.val) K.j p ⦄ := by
  have pl := c.isKey.set.2
  have ls : key.set.val.length = Γ.row.T := c.set.1
  have f := c.facts
  have big := @usize_big
  let g (p : Place Γ) : Bytes := if p ≠ K.j then tag K p (bytes r.tr.val) K.j p else []
  have eg : ((others K).flatMap fun p => tag K p (bytes r.tr.val) K.j p) = (List.finRange _).flatMap g := by
    unfold Bound.others
    generalize List.finRange _ = l
    induction l with
    | nil => rfl
    | cons a l ih => by_cases q : a = K.j <;> simp [g, q, List.filter_cons] at ih ⊢ <;> exact ih
  rw [eg]
  unfold session.bound.late.Pool.tags_loop
  refine index_loop _ (fun k (w : alloc.vec.Vec U8) => bytes w.val = ((List.finRange _).take k).flatMap g ∧ w.val.length ≤ 32 * k) _ _ _ _ (by simp)
    ⟨by simp [ho], by simp [ho]⟩ ?_ ?_
  · rintro i it it' w hi e ⟨h1, h2⟩
    have hi : i.val < Γ.row.T := by simpa [ls] using hi
    have nx : ((List.finRange _).take (i.val + 1)).flatMap g = bytes w.val ++ g ⟨i.val, hi⟩ := by
      rw [List.take_succ_eq_append_getElem (by simpa using hi), List.flatMap_append, ← h1]; simp
    simp only [session.bound.late.Pool.tags_loop.body, e, bind_tc_ok, uncurry_apply_pair, nx]
    split
    · have ne : (⟨i.val, hi⟩ : Place Γ) ≠ K.j := fun q => by have := congrArg Fin.val q; scalar_tac
      step with c.set_spec K.j _ pl as ⟨party, hp⟩
      step with c.set_spec ⟨i.val, hi⟩ i rfl as ⟨z, hz⟩
      step with tag_spec c ⟨i.val, hi⟩ K.j ⟨i.val, hi⟩ i party z r.tr rfl hp hz as ⟨y, hy⟩
      simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Nm.full_index, bind_tc_ok]
      step as ⟨v1, hv⟩
      exact ⟨_, rfl, by simp [hv, hy, g, ne], by simp [hv]; omega⟩
    · have eq : (⟨i.val, hi⟩ : Place Γ) = K.j := Fin.ext (by scalar_tac)
      exact (spec_ok _).2 ⟨_, rfl, by simp [g, eq], by omega⟩
  · rintro it it' w e ⟨h1, -⟩
    simp only [session.bound.late.Pool.tags_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, by rw [h1, List.take_of_length_le (by simp [ls])]⟩
theorem sum_spec (r : session.Ready) : session.bound.late.Pool.echoed_loop0 ⟨0#usize, key.set.len⟩ r key.group key.set key.place key.seeds key.pairs key.turns
    ⟨Array.repeat 32#usize 0#u8⟩ ⦃ r' w =>
      r' = r ∧ bytes w.val.val = (others K).foldl (fun s p => Bound.xor s (tag K p (bytes r.tr.val) p K.j)) (.replicate 32 0) ⦄ := by
  have pl := c.isKey.set.2
  have ls : key.set.val.length = Γ.row.T := c.set.1
  rw [Bound.fold_others]
  generalize eg : (fun (s : Bytes) (p : Place Γ) => if p ≠ K.j then Bound.xor s (tag K p (bytes r.tr.val) p K.j) else s) = g
  unfold session.bound.late.Pool.echoed_loop0
  refine index_loop _ (fun k (v : zeroize.Zeroizing (Std.Array U8 32#usize)) => bytes v.val.val = ((List.finRange _).take k).foldl g (.replicate 32 0))
    _ _ _ _ (by simp) (by simp [bytes]; rfl) ?_ ?_
  · rintro i it it' v hi e h1
    have hi : i.val < Γ.row.T := by simpa [ls] using hi
    have nx : ((List.finRange _).take (i.val + 1)).foldl g (.replicate 32 0) = g (bytes v.val.val) ⟨i.val, hi⟩ := by
      rw [List.take_succ_eq_append_getElem (by simpa using hi), List.foldl_append, ← h1]; simp
    simp only [session.bound.late.Pool.echoed_loop0.body, e, bind_tc_ok, uncurry_apply_pair, nx]
    subst eg
    split
    · have ne : (⟨i.val, hi⟩ : Place Γ) ≠ K.j := fun q => by have := congrArg Fin.val q; scalar_tac
      step with c.set_spec ⟨i.val, hi⟩ i rfl as ⟨w, hw⟩
      step with c.set_spec K.j _ pl as ⟨party, hp⟩
      step with tag_spec c ⟨i.val, hi⟩ ⟨i.val, hi⟩ K.j i w party r.tr rfl hw hp as ⟨y, hy⟩
      step with xor_loop v y as ⟨v1, hv⟩
      exact ⟨_, rfl, by simp only [if_pos ne, hv, hy]⟩
    · have eq : (⟨i.val, hi⟩ : Place Γ) = K.j := Fin.ext (by scalar_tac)
      exact (spec_ok _).2 ⟨_, rfl, by dsimp only; rw [if_neg (not_not.2 eq)]⟩
  · rintro it it' v e h1
    simp only [session.bound.late.Pool.echoed_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, by rw [h1, List.take_of_length_le (by simp [ls])]⟩

variable (d : Meets key O D) {p s} (h : Bound.Stands K O live key p s)
include d h
theorem roots_step (x : Slice U8) : Runs (session.bound.Pool.roots p x) (roots K O (bytes x.val) s) (Bound.Gave (Free K O live key)) :=
  Bound.roots_on c (root := rootOf K O) (root_runs c) h x
theorem ready_step (x : Slice U8) : Runs (session.bound.Pool.ready p x) (ready K (bytes x.val) s) (Gave (StandsAt K O live key)) := by
  have keep : Yields (K.ready s.1) fun r => s.1 ≠ .ended ∧ r.2 ≠ .ended ∧ Bound.Beside K O p.blocks.val s.2 Wait.stage r.2 := by
    have := (stands_iff.1 h).2.2.2
    cases e : s.1 <;> rw [e] at this <;> first | exact .throw | skip
    unfold Signer.ready
    repeat' first | exact .pure ⟨nofun, nofun, this _⟩ | refine .bind fun _ => ?_
  have rd : Yields (K.ready s.1) fun r => ∃ x tr m, r.2 = .ready x tr m := by
    cases s.1 <;> first | exact .throw | skip
    unfold Signer.ready
    repeat' first | exact .pure ⟨_, _, _, rfl⟩ | refine .bind fun _ => ?_
  unfold session.bound.Pool.ready ready Bound.plain
  rw [Option.map_map]
  refine Runs.map (@Pingo.ready_step Γ _ Bound.loose _ _ _ _ c _ _ h.1 x) fun ⟨out, q⟩ y e g => spec_bind (Bound.after_spec h out e g.2 keep) ?_
  rintro ⟨r, p'⟩ ⟨er, st⟩
  rw [show r = out from er]
  obtain ⟨z, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  have g1 := g.1
  rcases out with u | a <;> rcases z with a' | z <;> first | exact g1.elim | skip
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨g1, st⟩
  obtain ⟨y, tr, m, ey⟩ := rd _ _ e1
  simp only [ey, Function.comp_apply, Except.isOk, Except.toBool, if_true] at st ⊢
  obtain ⟨⟨hk, hl, hs⟩, hlate, -, hb⟩ := st
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, show p'.late = true from hlate, if_true]
  unfold session.bound.late.Pool.tags
  cases es : p'.plain.stage <;> rw [es] at hs <;> first | exact hs.elim | skip
  have := c.set.1; have := c.facts; have := @usize_big
  simp only [arc_deref, bind_tc_ok, hk, bind_assoc]
  step as ⟨n, _⟩
  refine spec_bind (tags_spec c _ (alloc.vec.Vec.with_capacity U8 n) rfl) ?_
  rintro ⟨r', w⟩ ⟨e1, e2⟩
  cases (show r' = _ from e1)
  simp only [core.mem.replace, uncurry_apply_pair, bind_tc_ok, spec_ok]
  exact ⟨hs.2.1 ▸ e2, ⟨hk, hl, trivial⟩, hlate, ⟨rfl, ⟨_, rfl, hs⟩, hb⟩, nofun⟩
theorem echo_step (x : Slice U8) : session.bound.late.Pool.echo p x ⦃ r p' =>
    Res (fun _ _ => True) r (echo K (bytes x.val) (s, Wait.stage)).1 ∧ StandsAt K O live key p' (echo K (bytes x.val) (s, Wait.stage)).2 ⦄ := by
  have en := Bound.ended h (q := { p.plain with stage := .Ended }) (v := alloc.vec.Vec.new _) rfl rfl rfl rfl
  obtain ⟨⟨hk, hl, -⟩, hlate, hw, -⟩ := h
  obtain ⟨st, hs⟩ := s
  have gone (a : Abort) : session.bound.Pool.after (T := Unit) { p with plain := { p.plain with stage := .Ended }, waiting := none } (.Err a) =
      ok (.Err a, { p with plain := { p.plain with stage := .Ended }, blocks := alloc.vec.Vec.new _, waiting := none }) := by
    simp only [session.bound.Pool.after, alloc.vec.Vec.clear, bind_tc_ok]
  unfold session.bound.late.Pool.echo session.bound.late.Pool.echoed
  revert hw
  rcases (Wait.stage : Option Stage) with _ | w
  · intro hw
    simp only [show p.waiting = none from hw, core.option.Option.take, bind_tc_ok,
      uncurry_apply_pair, core.option.Option.ok_or, branch_err, residual_err, gone, spec_ok]
    exact ⟨rfl, en⟩
  cases w <;> intro hw <;> first | exact hw.elim | skip
  obtain ⟨-, ⟨u, eu, hu⟩, hb⟩ := hw
  cases u <;> first | exact hu.elim | skip
  simp only [eu, core.option.Option.take, bind_tc_ok, uncurry_apply_pair,
    core.option.Option.ok_or, branch_ok, arc_deref, hk, echo, bytes_length, zeroize.Zeroizing.new]
  split
  · rw [if_pos (by scalar_tac)]; simp only [bind_tc_ok, uncurry_apply_pair, gone]; exact (spec_ok _).2 ⟨rfl, en⟩
  rw [if_neg (by scalar_tac), bind_assoc]
  refine spec_bind (sum_spec c _) ?_
  rintro ⟨r', v⟩ ⟨e1, e2⟩
  cases (show r' = _ from e1)
  simp only [uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Nm.full_index, bind_tc_ok, _root_.ct.open, bind_assoc]
  refine spec_bind (Bound.equal_spec v.val.to_slice x (by scalar_tac)) fun r hr => ?_
  rw [to_slice_val, e2, hu.2.1] at hr
  split
  · rw [if_neg fun q => by rw [if_pos q.symm] at hr; scalar_tac]; simp only [bind_tc_ok, uncurry_apply_pair, gone]; exact (spec_ok _).2 ⟨rfl, en⟩
  · rw [if_pos (by by_contra q; rw [if_neg (Ne.symm q)] at hr; scalar_tac)]
    simp only [bind_tc_ok, uncurry_apply_pair, session.bound.Pool.after]
    exact (spec_ok _).2 ⟨trivial, ⟨hk, hl, hu⟩, hlate, rfl, hb⟩
theorem ahead_step (b) : session.bound.Pool.ahead p b ⦃ r p' => Res (fun _ _ => True) r (ahead b.val s.1).1 ∧
    Bound.Stands K O live key p' ((ahead b.val s.1).2, s.2) ⦄ := by
  unfold session.bound.Pool.ahead
  rw [if_pos (show p.late = true from h.2.1)]
  refine spec_bind (@ahead_runs Γ _ Bound.loose _ _ _ _ c _ _ h.1 b rfl) ?_
  rintro ⟨r, q⟩ ⟨g1, g2⟩
  have := (stands_iff.1 h).2.2.2
  have w := h.2.2.1
  refine (spec_ok _).2 ⟨g1, stands_iff.2 ⟨g2, h.2.1, ?_, ?_⟩⟩
  · by_cases e : s.1 = .ended
    · obtain ⟨_, _⟩ := s; cases e; exact w
    · exact Bound.wait_none (w.none e)
  · cases e : s.1 <;> rw [e] at this <;> first | exact this | skip
    simp only [ahead]; split <;> exact this

end Late
end Refine.Pingo
