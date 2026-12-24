import Refine.PingoHelped.Proof.Ahead.CommitDraw
import Refine.PingoHelped.Proof.Ahead.Score
import Refine.PingoHelped.Proof.Own
/-! # Helpers ahead: Reveal, ahead and close -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open ControlFlow
variable {Γ : Family} [glaze_helped.Ext] {key : glaze_helped.key.Key} {H : Holder Γ} {O : Outside} {live} (c : Ctx key H O live) {p s} (h : Stands key H O live p s)
include c h
theorem approve_step (x : Slice U8) (a : blocks.Approval) : Runs (blocks.Pool.approve p x a) (Refine.Pingo.described (bytes key.group.val.did.val) (bytes a.did.val)
    (H.approve (bytes a.kid.val) (nats a.set.val) (nats a.signers.val) a.party.val (bytes a.ctx.val) (bytes a.message.val) (bytes x.val)) s)
    (Gave (Stands key H O live)) := by
  have hk := c.c.isKey
  have hw := c.c.words; have mx := hw.max; have f := c.c.facts
  have e : p.key.val = key := h.1
  have full (v : alloc.vec.Vec Usize) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Usize) v () = ok (alloc.vec.Vec.deref v) := by
    simp [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index, alloc.vec.Vec.deref, Slice.eq_iff]; rfl
  have same (u v : Slice Usize) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqUsize u v = ok (decide (nats u.val = nats v.val)) := by
    obtain ⟨r, q, g⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqUsize u v fun x y => by simp)
    rw [q, Bool.eq_iff_iff.2 (g.trans ((Slice.eq_iff u v).trans
      (((List.map_injective_iff.2 fun _ _ h => UScalar.eq_of_val_eq h).eq_iff).symm.trans decide_eq_true_iff.symm)))]
    rfl
  have n8 (u v) := ne_of_eq (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) (slice_eq u v)
  have nu (u v) := ne_of_eq (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqUsize) (same u v)
  have no (f : ¬ (bytes a.kid.val = H.K.kid ∧ nats a.set.val = H.K.signers ∧ nats a.signers.val = H.K.active ∧ a.party.val = H.party)) :
      Runs (ok (.Err .Refused, p)) (H.approve (bytes a.kid.val) (nats a.set.val) (nats a.signers.val) a.party.val (bytes a.ctx.val)
        (bytes a.message.val) (bytes x.val) s) (Gave (Stands key H O live)) := by
    rw [Holder.approve, if_neg f]; exact Runs.ok ⟨rfl, h⟩
  have ks : nats key.set.val = H.K.signers := hk.set.1
  unfold blocks.Pool.approve
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Nm.full_index, full, e]
  rw [show core.cmp.PartialEq.ne.trait_default _ a.did.to_slice key.group.val.did.to_slice = _ from n8 _ _, bind_tc_ok]
  simp only [Array.val_to_slice, Bool.not_eq_true', decide_eq_false_iff_not]
  split
  · rename_i n; rw [Refine.Pingo.described, if_neg fun f => n (bytes_inj.1 f)]; exact Runs.ok ⟨rfl, h⟩
  rename_i n0
  rw [Refine.Pingo.described, if_pos (show bytes a.did.val = bytes key.group.val.did.val by rw [not_not.1 n0])]
  rw [show core.cmp.PartialEq.ne.trait_default _ a.kid.to_slice key.group.val.kid.to_slice = _ from n8 _ _, bind_tc_ok]
  simp only [Array.val_to_slice, Bool.not_eq_true', decide_eq_false_iff_not]
  split
  · rename_i n; exact no fun f => n (bytes_inj.1 (f.1.trans hk.group.names.1.symm))
  rename_i n1
  rw [show core.cmp.PartialEq.ne.trait_default _ a.set.deref key.set.deref = _ from nu _ _, bind_tc_ok]
  simp only [deref_val, ks, Bool.not_eq_true', decide_eq_false_iff_not]
  split
  · rename_i n; exact no fun f => n f.2.1
  rename_i n2
  rw [show core.cmp.PartialEq.ne.trait_default _ a.signers.deref key.active.deref = _ from nu _ _, bind_tc_ok]
  simp only [deref_val, c.active.1, Bool.not_eq_true', decide_eq_false_iff_not]
  split
  · rename_i n; exact no fun f => n f.2.2.1
  rename_i n3
  refine Runs.step (spec_mono c.c.party_spec fun i hi => ?_)
  replace hi : i.val = H.party := hi
  split
  · rename_i n; exact no fun f => by have := f.2.2.2; scalar_tac
  rename_i n4
  rw [Holder.approve, if_pos ⟨by rw [not_not.1 n1]; exact hk.group.names.1, not_not.1 n2, not_not.1 n3, by scalar_tac⟩]
  obtain ⟨ready, e⟩ | e : (∃ a, p.stage = .Ready a) ∨ ∀ a, p.stage ≠ .Ready a := by cases p.stage <;> simp
  swap
  · have := unready h e (fun r _ => r) (fun r b => H.reveal r b (muOf H.K.tr (bytes a.ctx.val) (bytes a.message.val))) (bytes x.val)
    cases e' : p.stage <;> first | exact this | exact (e _ e').elim
  obtain ⟨y, rfl, hs⟩ := h.ready e
  rw [e]
  refine block_frame h.1 h.2.1 hs x _ _ (fun a q r => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]) ?_
  intro b u q r s hb l es ls hu hr hused
  have hq : bytes q.pool.pid.val = y.x.pid := hr.2.1.1
  have ht : bytes q.tr.val = y.tr := hr.2.2.1
  have lq : q.pool.blocks.val.length = H.Z.series * H.Z.blocks := hr.lengths.1
  have sg : H.K.j.val < Γ.row.active := hr.1
  obtain ⟨-, -, -, z4, -, z6, -⟩ := h.2.1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  generalize y.x.blocks[b.val]! = v at hu ⊢
  cases u <;> cases v <;> first | exact hu.elim | exact Runs.ok rfl | skip
  rename_i drawn at' sd cm
  obtain ⟨hd, rfl, rfl⟩ := hu
  simp only [Holder.reveal, run_bind, run_orElse]
  refine Runs.step ?_; step with mu_spec' as ⟨mu, hmu⟩
  rw [deref_val, deref_val, hk.group.names.2] at hmu
  rw [show muOf H.K.tr _ _ = _ from hmu.symm]
  rcases mu with _ | mu
  · simp only [core.option.Option.ok_or, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok, Option.map_some, Option.elim_some, Option.bind_eq_bind, Option.bind_some, run_bind]
  refine Runs.step ?_; step as ⟨i1, e1⟩
  rw [z6] at e1
  refine (e1 ▸ take_reads l i1).bind (fun cms r1 _ s1 _ ⟨hc, lc⟩ l1 _ => ?_) fun e r' _ => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  subst hc
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind]
  have sz : H.Z.attempts < 2 ^ 16 := c.c.size
  refine Runs.step ?_; step with Nm.cell_bytes_val as ⟨i2, e2⟩
  refine Runs.step ?_; step as ⟨i3, e3⟩
  rw [z4, e2] at e3
  refine (e3 ▸ take_reads l1 i3).bind (fun pad r2 _ s2 _ ⟨hp, lp⟩ l2 _ => ?_) fun e r' _ => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  subst hp
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind, run_done]
  refine Runs.step (spec_mono (done_spec l2) ?_)
  rintro _ rfl
  split_ifs with hs0
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  subst hs0
  simp only [branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_some, run_bind, run_need]
  have pl := c.place
  rw [bytes_length] at lc lp
  refine Runs.step ?_; step as ⟨i4, e4⟩
  refine Runs.step ?_; step as ⟨i5, e5⟩
  refine Runs.step ?_; step as ⟨i6, e6⟩
  refine Runs.step ?_; step as ⟨w, hw1, _⟩
  have ew : bytes w.val = ((bytes cms.val).drop (64 * H.K.j.val)).take 64 := by
    rw [hw1, List.slice, e6, e5, e4, pl, Nat.add_sub_cancel_left]; simp [bytes, List.map_take, List.map_drop]
  rw [show core.cmp.PartialEq.ne.trait_default _ w drawn.cm.to_slice = _ from n8 _ _, bind_tc_ok, ← ew]
  simp only [Array.val_to_slice, Bool.not_eq_true', decide_eq_false_iff_not, bytes_inj]
  by_cases eq : w.val = drawn.cm.val
  swap
  · rw [if_pos eq, if_neg eq]; exact Runs.ok rfl
  rw [if_neg (not_not.2 eq), if_pos eq]
  refine Runs.some ?_
  step with sum_spec c.c.laws q.pool.pid b pad (by unfold Short; simp only [Slice.length]; omega) as ⟨sm, h1⟩
  step with content_spec c.c.laws q.tr b mu cms sm (by unfold Short; simp only [Slice.length]; omega) as ⟨ct, h2⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, bind_tc_ok, to_vec_eq]
  step as ⟨_, back, _, hb1⟩
  subst hb1
  exact ⟨_, _, _, rfl, by simp, alloc.vec.Vec.set_val_eq .., hd, by rw [h2, h1, hq, ht], rfl, rfl, rfl, by simpa using lc, by simpa using lp⟩
theorem ahead_step (b) : blocks.Pool.ahead p b ⦃ r p' => Res (fun _ _ => True) r (Holder.ahead b.val s).1 ∧ Stands key H O live p' (Holder.ahead b.val s).2 ⦄ := by
  unfold blocks.Pool.ahead
  obtain ⟨q, e⟩ | e : (∃ a, p.stage = .Ready a) ∨ ∀ a, p.stage ≠ .Ready a := by cases p.stage <;> simp
  swap
  · have : ok (core.result.Result.Err (T := Unit) Abort.Refused, p) ⦃ r p' =>
        Res (fun _ _ => True) r (Holder.ahead b.val s).1 ∧ Stands key H O live p' (Holder.ahead b.val s).2 ⦄ := by
      have := h.2.2
      cases s <;> first | exact (spec_ok _).2 ⟨rfl, h⟩ | skip
      cases e' : p.stage <;> rw [e'] at this <;> first | exact this.elim | exact (e _ e').elim
    cases e' : p.stage <;> first | exact this | exact (e _ e').elim
  obtain ⟨y, rfl, hs⟩ := h.ready e
  have l := hs.lengths
  have z2 := h.2.1.2.1
  rw [e]
  simp only [Holder.ahead]
  split
  · rw [show y.x.series[b.val]! = none by rw [getElem!_neg _ _ (by scalar_tac)]; rfl]
    exact (spec_ok _).2 ⟨rfl, h⟩
  have lt : b.val < H.Z.series := by scalar_tac
  step as ⟨u, hu⟩
  have su := hs.2.1.2.2.2.2.2.2.2.2.1 b.val u (by rw [hu]; exact List.getElem?_eq_getElem _)
  rcases ev : y.x.series[b.val]! with _ | ⟨lv, mark⟩ <;> rw [ev] at su <;> rcases u with ⟨early, own⟩ | _ <;> first | exact su.elim | skip
  · simp only [bind_tc_ok, Bool.false_eq_true, if_false]; exact (spec_ok _).2 ⟨rfl, h⟩
  obtain ⟨s1, s2, s3, s4, -⟩ := su
  rcases own with _ | own <;> cases s4
  swap
  · simp only [bind_tc_ok, Bool.false_eq_true, if_false]; exact (spec_ok _).2 ⟨rfl, h⟩
  simp only [bind_tc_ok, if_true, Cm.arc, h.1]
  step with own_values_spec c h.2.1 hs b lt as ⟨o, ho⟩
  step as ⟨u, back, hu', hb⟩
  rw [hu', ← hu]
  exact (spec_ok _).2 ⟨trivial, h.1, h.2.1, hs.series b.val (u := .Open early (some o)) (y := some (lv, true))
    ⟨s1, s2, s3, rfl, fun _ e => by cases e; exact ho⟩ _ (by simp [hb])⟩
theorem close_step (b) : blocks.Pool.close p b ⦃ p' => Stands key H O live p' (H.close b.val s) ⦄ := by
  unfold blocks.Pool.close
  obtain ⟨q, e⟩ | e : (∃ a, p.stage = .Ready a) ∨ ∀ a, p.stage ≠ .Ready a := by cases p.stage <;> simp
  swap
  · have : ok p ⦃ p' => Stands key H O live p' (H.close b.val s) ⦄ := by
      have := h.2.2
      cases s <;> first | exact (spec_ok _).2 h | skip
      cases e' : p.stage <;> rw [e'] at this <;> first | exact this.elim | exact (e _ e').elim
    cases e' : p.stage <;> first | exact this | exact (e _ e').elim
  obtain ⟨y, rfl, hs⟩ := h.ready e
  have l := hs.lengths
  obtain ⟨-, z2, z3, -, -, -, f1, f2, -, f4, -⟩ := h.2.1
  have mx := c.c.words.max
  rw [e]
  simp only [Holder.close]
  split
  swap
  · rw [if_neg (fun a => by have := a.1; scalar_tac), show Holder.put y b.val .used = y by
      simp only [Holder.put]; rw [List.set_eq_of_length_le (by scalar_tac)]]
    exact (spec_ok _).2 h
  have lt : b.val < H.Z.series * H.Z.blocks := by scalar_tac
  have pos : 0 < H.Z.blocks := Nat.pos_of_ne_zero fun e => by simp [e] at lt
  have ls : b.val / H.Z.blocks < H.Z.series := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have le : (b.val / H.Z.blocks + 1) * H.Z.blocks ≤ H.Z.series * H.Z.blocks := Nat.mul_le_mul_right _ ls
  have le' : b.val / H.Z.blocks * H.Z.blocks ≤ (b.val / H.Z.blocks + 1) * H.Z.blocks := Nat.mul_le_mul_right _ (Nat.le_succ _)
  step as ⟨_, back, _, hb⟩
  step as ⟨n, hn⟩
  rw [z3] at hn
  step with Usize.mul_spec (x := n) (y := p.z.blocks) (by rw [hn, z3]; omega) as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step with Usize.mul_spec (x := i2) (y := p.z.blocks) (by rw [e2, hn, z3]; omega) as ⟨i3, e3⟩
  rw [hn, z3] at e1; rw [e2, hn, z3] at e3
  have hr := hs.put b.val (u := .Used) (y := .used) trivial (back .Used) (by simp [hb])
  have lr := hr.lengths
  generalize back .Used = v at hr lr
  have es : y.x.series = (Holder.put y b.val .used).x.series := rfl
  generalize Holder.put y b.val .used = y' at hr lr es ⊢
  have L : blocks.Pool.close_loop ⟨i1, i3⟩ v false ⦃ a => (a = false ↔ ∀ i, i / H.Z.blocks = b.val / H.Z.blocks → y'.x.blocks[i]! = .used) ⦄ := by
    unfold blocks.Pool.close_loop
    refine index_loop _ (fun k (a : Bool) => i1.val ≤ k ∧ (a = false ↔ ∀ i, i1.val ≤ i → i < k → y'.x.blocks[i]! = .used)) _ _ _ _ (by omega)
      ⟨le_rfl, by simp; intro i _ _; omega⟩ ?_ ?_
    · rintro i it it' a hi e ⟨g0, g⟩
      simp only [blocks.Pool.close_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      have li : i.val < v.val.length := by have := lr.1; dsimp only at this; omega
      step as ⟨u, hu⟩
      have bu := hr.2.1.2.2.2.2.2.2.2.2.2 i.val u (by rw [hu]; exact List.getElem?_eq_getElem _)
      have iff : u = .Used ↔ y'.x.blocks[i.val]! = .used := ⟨fun e => (e ▸ bu).used, fun e => (e ▸ bu).of_used⟩
      have all : (∀ j, i1.val ≤ j → j < i.val + 1 → y'.x.blocks[j]! = .used) ↔ a = false ∧ u = .Used := by
        rw [g, iff]
        exact ⟨fun h => ⟨fun j a b => h j a (by omega), h _ g0 (by omega)⟩, fun h j a b => (Nat.lt_succ_iff_lt_or_eq.1 b).elim (h.1 j a) (· ▸ h.2)⟩
      cases u <;> simp only [bind_tc_ok, spec_ok] <;> exact ⟨_, rfl, by omega, by rw [all]; simp⟩
    · rintro it it' a e ⟨-, g⟩
      simp only [blocks.Pool.close_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, g.trans ⟨fun h i hi => h i ?_ ?_, fun h i a b => h i ?_⟩⟩
      · rw [e1, ← hi]; exact Nat.div_mul_le_self ..
      · rw [e3, ← hi, Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add pos
      · exact Nat.div_eq_of_lt_le (e1 ▸ a) (e3 ▸ b)
  step with L as ⟨a, ha⟩
  cases a
  swap
  · rw [if_pos rfl, if_neg fun a => by simpa using ha.2 a.2]
    exact (spec_ok _).2 ⟨h.1, h.2.1, hr⟩
  rw [if_neg (by simp), if_pos ⟨by omega, ha.1 rfl⟩]
  step as ⟨_, back', _, hb'⟩
  rw [es, ← hn]
  exact ⟨h.1, h.2.1, hr.series n.val (u := .Spent) (y := none) trivial _ (by simp [hb'])⟩

end Refine.PingoHelped.Ahead
