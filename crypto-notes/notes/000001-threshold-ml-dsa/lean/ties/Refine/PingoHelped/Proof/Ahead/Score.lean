import Refine.PingoHelped.Proof.Ahead.Block
import Refine.PingoHelped.Proof.Steps.Score
/-! # Helpers ahead: Score -/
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
variable {Γ : Family} [glaze_helped.Ext] {key : glaze_helped.key.Key} {H : Holder Γ} {O : Outside} {live}
open Refine.Pingo.Sr

/-- The picks of all attempts. -/
def Picked (O : Outside) (mu : Bytes) (l : List ℕ) (a : List Attempt) (picks : List (Option glaze.steer.Pick)) : Prop := picks.length = a.length ∧
  ∀ k (hk : k < a.length), let q := if a[k].void then none else O.steer mu ((l.drop (1536 * k)).take 1536)
    picks[k]? = some q ∧ ∀ c ∈ q, (∀ v ∈ c.c.val, |v.val| ≤ 1) ∧ a[k].void = false
theorem steer_all_spec (c : Ctx key H O live) (mu : Digest) (cells : Slice (Std.Array U16 256#usize)) (void : Slice Bool) (m' : Usize)
    (hm : m' = key.group.val.d.row.active) (a : List Attempt) (ha : a.length = H.Z.attempts) (hv : void.val = a.map (·.void)) (l : List ℕ)
    (hl : cells.val.flatMap (nats ·.val) = l) (ll : l.length = H.Z.attempts * 1536) (sm : ∀ x ∈ l, x < 1024) :
    blocks.steer_all key mu cells void m' ⦃ r => Picked O (bytes mu.val) l a r.val ⦄ := by
  have mx := c.c.words.max
  have sz : H.Z.attempts < 2 ^ 16 := c.c.size
  have lc : cells.val.length = 6 * H.Z.attempts := by have := Cm.flat_length cells.val; rw [hl, ll] at this; omega
  have lv : void.val.length = a.length := by simp [hv]
  subst hm
  unfold blocks.steer_all blocks.steer_all_loop
  refine index_loop _ (fun n (r : alloc.vec.Vec (Option glaze.steer.Pick)) => r.val.length = n ∧ ∀ k (hk : k < a.length), k < n →
    let q := if a[k].void then none else O.steer (bytes mu.val) ((l.drop (1536 * k)).take 1536)
    r.val[k]? = some q ∧ ∀ c ∈ q, (∀ v ∈ c.c.val, |v.val| ≤ 1) ∧ a[k].void = false) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro k it it' out hk e ⟨h1, h2⟩
    have hk : k.val < a.length := by simpa [lv] using hk
    simp only [blocks.steer_all_loop.body, e, bind_tc_ok, Cm.arc, uncurry_apply_pair]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨u, eu, lu⟩
    have fu : u.val.flatMap (nats ·.val) = (l.drop (1536 * k.val)).take 1536 := by
      rw [eu, List.slice, e3, e2, e1, show 6 * k.val + 6 - 6 * k.val = 6 by omega, flat_cut, hl, show 256 * (6 * k.val) = 1536 * k.val by omega]
    refine spec_bind (c.c.meets.steer mu u (by omega) fun p hp x hx => sm _ ?_) ?_
    · exact List.mem_of_mem_drop (List.mem_of_mem_take (fu ▸ List.mem_flatMap.2 ⟨p, hp, List.mem_map_of_mem hx⟩))
    rintro pick ⟨ep, tp⟩
    rw [fu] at ep
    step as ⟨w, ew⟩
    obtain rfl : w = a[k.val].void := by simp [ew, hv]
    rw [show (if a[k.val].void = true then ok none else ok pick) = ok (if a[k.val].void = true then none else pick) by split <;> rfl, bind_tc_ok]
    step as ⟨o1, ho⟩
    refine ⟨_, rfl, by simp [ho, h1], fun j hj lt => ?_⟩
    by_cases ej : j < k.val
    · rw [ho, List.getElem?_append_left (by omega)]; exact h2 j hj ej
    · obtain rfl : j = k.val := by omega
      rw [ho, List.getElem?_append_right (by omega), h1, Nat.sub_self, ← ep]
      refine ⟨rfl, ?_⟩
      split
      · simp
      · exact fun c hc => ⟨tp c hc, Bool.eq_false_iff.2 ‹_›⟩
  · rintro it it' out e ⟨h1, h2⟩
    simp only [blocks.steer_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    have n : (Slice.len void).val = a.length := by simpa using lv
    rw [n] at h1 h2
    exact ⟨_, rfl, h1, fun k hk => h2 k hk hk⟩

theorem score_loop (c : Ctx key H O live) (v : alloc.vec.Vec blocks.Block) (b n : Usize) (hv : b.val < v.length) (drawn) (ct mu : Digest)
    (t : glaze_helped.key.Turn) (part) (ht : key.turns.val[0]? = some (some t)) (hp : H.K.part 0 = some part)
    (y0 : Ready) (a : List Attempt) (hd : DrawnIs H O y0 b.val drawn a) (hn : n.val = H.Z.attempts) (hs : H.K.j.val < Γ.row.active)
    (l : List ℕ) (f : Flow) (d) (g : Gives d f 0) (picks : alloc.vec.Vec (Option glaze.steer.Pick)) (hq : Picked O (bytes mu.val) l a picks.val)
    (scores : zeroize.Zeroizing (alloc.vec.Vec I64)) (out : alloc.vec.Vec U8) (h1 : scores.val.val = []) (h2 : out.val = []) (m : Bytes) :
    Runs (blocks.Pool.score_loop ⟨0#usize, n⟩ v b drawn.fixed drawn.salts drawn.void drawn.latents drawn.nonces drawn.sums drawn.sd drawn.cm ct
        key.group.val.d t d picks scores (alloc.vec.Vec.new _) out)
      (a.zipIdx.foldlM (fun (y : List (Option (Refine.Pingo.Pick × ℤ) × ℕ) × ℕ) (z : Attempt × ℕ) =>
        match if z.1.void then none else O.steer (bytes mu.val) ((l.drop (1536 * z.2)).take 1536) with
        | none => (pure (y.1 ++ [(none, 0)], y.2) : P _)
        | some c => do
          let n ← ends (Refine.Pingo.Signer.scoreOf Γ part.2 c z.1.latent f y.2)
          let v ← orElse .Own n.1
          pure (y.1 ++ [(some (c, v), (Coin.shown v (Coin.mask H.K.j (H.bit y0 b.val z.2) : ℕ)).val)], n.2)) ([], 0) m).run
      fun (r : core.result.Result (alloc.vec.Vec U8) Abort × alloc.vec.Vec blocks.Block) y => match y with
        | .ok z => ∃ out x, r.1 = .Ok out ∧ r.2.val = v.val.set b.val (.Scored drawn x) ∧ x.ct = ct ∧
            PingoHelped.Sr.After H.key a y0.x.pid b.val ⟨H.K.j, hs⟩ H.Z.attempts x.picks.val x.scores.val.val x.sent.val out.val z.1.1
        | .error e => r = (.Err e, v) := by
  obtain ⟨d1, -, -, -, d5, -, d7, d8⟩ := hd
  have t0 := turn_eq c b.val
  have mx := c.c.words.max
  have sz : H.Z.attempts < 2 ^ 16 := c.c.size
  unfold blocks.Pool.score_loop
  refine Runs.list_loop a _ _ (fun k x y => Gives x.1 f y.2 ∧ PingoHelped.Sr.After H.key a y0.x.pid b.val ⟨H.K.j, hs⟩ k (picks.val.take k) x.2.1.val.val x.2.2.1.val x.2.2.2.val y.1)
    _ n (hn.trans d1.symm) _ _ m ⟨g, by dsimp only; rw [h1, h2]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ h => nomatch (List.getElem?_nil.symm.trans h)⟩⟩ ?_ ?_
  · rintro k it it' ⟨d, scores, sent, out⟩ ⟨y, i⟩ hk e ⟨g, af⟩
    dsimp only at g af ⊢
    have l2 : scores.val.val.length = k.val := by simpa [ints, af.1] using congrArg List.length af.2.2.1
    have l3 : sent.val.length = k.val := by simpa [nats, af.1] using congrArg List.length af.2.2.2.1
    have l4 : out.val.length = 2 * k.val := by
      rw [← bytes_length, af.2.2.2.2.1, Nm.flat_length _ 2 (fun _ => Nm.two_length _), af.1]
    simp only [blocks.Pool.score_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    obtain ⟨ep, tq⟩ := hq.2 k.val hk
    have lk : k.val < picks.val.length := hq.1 ▸ hk
    refine Runs.step ?_; step as ⟨q, eq⟩
    have nx : picks.val.take (k.val + 1) = picks.val.take k.val ++ [q] := by rw [List.take_succ_eq_append_getElem lk, eq]
    rw [List.getElem?_eq_getElem lk, ← eq] at ep
    rw [← Option.some.inj ep] at tq ⊢
    clear ep eq
    rcases q with _ | p
    · refine Runs.some ?_
      simp only [lift, bind_tc_ok, Cm.deref_mut, uncurry_apply_pair]
      step with extend_spec out (core.num.U16.to_le_bytes 0#u16).to_slice (by simp; omega) as ⟨o1, ho⟩
      step as ⟨s1, hs1⟩
      step as ⟨t1, ht1⟩
      refine ⟨_, rfl, g, ?_⟩
      simp only [ho, nx, hs1, ht1]
      exact af.snoc none 0#i64 0#u16 _ rfl (two_bytes _) fun _ _ h => nomatch h
    have lt : k.val < drawn.latents.val.length := by rw [d5]; simpa using hk
    dsimp only
    refine Runs.step ?_; step as ⟨x, ex⟩
    obtain rfl : x = a[k.val].latent := by simp [ex, d5]
    obtain ⟨-, _, -, -, -, -, -, lg, bg⟩ := d8 k.val _ (List.getElem?_eq_getElem hk)
    simp only [run_bind, run_ends, Option.bind_eq_bind, Option.bind_map]
    refine Runs.bind (PingoHelped.Sr.score_runs c.c g (b := b.val) t part (t0 ▸ ht) (t0 ▸ hp) p _ (tq p rfl).1 lg bg) ?_
    rintro ⟨o, d'⟩ ⟨z, i'⟩ - ⟨eo, g', ro⟩
    dsimp only at eo g' ro
    subst eo
    rcases o with _ | n
    · simp only [uncurry_apply_pair, core.option.Option.ok_or, bind_tc_ok, branch_err, residual_err]
      exact Runs.ok (by simp)
    simp only [uncurry_apply_pair, core.option.Option.ok_or, bind_tc_ok, branch_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    refine Runs.some ?_
    have su := d7
    have ls : k.val < drawn.sums.val.val.length := by have := congrArg List.length su; simp at this; omega
    step as ⟨z, ez⟩
    have nz : nats z.val = List.ofFn fun l => Coin.bitSum H.K.j (H.bit y0 b.val k.val l) := by
      have := congrArg (·[k.val]?) su
      simp only [List.getElem?_map, List.getElem?_eq_getElem ls, List.getElem?_range (d1 ▸ hk), Option.map_some] at this
      rw [ez]; exact Option.some.inj this
    step with (Refine.Pingo.makes c.c.laws c.c.words _ _ c.c.isKey.group.row.2.2).2.2 _ _ _ z nz as ⟨mask, em⟩
    have sb : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
    simp only [lift, bind_tc_ok]
    step as ⟨j1, ej1⟩
    have vj : j1.val = 8192 := by rw [ej1, sb]; simp [Nat.shiftLeft_eq, U16.size, U16.numBits]
    step as ⟨j2, ej2⟩
    simp only [_root_.ct.open, bind_tc_ok, Cm.deref_mut, uncurry_apply_pair]
    generalize ho : (core.num.U16.wrapping_sub (IScalar.hcast .U16 n) mask &&& j2) = o
    have vo := shown_val n mask _ o rfl j2 (by omega) (by rw [ho])
    step with extend_spec out (core.num.U16.to_le_bytes o).to_slice (by simp; omega) as ⟨o1, ho1⟩
    step as ⟨s1, hs1⟩
    step as ⟨t1, ht1⟩
    rw [em] at vo
    refine ⟨_, rfl, g', ?_⟩
    simp only [ho1, nx, hs1, ht1, ← vo]
    refine af.snoc (some (p, n.val)) n o _ rfl (two_bytes _) ?_
    rintro _ _ ⟨⟩
    exact ⟨(tq p rfl).1, (ro _ rfl).1, fun x hx => by rw [t0] at hx; cases hp.symm.trans hx; exact (ro _ rfl).2, vo, fun z hz => by
      cases (List.getElem?_eq_getElem hk).symm.trans hz; exact (tq p rfl).2⟩
  · rintro it it' ⟨d, scores, sent, out⟩ y e ⟨-, af⟩
    rw [List.take_of_length_le hq.1.le] at af
    simp only [blocks.Pool.score_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨_, back, _, hb⟩
    subst hb
    exact ⟨_, rfl, out, _, rfl, alloc.vec.Vec.set_val_eq .., rfl, d1 ▸ af⟩

variable (c : Ctx key H O live) {p s} (h : Stands key H O live p s)
include c h
theorem score_step (x : Slice U8) (fresh) : Runs (blocks.Pool.score p x fresh)
    (Holder.blocking (fun r _ => r) (H.score O · · (bytes fresh.val)) (bytes x.val) s) (Gave (Stands key H O live)) := by
  unfold blocks.Pool.score
  rw [Cm.arc, bind_tc_ok, h.1]
  obtain ⟨ready, e⟩ | e : (∃ a, p.stage = .Ready a) ∨ ∀ a, p.stage ≠ .Ready a := by cases p.stage <;> simp
  swap
  · have := unready h e (fun r _ => r) (H.score O · · (bytes fresh.val)) (bytes x.val)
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
  rename_i drawn bound a ct mu cms padded
  obtain ⟨hd, rfl, rfl, rfl, rfl, lc, lp⟩ := hu
  have hw := c.c.words
  simp only [Holder.score, run_bind, run_orElse, Cm.arc, bind_tc_ok]
  refine Runs.step (spec_mono (turn_zero c) fun r4 h4 => ?_)
  rcases hp4 : H.K.part 0 with _ | part <;> rw [hp4] at h4 <;> rcases r4 with t | e4 <;> first | exact h4.elim | skip
  · cases h4
    simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, Option.elim_some, Option.bind_eq_bind, Option.bind_some, run_bind]
  refine (z6 ▸ arrays_reads l 48#usize p.z.signers).bind (fun sds r' z s' _ hz l' _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨rfl, lz⟩ := hz
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind, run_done]
  refine Runs.step (spec_mono (done_spec l') ?_)
  rintro _ rfl
  split_ifs with hs0
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  subst hs0
  simp only [branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_some, run_bind]
  have ac := c.active
  have lw : (alloc.vec.Vec.deref key.active).length = Γ.row.active := by simpa [nats, ac.2.1] using congrArg List.length ac.1
  have sz : H.Z.attempts < 2 ^ 16 := c.c.size
  rw [bytes_length] at lc lp
  refine Runs.step (spec_mono (open_spec c.c.laws hw q.pool.pid b _ (alloc.vec.Vec.deref bound.cms) (alloc.vec.Vec.deref bound.padded)
    (alloc.vec.Vec.deref sds) (by simp; omega) (by rw [lw]; simpa [z6] using lz.ge) (by rw [lw]; simp; omega)) fun r7 h7 => ?_)
  simp only [deref_val, hq, ac.1] at h7
  rw [run_sure]
  rcases ho : opened y.x.pid b.val H.K.active (bytes bound.cms.val) (bytes bound.padded.val)
    (sds.val.map (bytes ·.val)) with e7 | cl <;> rw [ho] at h7 ⊢ <;>
    rcases r7 with cells | e8 <;> first | exact h7.elim | skip
  · cases h7
    simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨o1, o2⟩ := Sr.opened_ok ho
  rw [bytes_length, lp, Nat.mul_div_cancel _ (by norm_num)] at o1
  simp only [branch_ok, bind_tc_ok, Except.map, Option.bind_some, Option.elim_some]
  refine Runs.step (spec_mono (steer_all_spec c bound.mu _ _ _ (UScalar.eq_of_val_eq (z6.trans c.row.1.active.symm)) a hd.1
    ((deref_val _).trans hd.2.2.2.1) cl (by rw [deref_val]; exact h7) o1 o2) fun picks hk => ?_)
  rw [show glaze_helped.session.DRAW_SCORE = 7#u8 by simp [glaze_helped.session.DRAW_SCORE]]
  refine Runs.step (spec_mono (draws_spec c.c q.pool.pid b 7#u8 fresh) fun d hd1 => ?_)
  rw [hq, show byte 7#u8 = 7 from rfl] at hd1
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  have mx := hw.max
  refine Runs.step ?_
  step as ⟨i2, hi2⟩
  refine Runs.bind (score_loop c q.pool.blocks b _ (lq.symm ▸ hb : b.val < q.pool.blocks.val.length) drawn bound.ct bound.mu t part h4 hp4 y a hd z4 sg cl
    _ d hd1 picks hk ⟨alloc.vec.Vec.with_capacity I64 p.z.attempts⟩ (alloc.vec.Vec.with_capacity U8 i2) rfl rfl []) ?_
  rintro ⟨r8, v2⟩ (e9 | z) - h9
  · cases h9; exact Runs.ok rfl
  obtain ⟨out, x', rfl, h2, a0, a1, a2, a3, a4, a5, a6⟩ := h9
  refine Runs.ok ⟨out, _, v2, rfl, a5, h2, hd, by rw [a0], ⟨by simp [a1], by simp [a2], by simp [a3], a4, by simp [a1], fun k c' n hk => ?_⟩,
    fun k u w hk hw => ?_⟩ <;> rw [List.getElem?_map, Option.map_eq_some_iff] at hk <;> obtain ⟨⟨_, o⟩, hk, rfl⟩ := hk
  swap
  · exact (a6 k u.1 u.2 o hk).2.2.2.2 w hw
  obtain ⟨b1, b2, b3, b4, -⟩ := a6 k c' n o hk
  refine ⟨b1, b2, turn_eq c b.val ▸ b3, Eq.trans ?_ b4⟩
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, hk]; rfl

end Refine.PingoHelped.Ahead
