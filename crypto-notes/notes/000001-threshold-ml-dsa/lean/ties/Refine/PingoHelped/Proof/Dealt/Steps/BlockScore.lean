import Refine.PingoHelped.Proof.Dealt.Steps.Frame
import Refine.Pingo.Proof.Steps.Score
/-! # Score on dealt masks -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open dealt.engine (Engine)
open pingo (wire.Reader)
open ControlFlow
namespace Sr
open Refine.Pingo.Sr

theorem run_lifted {β : Type} (x : Except Abort β) (s : Bytes) : (lifted x s).run = some (x.map (·, s)) := by cases x <;> rfl
theorem opened_ok {G : Group} {pid b cms padded sds l} (h : G.opened pid b cms padded sds = .ok l) :
    l.length = 1536 * G.size ∧ ∀ v ∈ l, v < 2 ^ G.cell := by
  unfold Group.opened at h
  rcases e : getBits G.cellWidths padded with _ | c <;> rw [e] at h
  · cases h
  have lc : c.length = 1536 * G.size := by
    unfold getBits at e
    split at e <;> cases e
    simp [Group.cellWidths]
  change (if _ then _ else _) = _ at h
  split at h <;> cases h
  refine ⟨by simpa using lc, fun v hv => ?_⟩
  obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.1 hv
  rw [Int.toNat_lt (Int.emod_nonneg _ (by positivity))]
  exact_mod_cast Int.emod_lt_of_pos _ (by positivity)
/-- The low 13 bits of a lifted score less its mask. -/
theorem lifted_val (n l : I64) (m e : U16) (hl : l.val = 4096) (he : e.val = 8191) : (core.num.U16.wrapping_sub (core.num.U16.wrapping_add
    (IScalar.hcast .U16 n) (IScalar.hcast .U16 l)) m &&& e).val = ((n.val + 2 ^ 12 - m.val) % 2 ^ 13).toNat := by
  have h1 : ((IScalar.hcast .U16 n).val : ℤ) = n.val % 2 ^ 16 := by rw [IScalar.hcast_val_eq]; simp; omega
  have h0 : ((IScalar.hcast .U16 l).val : ℤ) = l.val % 2 ^ 16 := by rw [IScalar.hcast_val_eq]; simp; omega
  have := m.hBounds
  rw [UScalar.val_and, he, show 8191 = 2 ^ 13 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, core.num.U16.wrapping_sub_val_eq,
    core.num.U16.wrapping_add_val_eq, Scalar.size_eq]
  simp only [UScalarTy.numBits] at this ⊢
  omega

variable [Dealing] {key : key.dealt.Key} {S : Signer} {O : Outside} {live ℓ}
/-- The lists after k attempts. -/
def After (a : List Try) (k : ℕ) (picks : List (Option glaze.steer.Pick)) (scores : List I64) (sent : List U16)
    (out : List U8) (y : List (Option (glaze.steer.Pick × ℤ) × ℕ)) : Prop :=
  y.length = k ∧ picks = y.map (·.1.map (·.1)) ∧ ints scores = y.map (·.1.elim 0 (·.2)) ∧ nats sent = y.map (·.2) ∧
  bytes out = y.flatMap (two ·.2) ∧ ∀ (j : ℕ) c n o, y[j]? = some (some (c, n), o) → (∀ v ∈ c.c.val, |v.val| ≤ 1) ∧ |n| < 2 ^ 40 ∧ ∀ z ∈ a[j]?, z.void = false
omit [Dealing] in
theorem After.snoc {a k picks scores sent out y} (h : After a k picks scores sent out y) (p : Option (glaze.steer.Pick × ℤ)) (n : I64) (o : U16)
    (t : List U8) (hn : n.val = p.elim 0 (·.2)) (ht : bytes t = two o.val) (hp : ∀ c n, p = some (c, n) → (∀ v ∈ c.c.val, |v.val| ≤ 1) ∧ |n| < 2 ^ 40 ∧
      ∀ z ∈ a[k]?, z.void = false) :
    After a (k + 1) (picks ++ [p.map (·.1)]) (scores ++ [n]) (sent ++ [o]) (out ++ t) (y ++ [(p, o.val)]) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  refine ⟨by simp [a1], by simp [a2], by rw [List.map_append, ← a3]; simp [ints, hn], by rw [List.map_append, ← a4]; simp [nats],
    by simp [a5, ht], fun j c m u hu => ?_⟩
  by_cases c1 : j < y.length
  · exact a6 j c m u (by rwa [List.getElem?_append_left c1] at hu)
  · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at hu
    split_ifs at hu with c2
    obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj hu)
    obtain rfl : j = k := by omega
    exact hp c m e

/-- The picks of all attempts. -/
def Picked (O : Outside) (mu : Bytes) (l : List ℕ) (a : List Try) (picks : List (Option glaze.steer.Pick)) : Prop := picks.length = a.length ∧
  ∀ k (hk : k < a.length), let q := if a[k].void then none else O.steer mu ((l.drop (1536 * k)).take 1536)
    picks[k]? = some q ∧ ∀ c ∈ q, (∀ v ∈ c.c.val, |v.val| ≤ 1) ∧ a[k].void = false
theorem steer_all_spec (c : Ctx key S O live ℓ) (mu : Digest) (cells : Slice (Std.Array U16 256#usize)) (void : Slice Bool) (a : List Try)
    (ha : a.length = S.size) (hv : void.val = a.map (·.void)) (l : List ℕ) (hl : cells.val.flatMap (nats ·.val) = l) (ll : l.length = 1536 * S.size)
    (sm : ∀ x ∈ l, x < 2 ^ 11) : dealt.session.block.steer_all key mu cells void ⦃ r => Picked O (bytes mu.val) l a r.val ⦄ := by
  have mx := c.words.max
  have sz := c.layout.2.2.2.1
  have lc : cells.val.length = 6 * S.size := by have := Cm.flat_length cells.val; rw [hl, ll] at this; omega
  have lv : void.val.length = a.length := by simp [hv]
  have t25 : key.group.val.d.row.t = 25#usize := c.isKey.group.facts.1
  unfold dealt.session.block.steer_all dealt.session.block.steer_all_loop
  refine index_loop _ (fun n (r : alloc.vec.Vec (Option glaze.steer.Pick)) => r.val.length = n ∧ ∀ k (hk : k < a.length), k < n →
    let q := if a[k].void then none else O.steer (bytes mu.val) ((l.drop (1536 * k)).take 1536)
    r.val[k]? = some q ∧ ∀ c ∈ q, (∀ v ∈ c.c.val, |v.val| ≤ 1) ∧ a[k].void = false) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro k it it' out hk e ⟨h1, h2⟩
    have hk : k.val < a.length := by simpa [lv] using hk
    simp only [dealt.session.block.steer_all_loop.body, e, bind_tc_ok, Cm.arc, uncurry_apply_pair, dealt.session.block.steered, t25]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨u, eu, lu⟩
    have fu : u.val.flatMap (nats ·.val) = (l.drop (1536 * k.val)).take 1536 := by
      rw [eu, List.slice, e3, e2, e1, show 6 * k.val + 6 - 6 * k.val = 6 by omega, flat_cut, hl, show 256 * (6 * k.val) = 1536 * k.val by omega]
    refine spec_bind (c.meets.steer mu u (by omega) fun p hp x hx => sm _ ?_) ?_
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
    simp only [dealt.session.block.steer_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    have n : (Slice.len void).val = a.length := by simpa using lv
    rw [n] at h1 h2
    exact ⟨_, rfl, h1, fun k hk => h2 k hk hk⟩

theorem score_loop (c : Ctx key S O live ℓ) (p : engine.Passed) (z : Passed) (hz : IsPassed (S.blocks, S.size) p z)
    (v : alloc.vec.Vec dealt.session.block.Block) (b n : Usize) (hb : b.val < S.blocks) (hv : b.val < v.length) (early drawn) (ct mu : Digest)
    (tr : Bytes) (a : List Try) (hd : DrawnIs S O tr b.val drawn a) (hn : n.val = S.size)
    (l : List ℕ) (f : Flow) (d) (g : Gives d f 0) (picks : alloc.vec.Vec (Option glaze.steer.Pick)) (hp : Picked O (bytes mu.val) l a picks.val)
    (scores : zeroize.Zeroizing (alloc.vec.Vec I64)) (out : alloc.vec.Vec U8) (h1 : scores.val.val = []) (h2 : out.val = []) (m : Bytes) :
    Runs (dealt.session.block.Pool.score_loop ⟨0#usize, n⟩ n key.turn p v b early drawn.fixed drawn.salts drawn.void drawn.latents drawn.nonces drawn.sd
        drawn.cm ct key.group.val picks d scores out (alloc.vec.Vec.new _))
      (a.zipIdx.foldlM (fun (y : List (Option (glaze.steer.Pick × ℤ) × ℕ) × ℕ) (w : Try × ℕ) =>
        match if w.1.void then none else O.steer (bytes mu.val) ((l.drop (1536 * w.2)).take 1536) with
        | none => (pure (y.1 ++ [(none, 0)], y.2) : P _)
        | some c => do
          let r ← ends (O.score c w.1.latent f y.2)
          let n ← orElse .Own r.1
          pure (y.1 ++ [(some (c, n), ((n + 2 ^ 12 - thirteen z.own (13 * (b.val * S.size + w.2))) % 2 ^ 13).toNat)], r.2)) ([], 0) m).run
      fun (r : core.result.Result (alloc.vec.Vec U8) Abort × engine.Passed × alloc.vec.Vec dealt.session.block.Block) y => match y with
        | .ok z => ∃ out x w, r = (.Ok out, p, w) ∧ w.val = v.val.set b.val (.Scored early drawn ct x) ∧
            After a S.size x.picks.val x.scores.val.val x.sent.val out.val z.1.1
        | .error e => r = (.Err e, p, v) := by
  obtain ⟨d1, -, -, -, d5, -, d8⟩ := hd
  obtain ⟨-, -, q3, -, -, q6, q7, -⟩ := hz
  dsimp only at q6
  have mx := c.words.max
  obtain ⟨-, -, sb, sz, -, sn⟩ := c.layout
  unfold dealt.session.block.Pool.score_loop
  refine Runs.list_loop a _ _ (fun k x y => Gives x.1 f y.2 ∧ After a k (picks.val.take k) x.2.1.val.val x.2.2.2.val x.2.2.1.val y.1)
    _ n (hn.trans d1.symm) _ _ m ⟨g, by dsimp only; rw [h1, h2]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ h => nomatch (List.getElem?_nil.symm.trans h)⟩⟩ ?_ ?_
  · rintro k it it' ⟨d, scores, out, sent⟩ ⟨y, i⟩ hk e ⟨g, af⟩
    dsimp only at g af ⊢
    have l2 : scores.val.val.length = k.val := by simpa [ints, af.1] using congrArg List.length af.2.2.1
    have l3 : sent.val.length = k.val := by simpa [nats, af.1] using congrArg List.length af.2.2.2.1
    have l4 : out.val.length = 2 * k.val := by
      rw [← bytes_length, af.2.2.2.2.1, Nm.flat_length _ 2 (fun _ => Nm.two_length _), af.1]
    simp only [dealt.session.block.Pool.score_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    obtain ⟨ep, tq⟩ := hp.2 k.val hk
    have lk : k.val < picks.val.length := hp.1 ▸ hk
    refine Runs.step ?_; step as ⟨q, eq⟩
    have nx : picks.val.take (k.val + 1) = picks.val.take k.val ++ [q] := by rw [List.take_succ_eq_append_getElem lk, eq]
    rw [List.getElem?_eq_getElem lk, ← eq] at ep
    rw [← Option.some.inj ep] at tq ⊢
    clear ep eq
    rcases q with _ | pk
    · refine Runs.some ?_
      simp only [lift, bind_tc_ok, Cm.deref_mut, uncurry_apply_pair]
      step with extend_spec out (core.num.U16.to_le_bytes 0#u16).to_slice (by simp; omega) as ⟨o1, ho⟩
      step as ⟨s1, hs1⟩
      step as ⟨t1, ht1⟩
      refine ⟨_, rfl, g, ?_⟩
      simp only [ho, nx, hs1, ht1]
      exact af.snoc none 0#i64 0#u16 _ rfl (Refine.Pingo.Sr.two_bytes _) fun _ _ h => nomatch h
    have lt : k.val < drawn.latents.val.length := by rw [d5]; simpa using hk
    dsimp only
    refine Runs.step ?_; step as ⟨x, ex⟩
    obtain rfl : x = a[k.val].latent := by simp [ex, d5]
    simp only [run_bind, run_ends, Option.bind_eq_bind, Option.bind_map]
    refine Runs.bind (c.meets.score d f i pk _ g (tq pk rfl).1 (d8 k.val _ (List.getElem?_eq_getElem hk)).2.1) ?_
    rintro ⟨o, d'⟩ ⟨s, i'⟩ - ⟨eo, g', ro⟩
    dsimp only at eo g' ro
    subst eo
    rcases o with _ | s
    · simp only [uncurry_apply_pair, core.option.Option.ok_or, bind_tc_ok, branch_err, residual_err]
      exact Runs.ok (by simp)
    simp only [uncurry_apply_pair, core.option.Option.ok_or, bind_tc_ok, branch_ok]
    refine Runs.some ?_
    have s13 : pingo.params.SCORE_BITS.val = 13 := by simp [pingo.params.SCORE_BITS]
    have room : b.val * S.size + S.size ≤ S.blocks * S.size := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb
    have bn : b.val * n.val = b.val * S.size := by rw [hn]
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    rw [s13, e5, e4, bn] at e6
    have lo : (alloc.vec.Vec.deref p.own).length = z.own.length := by rw [← q3]; simp [nats]
    step with thirteen_spec (alloc.vec.Vec.deref p.own) i6 (by omega) (fun x hx => q7 _ (q3 ▸ List.mem_map_of_mem (deref_val p.own ▸ hx))) as ⟨mask, em, _⟩
    rw [deref_val, q3, e6] at em
    simp only [lift, bind_tc_ok]
    have li : relation.LIFT ⦃ r => r.val = 4096 ⦄ := by
      unfold relation.LIFT
      step as ⟨r, hr, _⟩
      rw [hr]; simp [Int.shiftLeft_eq, I64.size, I64.numBits, Int.bmod]
    step with li as ⟨j0, ej0⟩
    step as ⟨j1, ej1⟩
    have vj : j1.val = 8192 := by rw [ej1, s13]; simp [Nat.shiftLeft_eq, U16.size, U16.numBits]
    step as ⟨j2, ej2⟩
    simp only [_root_.ct.open, bind_tc_ok, Cm.deref_mut, uncurry_apply_pair]
    have vo := lifted_val s j0 mask j2 ej0 (by omega)
    generalize (core.num.U16.wrapping_sub (core.num.U16.wrapping_add (IScalar.hcast .U16 s) (IScalar.hcast .U16 j0)) mask &&& j2) = o at vo ⊢
    step with extend_spec out (core.num.U16.to_le_bytes o).to_slice (by simp; omega) as ⟨o1, ho1⟩
    step as ⟨s1, hs1⟩
    step as ⟨t1, ht1⟩
    rw [em] at vo
    refine ⟨_, rfl, g', ?_⟩
    simp only [ho1, nx, hs1, ht1, ← vo]
    refine af.snoc (some (pk, s.val)) s o _ rfl (Refine.Pingo.Sr.two_bytes _) ?_
    rintro _ _ ⟨⟩
    exact ⟨(tq pk rfl).1, ro _ rfl, fun z hz => by cases (List.getElem?_eq_getElem hk).symm.trans hz; exact (tq pk rfl).2⟩
  · rintro it it' ⟨d, scores, out, sent⟩ y e ⟨-, af⟩
    rw [List.take_of_length_le hp.1.le] at af
    simp only [dealt.session.block.Pool.score_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨_, back, _, hb⟩
    subst hb
    exact ⟨_, rfl, out, _, _, rfl, alloc.vec.Vec.set_val_eq .., d1 ▸ af⟩
end Sr

variable [Dealing] {key : key.dealt.Key} {S : Signer} {O : Outside} {live p s} (c : Ctx key S O live p.layout) (h : Stands S O live key p s)
include c h
theorem score_step (x : Slice U8) (fresh) : Runs (dealt.session.block.Pool.score p x fresh)
    (S.blocking (fun y _ _ _ b => S.score O y b (bytes fresh.val)) (bytes x.val) s) (Gave (Stands S O live key)) := by
  unfold dealt.session.block.Pool.score
  obtain rfl := h.1
  simp only [Cm.arc, bind_tc_ok]
  split <;> try exact unready h (by simp [*]) _ _
  rename_i pool ready he
  obtain ⟨y, tr, linked, v, rfl, hs⟩ := h.ready he
  refine block_frame h.1 h.2.1 hs x _ _ (fun e q r => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]) ?_
  intro b u q r hb _ _ _ l hu hr ha
  have hq : bytes q.pid.val = y.pid := hr.1
  have lq : q.blocks.val.length = S.blocks := hr.2.2.2.2.2.2.2.2.1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  generalize y.blocks[b.val]! = v at hu ha ⊢
  cases u <;> cases v <;> first | exact hu.elim | exact Runs.ok (Leaves.err hr) | skip
  rename_i early drawn bound e a ct mu cms padded
  obtain ⟨he, hd, rfl, rfl, rfl, rfl, lc⟩ := hu
  have hw := c.words
  have t25 := c.isKey.group.sizes.1
  simp only [Signer.score, run_bind]
  refine (t25 ▸ arrays_reads l 48#usize p.key.val.group.val.d.row.t).bind (fun sds r' z s' _ hz l' _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (Leaves.err hr)
  obtain ⟨rfl, lz⟩ := hz
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_done]
  refine Runs.step (spec_mono (done_spec l') ?_)
  rintro _ rfl
  split_ifs with hs0
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok (Leaves.err hr)
  simp only [branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_some]
  rw [bytes_length] at lc
  refine Runs.step (spec_mono (open_is hw c.isKey.group c.layout q.pid b (alloc.vec.Vec.deref bound.cms)
    (alloc.vec.Vec.deref bound.padded) (alloc.vec.Vec.deref sds) (by simp at lz ⊢; omega)) fun r7 h7 => ?_)
  simp only [deref_val, hq] at h7
  rw [Sr.run_lifted]
  rcases ho : S.opened y.pid b.val (bytes bound.cms.val) (bytes bound.padded.val) (sds.val.map (bytes ·.val)) with e7 | cl <;> rw [ho] at h7 <;> rw [ho] <;>
    rcases r7 with cells | e8 <;> first | exact h7.elim | skip
  · cases h7
    simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok (Leaves.err hr)
  obtain ⟨o1, o2⟩ := Sr.opened_ok ho
  simp only [branch_ok, bind_tc_ok, Except.map, Option.bind_some]
  refine Runs.step (spec_mono (Sr.steer_all_spec c bound.mu _ _ a hd.1 ((deref_val _).trans hd.2.2.2.1) cl (by rw [deref_val]; exact h7) o1
    fun v hv => (o2 v hv).trans_le (by rcases c.isKey.group.sizes.2.2.2 with e | e <;> simp [e])) fun picks hp => ?_)
  refine Runs.step (spec_mono (draws_spec c q.pid b 7#u8 fresh) fun d hd1 => ?_)
  rw [hq, show byte 7#u8 = 7 from rfl] at hd1
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  obtain ⟨-, na, -, sz, -⟩ := c.layout
  have mx := hw.max
  refine Runs.step ?_
  step as ⟨i2, hi2⟩
  refine Runs.bind (Sr.score_loop c q.passed y.passed hr.2.1 q.blocks b _ hb (hb.trans_eq lq.symm) early drawn bound.ct bound.mu tr a hd na cl
    _ d hd1 picks hp ⟨alloc.vec.Vec.with_capacity I64 p.layout.attempts⟩ (alloc.vec.Vec.with_capacity U8 i2) rfl rfl s') ?_
  rintro _ (e9 | z) - h9
  · cases h9; exact Runs.ok (Leaves.err hr)
  obtain ⟨out, x', w, rfl, h2, a1, a2, a3, a4, a5, a6⟩ := h9
  refine Runs.ok (Leaves.put (u := .Scored early drawn bound.ct x') hr hb (by simp)
    ⟨he, hd, rfl, by simp [a1], by simp [a2], by simp [a3], a4, by simp [a1], fun k c' n hk => ?_⟩ (ha (by simp)) h2 a5)
  rw [List.getElem?_map, Option.map_eq_some_iff] at hk
  obtain ⟨⟨_, o⟩, hk, rfl⟩ := hk
  exact a6 k c' n o hk

end Refine.PingoHelped.Dealt
