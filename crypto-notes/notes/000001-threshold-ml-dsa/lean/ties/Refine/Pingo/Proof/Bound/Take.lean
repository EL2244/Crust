import Refine.Pingo.Proof.Bound.Stands
/-! # The frame of a step on a block -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Bound
variable {Γ : Family} [Keys] [Kind] [Wait] {key : key.Key} {K : Signer Γ} {O : Outside} {live}

/-- The pool p after a step on a block, with the inner part q and the blocks v. -/
abbrev moved (p : session.bound.Pool) (q : session.Rooted) (ready : session.Ready) (v : alloc.vec.Vec session.bound.Block) : session.bound.Pool :=
  { p with plain := { p.plain with stage := .Ready q ready }, blocks := v }
/-- What take leaves: block b is used up inside (q) and outside (s1), and u is its state. -/
structure Took (K : Signer Γ) (O : Outside) (p : session.bound.Pool) (pool : session.Rooted) (x : Pool) (tr : Bytes) (h : List Held) (b : ℕ)
    (u : session.bound.Block) (q : session.Rooted) (s1 : Slice session.bound.Block) : Prop where
  lt : b < K.blocks
  held : HeldIs K O x.pid tr b u h[b]!
  rooted : @RootedIs Γ K O tr loose q { x with blocks := x.blocks.set b .used }
  (pid : bytes q.pid.val = x.pid) (coins : q.coins = pool.coins) (kappa : q.kappa = pool.kappa)
  ahead : h[b]! ≠ .used → ∀ v ∈ q.ahead.val[b]?, @AheadIs Γ K x.pid b loose v.val x.ahead[b]!
  outer : s1.val = p.blocks.val.set b .Used
  (inner : q.blocks.val.length = K.blocks) (len : s1.val.length = K.blocks)

omit [Keys] [Wait] in
theorem blocks_set {tr v x h} (hb : Blocks K O tr v x h) (b : ℕ) (u y z) (hu : HeldIs K O x.pid tr b u y) (hz : z = .idle ∨ z = .used ∧ y = .used) :
    Blocks K O tr (v.set b u) { x with blocks := x.blocks.set b z } (h.set b y) ∨ x.blocks.length ≤ b ∨ K.blocks ≤ b := by
  by_cases l1 : x.blocks.length ≤ b
  · exact .inr (.inl l1)
  by_cases l2 : K.blocks ≤ b
  · exact .inr (.inr l2)
  obtain ⟨b1, b2, b3⟩ := hb
  refine .inl ⟨by simpa using b1, by simpa using b2, fun i w hw => ?_⟩
  by_cases e : b = i
  · subst e
    have e1 : (h.set b y)[b]! = y := by rw [getElem!_pos _ _ (by simp; omega)]; simp
    have e2 : (x.blocks.set b z)[b]! = z := by rw [getElem!_pos _ _ (by simp; omega)]; simp
    obtain rfl : u = w := by simpa [List.getElem?_set_self (show b < v.length by omega)] using hw
    dsimp only; rw [e1, e2]; exact ⟨hu, hz⟩
  · have e1 : (h.set b y)[i]! = h[i]! := by simp [List.getElem?_set_ne e]
    have e2 : (x.blocks.set b z)[i]! = x.blocks[i]! := by simp [List.getElem?_set_ne e]
    dsimp only; rw [e1, e2]; exact b3 i w (by simpa [List.getElem?_set_ne e] using hw)

variable {p : session.bound.Pool} {pool ready x tr m h}
set_option linter.unusedSectionVars false
theorem parts (st : Stands K O live key p (.ready x tr m, h)) (hp : p.plain.stage = .Ready pool ready) :
    p.plain.key.val = key ∧ IsLayout K p.plain.layout ∧ @RootedIs Γ K O tr loose pool x ∧ bytes ready.tr.val = tr ∧ Listing K pool x ready.roots m ∧
    p.late = Kind.late ∧ (Wait.stage = none ∧ p.waiting = none) ∧ Blocks K O tr p.blocks.val x h := by
  obtain ⟨⟨a, b, c⟩, d, e, f⟩ := st
  rw [hp] at c
  exact ⟨a, b, c.1, c.2.1, c.2.2, d, e.none nofun, f⟩

/-- The state after a step: the inner block is z (by w), and the outer one y (by u). -/
theorem Took.stands (st : Stands K O live key p (.ready x tr m, h)) (hp : p.plain.stage = .Ready pool ready) {b u q s1}
    (t : Took K O p pool x tr h b u q s1) {q' : session.Rooted} {z y u'} {v : alloc.vec.Vec session.bound.Block}
    (hq : @RootedIs Γ K O tr loose q' { x with blocks := x.blocks.set b z }) (hk : q'.kappa = q.kappa) (hu : HeldIs K O x.pid tr b u' y)
    (hz : z = .idle ∨ z = .used ∧ y = .used) (hv : v.val = s1.val.set b u') :
    Stands K O live key (moved p q' ready v) (.ready { x with blocks := x.blocks.set b z } tr m, h.set b y) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := parts st hp
  refine ⟨⟨a1, a2, hq, a4, a5.1, a5.2.1, fun a => ⟨?_, (a5.2.2 a).2⟩⟩, a6, wait_none a7, ?_⟩
  · have := (a5.2.2 a).1; unfold KappaIs at this ⊢; dsimp only; rw [hk, t.kappa]; exact this
  · dsimp only
    rw [hv, t.outer, List.set_set]
    have := t.lt; have := a3.2.2.2.2.2.1
    exact (blocks_set a8 b u' y z hu hz).resolve_right (by omega)
/-- A refusal leaves the block used up. -/
theorem Took.fails (st : Stands K O live key p (.ready x tr m, h)) (hp : p.plain.stage = .Ready pool ready) {b u q s1}
    (t : Took K O p pool x tr h b u q s1) {v : alloc.vec.Vec session.bound.Block} (hv : v.val = s1.val) :
    Stands K O live key (moved p q ready v) (.ready { x with blocks := x.blocks.set b .used } tr m, h.set b .used) :=
  t.stands st hp (u' := .Used) t.rooted rfl trivial (.inr ⟨rfl, rfl⟩) (by rw [hv, t.outer, List.set_set])

/-- The state that blocking gives for the result of a step. -/
def next (x : Pool) (tr : Bytes) (m : List Roots) (h : List Held) (b : ℕ) : Except Abort ((Bytes × Held) × Bytes) → Except Abort Bytes × State
  | .ok (r, _) => (.ok r.1, .ready { x with blocks := x.blocks.set b (if r.2 matches .used then .used else .idle) } tr m, h.set b r.2)
  | .error e => (.error e, .ready { x with blocks := x.blocks.set b .used } tr m, h.set b .used)

/-- The frame with the state after the step left to the caller. -/
theorem frame (c : Ctx key K O live) (st : Stands K O live key p (.ready x tr m, h)) (hp : p.plain.stage = .Ready pool ready) (req : Slice U8)
    (f : Pool → Bytes → List Roots → ℕ → Held → P (Bytes × Held)) (s0 : Slice session.bound.Block) (h0 : s0.val = p.blocks.val)
    (k : core.result.Result (Usize × session.bound.Block) Abort × session.Rooted × Slice session.bound.Block × wire.Reader →
      Result (core.result.Result (alloc.vec.Vec U8) Abort × session.bound.Pool))
    (err : ∀ e q s1 r, ∃ v : alloc.vec.Vec _, v.val = s1.val ∧ k (.Err e, q, s1, r) = ok (.Err e, moved p q ready v))
    (go : ∀ (b : Usize) u q s1 r, 2 ≤ req.length → b.val = number ((bytes req.val).take 2) → Left r ((bytes req.val).drop 2) →
      Took K O p pool x tr h b.val u q s1 → Runs (k (.Ok (b, u), q, s1, r)) (f x tr m b.val h[b.val]! ((bytes req.val).drop 2)).run
        fun r y => Gave (Stands K O live key) r (next x tr m h b.val y)) :
    Runs (wire.Reader.new req >>= fun r => session.bound.take pool s0 r >>= k) (blocking f (bytes req.val) (.ready x tr m, h))
      (Gave (Stands K O live key)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := parts st hp
  have nb : x.blocks.length = K.blocks := a3.2.2.2.2.2.1
  have same {v : alloc.vec.Vec _} (hv : v.val = s0.val) : Stands K O live key (moved p pool ready v) (.ready x tr m, h) :=
    ⟨⟨a1, a2, a3, a4, a5⟩, a6, wait_none a7, by dsimp only; rw [hv, h0]; exact a8⟩
  refine Runs.step (spec_mono (reader_new_spec req) fun r ⟨_, l0⟩ => ?_)
  unfold session.bound.take
  rw [bind_assoc]
  refine Runs.step (spec_mono (@take_block Γ r _ _ loose key K O live c tr pool x a3 l0) ?_)
  rintro ⟨y, q, r'⟩ ⟨-, hy⟩
  simp only [blocking, nb]
  split_ifs at hy ⊢ with h1 h2
  · obtain ⟨rfl, rfl⟩ := hy
    obtain ⟨v, hv, e⟩ := err .Malformed q s0 r'
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, e]; exact Runs.ok ⟨rfl, same hv⟩
  · obtain ⟨rfl, rfl⟩ := hy
    obtain ⟨v, hv, e⟩ := err .Refused q s0 r'
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, e]; exact Runs.ok ⟨rfl, same hv⟩
  obtain ⟨b, u, rfl, hb, l, -, hq, e1, e2, e3, ha⟩ := hy
  rw [← hb] at h2 ⊢
  have lv : b.val < s0.val.length := by rw [h0, a8.1]; omega
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, bind_assoc]
  refine Runs.step ?_
  step as ⟨z, hw, hback⟩
  obtain ⟨w, back⟩ := z
  dsimp only at hw hback
  have g := a8.2.2 b.val w (by rw [hw, ← h0]; exact List.getElem?_eq_getElem _)
  have t : Took K O p pool x tr h b.val w q (back .Used) := ⟨by omega, g.1, hq, e1 ▸ a3.1, e2, e3,
    fun ne => ha fun e => g.2.elim (fun i => nomatch e.symm.trans i) fun i => ne i.2, by simp [hback, h0], hq.2.2.2.2.1,
    by simp [hback, h0, a8.1]⟩
  have run := go b w q _ r' (by simp only [bytes, List.length_map] at h1; simp only [Slice.length]; omega) hb l t
  simp only [uncurry_apply_pair, bind_tc_ok]
  revert run
  rcases (f x tr m b.val h[b.val]! ((bytes req.val).drop 2)).run with _ | (e | ⟨y, _⟩) <;> exact id

/-- put gives the block back: idle inside, u outside. -/
theorem put_spec {b : Usize} {u q s1} (t : Took K O p pool x tr h b.val u q s1) (u') : session.bound.put q s1 b u' ⦃ q' s2 =>
    (∃ w : alloc.vec.Vec _, q' = { q with blocks := w } ∧ w.val = q.blocks.val.set b.val .Idle) ∧ s2.val = s1.val.set b.val u' ⦄ := by
  unfold session.bound.put
  have := t.lt; have := t.inner; have := t.len
  step as ⟨_, b1, _, h1⟩
  step as ⟨_, b2, g2, h2⟩
  step as ⟨s3, h3⟩
  · simp [h2]; omega
  exact ⟨⟨_, rfl, by simp [h1]⟩, by simp [h3, h2]⟩

/-- What a step of block b leaves: its reply with a new state of the block, or its refusal. -/
def Leaves (K : Signer Γ) (O : Outside) (p : session.bound.Pool) (q : session.Rooted) (ready : session.Ready) (s1 : Slice session.bound.Block)
    (x : Pool) (tr : Bytes) (b : ℕ) (r : core.result.Result (alloc.vec.Vec U8) Abort × session.bound.Pool) :
    Except Abort ((Bytes × Held) × Bytes) → Prop
  | .ok y => ∃ out u w v, r = (.Ok out, moved p { q with blocks := w } ready v) ∧ bytes out.val = y.1.1 ∧ w.val = q.blocks.val.set b .Idle ∧
      v.val = s1.val.set b u ∧ HeldIs K O x.pid tr b u y.1.2 ∧ y.1.2 ≠ .used
  | .error e => ∃ v, r = (.Err e, moved p q ready v) ∧ v.val = s1.val

/-- The frame of Commit, Reveal, Score and Prove. Before it, simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]. -/
theorem block_frame (c : Ctx key K O live) (st : Stands K O live key p (.ready x tr m, h)) (hp : p.plain.stage = .Ready pool ready) (req : Slice U8)
    (f : Pool → Bytes → List Roots → ℕ → Held → P (Bytes × Held)) (s0 : Slice session.bound.Block) (h0 : s0.val = p.blocks.val)
    (k : core.result.Result (Usize × session.bound.Block) Abort × session.Rooted × Slice session.bound.Block × wire.Reader →
      Result (core.result.Result (alloc.vec.Vec U8) Abort × session.bound.Pool))
    (err : ∀ e q s1 r, ∃ v : alloc.vec.Vec _, v.val = s1.val ∧ k (.Err e, q, s1, r) = ok (.Err e, moved p q ready v))
    (used : ∀ b s y, (f x tr m b .used s).run ≠ some (.ok y))
    (go : ∀ (b : Usize) u q s1 r s, Left r s → Took K O p pool x tr h b.val u q s1 →
      Runs (k (.Ok (b, u), q, s1, r)) (f x tr m b.val h[b.val]! s).run (Leaves K O p q ready s1 x tr b.val)) :
    Runs (wire.Reader.new req >>= fun r => session.bound.take pool s0 r >>= k) (blocking f (bytes req.val) (.ready x tr m, h))
      (Gave (Stands K O live key)) := by
  refine frame c st hp req f s0 h0 k err fun b u q s1 r _ _ l t => (go b u q s1 r _ l t).mono ?_
  rintro _ (e | ⟨⟨out', y⟩, s'⟩) hy
  · rintro ⟨v, rfl, hv⟩; exact ⟨rfl, t.fails st hp hv⟩
  rintro ⟨out, u', w, v, rfl, e, hw, hv, hu, ne⟩
  have z : ∀ y : Held, y ≠ .used → (next x tr m h b.val (.ok ((out', y), s'))).2 =
      (.ready { x with blocks := x.blocks.set b.val .idle } tr m, h.set b.val y) := fun y ne => by cases y <;> first | rfl | exact (ne rfl).elim
  refine ⟨e, ?_⟩
  rw [z y ne]
  exact t.stands st hp (@RootedIs.put Γ _ loose K O tr q x b.val t.rooted t.lt .Idle .idle (.inr trivial)
    (.inr (t.ahead fun e => used _ _ _ (by rw [← e]; exact hy))) w hw) rfl hu (.inl rfl) hv

/-- A stage that is not ready refuses and stays. -/
theorem unready {s} (st : Stands K O live key p s) (hp : ∀ a b, p.plain.stage ≠ .Ready a b) (f req) :
    Runs (ok (.Err .Refused, p)) (blocking f req s) (Gave (Stands K O live key)) := by
  obtain ⟨s, h⟩ := s
  have := st.1.2.2
  cases s <;> first | exact Runs.ok ⟨rfl, st⟩ | skip
  cases e : p.plain.stage <;> rw [e] at this <;> first | exact this.elim | exact (hp _ _ e).elim
/-- A ready stage of the code stands for a ready state. -/
theorem ready_of {s} (st : Stands K O live key p s) (hp : p.plain.stage = .Ready pool ready) : ∃ x tr m h, s = (.ready x tr m, h) := by
  obtain ⟨s, h⟩ := s
  have := st.1.2.2
  rw [hp] at this
  cases s <;> first | exact this.elim | exact ⟨_, _, _, _, rfl⟩

omit [Keys] [Wait] in
theorem equal_spec (a b : Slice U8) (h : a.length = b.length) :
    session.bound.equal a b ⦃ r => r.val = if bytes a.val = bytes b.val then 255 else 0 ⦄ := by
  unfold session.bound.equal session.bound.equal_loop
  have : loop (fun (x : Span × U8) => session.bound.equal_loop.body a b x.1 x.2) (⟨0#usize, a.len⟩, 0#u8) ⦃ d => (d = 0#u8 ↔ a.val = b.val) ⦄ := by
    refine index_loop _ (fun k d => (d = 0#u8 ↔ ∀ i < k, a.val[i]? = b.val[i]?)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' d hi e q
      simp only [session.bound.equal_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      have hi' : i.val < a.val.length := by simpa using hi
      have hb : i.val < b.val.length := by simp at h; omega
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      refine ⟨_, rfl, ?_⟩
      rw [Nat.forall_lt_succ_right, ← q, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hb, ← hx, ← hy, Option.some_inj]
      have u (p q : U8) : p = q ↔ p.bv = q.bv := ⟨congrArg _, fun e => by cases p; cases q; cases e; rfl⟩
      rw [u, u d, u x]
      exact BitVec.or_eq_zero_iff.trans (and_congr_right' BitVec.xor_eq_zero_iff)
    · rintro it it' d e q
      simp only [session.bound.equal_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, q.trans ⟨fun c => List.ext_getElem? fun i => ?_, fun c i _ => by rw [c]⟩⟩
      by_cases g : i < a.val.length
      · exact c i (by simpa using g)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp at h; omega)]
  step with this as ⟨d, hd⟩
  simp only [lift, bind_tc_ok]
  step as ⟨e, he⟩
  step as ⟨f, hf, hv⟩
  have key : ∀ z : BitVec 8, (((z.setWidth 32 - 1#32) >>> 8).setWidth 8).toNat = if z = 0#8 then 255 else 0 := by decide +kernel
  have u : d = 0#u8 ↔ d.bv = 0#8 := ⟨congrArg _, fun e => by cases d; cases e; rfl⟩
  simp only [bytes_inj, ← hd, u, ← key]
  show (UScalar.cast .U8 f).bv.toNat = _
  rw [UScalar.cast_bv_eq, hv, he]; rfl

theorem pass_spec (c : Ctx key K O live) (o i j : Place Γ) (x k y z : Usize) (ct : Digest) (hx : x.val = o) (hy : y.val = K.party i) (hz : z.val = K.party j) :
    session.bound.pass key x ct k y z ⦃ g => bytes g.val.val = pass K o (bytes ct.val) k.val i j ⦄ := by
  unfold session.bound.pass
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.new]
  step with input_spec c.words ct as ⟨v, hv⟩
  step with c.pairs_spec o _ hx as ⟨a, ha⟩
  step with pair_spec c o _ hx as ⟨g, hg⟩
  have nm : Named (Rust.toStr "pingo/pass") "pingo/pass" := ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
  step with one_spec nm a g as ⟨t, ht⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair, core.array.Array.index_mut,
    core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.SliceIndexRangeFullSlice.index_mut]
  step with Mldsa.squeeze_spec t _ ht as ⟨t', w, h1, h2, h3⟩
  rw [Glaze.back_val _ _ (by simpa using h1), h2]
  simp [pass, Signer.ofPair, ha, hg, hv, nats, hy, hz]

end Bound
end Refine.Pingo
