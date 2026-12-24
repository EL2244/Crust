import Refine.Nunatak.Proof.Signer.Bytes
import Refine.Nunatak.Proof.Signer.Sides
/-! # The halves of the adder -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open Aeneas.Std.WP nunatak.engine
open _root_.Nunatak.Adder (Bit Local bit)

theorem now_side : modelSide (now I st) = sideAt I.rq.plan (theirsN st) := by
  have : nonceOpenings I.rq.plan = I.nonceOpenings := rfl
  unfold now sideAt
  split
  · rw [if_neg (by omega)]; rfl
  · rw [if_pos (by omega)]; rfl
theorem now_words : sideWords I (modelSide (now I st)) = halfWords I.rq.plan (theirsN st) := by rw [now_side]; rfl
theorem now_base (l : theirsN st < I.total) : base I (now I st) ≤ theirsN st ∧
    theirsN st - base I (now I st) < (shape (now I st)).n - 3 := by
  have : I.nonceOpenings ≤ 16 := by unfold Inputs.nonceOpenings; split <;> omega
  unfold now Inputs.total at *
  split <;> simp only [base, shape] <;> omega
theorem Fixed.items (f : Fixed S I P x) (s : Side) : I.rq.plan.items s ≤ 64 := by
  cases s
  exacts [f.caps.2.1, f.caps.2.2.2.2.1]
theorem Fixed.words (f : Fixed S I P x) (o) : halfWords I.rq.plan o ≤ 1536 :=
  Nat.mul_le_mul (f.items _) (itemWords_pos _).2
/-- The signer's half of the next opening, on a coordinate of its side. -/
theorem myHalf_now (f : Fixed S I P x) {c} (hc : c < 64 * sideWords I (modelSide (now I st))) :
    I.myHalf P st (theirsN st) (split (modelSide (now I st)) c).1 (wide _ (split (modelSide (now I st)) c).2) =
      let p := 3 + (theirsN st - base I (now I st))
      (ownLocals I P st (now I st) c).sends (rBits I st (modelSide (now I st)) c) (shape (now I st)) p
        (shareAt (shape (now I st)) (ownLocals I P st (now I st) c) (rBits I st (modelSide (now I st)) c)
          (eBits I st (modelSide (now I st)) c) p) := by
  have k : (split (modelSide (now I st)) c).1.val < I.rq.plan.items (modelSide (now I st)) := by
    have q : c / (modelSide (now I st)).coords < I.rq.plan.items (modelSide (now I st)) := by
      rw [coords_eq]; exact Nat.div_lt_of_lt_mul (by rw [sideWords] at hc; nlinarith)
    exact (Nat.mod_eq_of_lt (q.trans_le (f.items _))).trans_lt q
  unfold Inputs.myHalf
  by_cases d : I.nonceOpenings ≤ theirsN st
  · rw [show now I st = .Commit from if_pos d] at k ⊢
    rw [if_neg (Nat.not_lt.2 d), if_neg (Nat.not_lt.2 d)]
    exact if_neg (Nat.not_le.2 k)
  · rw [show now I st = .Nonce from if_neg d] at k ⊢
    rw [if_pos (Nat.not_le.1 d), if_pos (Nat.not_le.1 d)]
    exact (if_neg (Nat.not_le.2 k)).trans (dif_pos (split .nonce c).2.isLt)
theorem Built.agree {e} (b : Built I P st x e) (h : Agree (theirsN st) st st') (t : theirsN st' = theirsN st) :
    Built I P st' x e := by
  have n : now I st' = now I st := by rw [now, t]; rfl
  refine ⟨?_, ?_, ?_⟩
  · have := b.nonce
    obtain o | ⟨e, o⟩ := Option.eq_none_or_eq_some x.nonce <;> rw [o] at this ⊢
    exacts [this, ⟨this.1, t ▸ this.2.agree h (by simp [base])⟩]
  · have := b.commit
    obtain o | ⟨e, o⟩ := Option.eq_none_or_eq_some x.commit <;> rw [o] at this ⊢
    · rw [t, ownLocals_eq st' st]; exact this
    · exact ⟨t ▸ this.1, t ▸ this.2.agree h (by have := this.1; simp only [base]; omega)⟩
  · rw [n, t]
    refine ⟨b.next.1, b.next.2.agree h ?_⟩
    unfold now; split <;> simp only [base] <;> omega
theorem got_agree {n} (g : GotAt I st .nonce x.nonce_got n ∧ GotAt I st .commit x.commit_got (n - I.nonceOpenings))
    (h : Agree n st st') : GotAt I st' .nonce x.nonce_got n ∧ GotAt I st' .commit x.commit_got (n - I.nonceOpenings) :=
  ⟨GotAt.agree (side := .Nonce) g.1 h fun j l => by simpa [base] using l,
    GotAt.agree (side := .Commit) g.2 h fun j l => by simp only [base]; omega⟩
/-- With the sides built, the relation of the adder needs the counts, the halves and what was received. -/
theorem Built.adding {e} (b : Built I P st x e) (c : x.done.val = theirsN st ∧ x.sent.val = mineN st ∧ theirsN st ≤ mineN st ∧
      mineN st ≤ theirsN st + 1 ∧ mineN st ≤ I.total) (h : ∀ o, ∀ y ∈ (halvesOf st true)[o]?, y = I.myHalf P st o)
    (g : GotAt I st .nonce x.nonce_got (theirsN st) ∧ GotAt I st .commit x.commit_got (theirsN st - I.nonceOpenings)) :
    Adding I P st x := by
  refine ⟨c, h, b.nonce, ?_, g⟩
  have := b.commit
  obtain o | ⟨e, o⟩ := Option.eq_none_or_eq_some x.commit <;> rw [o] at this ⊢
  exacts [⟨by omega, by omega, this.2⟩, this]
/-- The proofs have not begun while openings remain. -/
theorem Proving.early (h : Proving S I P st x) (l : theirsN st < I.total) (c : coinsIn st' = coinsIn st)
    (v : levelsIn st' = levelsIn st) (co : coinsOut st' = coinsOut st) (lo : levelsOut st' = levelsOut st)
    (m : mineN st = I.total → mineN st' = I.total) : Proving S I P st' x := by
  have p := h.prover
  obtain o | ⟨e, o⟩ := Option.eq_none_or_eq_some x.prover <;> rw [o] at p
  swap; exact absurd p.1 l.ne
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, -, a₉, a₀⟩ := h.counts
  refine ⟨?_, c ▸ h.coins, ?_, ?_, ?_⟩
  · rw [c, v, co, lo]; exact ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, fun y => by omega, fun y => m (a₉ y), a₀⟩
  · rw [o, co, lo]; exact p
  · rw [o]; intro y; cases y
  · rw [v, lo]; exact h.streams
theorem mineN_add (hs) : mineN (addMine st hs) = mineN st + hs.length := by rw [mineN, addMine_true, List.length_append]; rfl
theorem theirsN_add (g) : theirsN (addTheirs st g) = theirsN st + 1 := by rw [theirsN, addTheirs_false, List.length_append]; rfl

variable [nunatak.Ext] (R : Serves S I) (f : Fixed S I P x) (a : Adding I P st x)
section
include R f a
theorem pick {α : Type} (g : Option nunatak.adder.Evaluator → Result (core.result.Result α Abort))
    (Q : core.result.Result α Abort → nunatak.engine.Signer → Prop)
    (h : ∀ x' e, { x' with commit_held := x.commit_held, commit := x.commit } = x → Built I P st x' e →
      g (some e) ⦃ r => Q r x' ⦄) : (do
      let (r, self1) ← Signer.on_commit x
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val => if val = true then do let r1 ← g self1.commit; ok (r1, self1) else do let r1 ← g self1.nonce; ok (r1, self1)
      | .Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
          (core.convert.FromSame Abort) residual
        ok (r1, self1)) ⦃ r x' => Q r x' ⦄ := by
  refine spec_bind (on_commit_spec R f a) ?_
  rintro ⟨_, x'⟩ ⟨rfl, u, e, b⟩
  have n := b.next.1
  simp only [Std.uncurry_apply_pair, res_branch_ok, bind_tc_ok]
  unfold now at n
  by_cases d : I.nonceOpenings ≤ theirsN st
  · rw [if_pos d] at n
    rw [if_pos (by simpa), show x'.commit = some e from n]
    exact spec_bind (h x' e u b) fun r q => (spec_ok _).2 q
  · rw [if_neg d] at n
    rw [if_neg (by simpa using d), show x'.nonce = some e from n]
    exact spec_bind (h x' e u b) fun r q => (spec_ok _).2 q
theorem own_half (e : mineN st = theirsN st) (l : theirsN st < I.total) : Signer.half x ⦃ r x' => ∃ v, r = .Ok v ∧
    IsHalves I.rq.plan (mineN st) [v] [I.myHalf P st (mineN st)] ∧ Frame x x' ∧ x'.sent = x.sent ∧
    ∀ n : Usize, n.val = x.sent.val + 1 → Adding I P (addMine st [I.myHalf P st (mineN st)]) { x' with sent := n } ⦄ := by
  unfold Signer.half Signer.share
  refine spec_bind (pick R f a share_of (fun r x' => ∃ v, r = .Ok v ∧
    IsHalves I.rq.plan (mineN st) [v] [I.myHalf P st (mineN st)] ∧ Frame x x' ∧ x'.sent = x.sent ∧
    ∀ n : Usize, n.val = x.sent.val + 1 → Adding I P (addMine st [I.myHalf P st (mineN st)]) { x' with sent := n }) ?_) ?_
  · intro x' ev u b
    obtain ⟨⟨r, hr, at'⟩, -, dn, g⟩ := b.next.2
    unfold share_of
    refine spec_bind (adds.share _ _ _ _ _ at' (dn ▸ (now_base l).2)) fun v ⟨lv, hv⟩ => (spec_ok _).2 ⟨v, rfl, ?_, ?_, ?_, ?_⟩
    · rw [now_words] at lv
      refine ⟨rfl, fun i w hw y hy => ?_⟩
      obtain rfl : i = 0 := by have := (List.getElem?_eq_some_iff.1 hw).1; simpa using this
      obtain rfl : v = w := by simpa using hw
      obtain rfl : I.myHalf P st (mineN st) = y := by simpa using hy
      rw [Nat.add_zero, e]
      refine ⟨lv, Lane.bytes ?_ lv⟩
      rw [← now_side]
      intro c hc
      rw [hv c hc, myHalf_now f hc, hr, dn, (g c hc).1]
    · rw [← u]; rfl
    · rw [← u]
    · intro n hn
      obtain ⟨c₁, c₂, -⟩ := a.counts
      have ag : Agree (theirsN st) st (addMine st [I.myHalf P st (mineN st)]) := e ▸ agree_addMine _
      have b' := b.agree ag rfl
      refine Built.adding (e := ev) ⟨b'.1, b'.2, ?_, b'.3.2⟩ ?_ (fun o y hy => ?_) ?_
      · have := b'.3.1; revert this; cases now I _ <;> exact id
      · rw [mineN_add, show theirsN (addMine st _) = theirsN st from rfl]
        exact ⟨by rw [← c₁, ← u], by simp only [List.length_singleton]; omega, by omega, by simp [e], by simp; omega⟩
      · rw [addMine_true] at hy
        by_cases lo : o < mineN st
        · rw [List.getElem?_append_left lo] at hy
          exact (a.honest o y hy).trans ((agree_addMine _).mono lo.le).myHalf
        · have := (List.getElem?_eq_some_iff.1 hy).1
          obtain rfl : o = mineN st := by simp only [List.length_append, List.length_singleton, mineN] at *; omega
          obtain rfl : I.myHalf P st (mineN st) = y := by simpa [mineN] using hy
          exact (agree_addMine _).myHalf
      · have := got_agree a.got ag
        rw [← u] at this; exact this
  · rintro ⟨_, x'⟩ ⟨v, rfl, q⟩
    simp only [Std.uncurry_apply_pair, res_branch_ok, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, q⟩
theorem words_spec : Signer.words x ⦃ r x' => ∃ n, r = .Ok n ∧ n.val = halfWords I.rq.plan (theirsN st) ∧ Frame x x' ∧
    Adding I P st x' ⦄ := by
  unfold Signer.words
  refine pick R f a words_of _ fun x' ev u b => ?_
  obtain ⟨⟨r, -, at'⟩, -⟩ := b.next.2
  simp only [words_of, nunatak.adder.Evaluator.impl.r, bind_tc_ok, spec_ok]
  refine ⟨_, rfl, at'.known.1.1.trans now_words, by rw [← u]; rfl, b.adding ?_ a.honest ?_⟩
  · have := a.counts; rw [← u] at this; exact this
  · have := a.got; rw [← u] at this; exact this
end
/-- The other's half goes into the planes received. -/
theorem record_spec (f : Fixed S I P x) (a : Adding I P st x) (l : theirsN st < I.total) (half : Slice U64) {g}
    (n : half.val.length = halfWords I.rq.plan (theirsN st))
    (h : Lane (modelSide (now I st)) (I.rq.plan.items (modelSide (now I st))) half.val g) : Signer.record x half ⦃ x' =>
      { x' with nonce_got := x.nonce_got, commit_got := x.commit_got } = x ∧ Adding I P st x' ∧
      GotAt I (addTheirs st g) .nonce x'.nonce_got (theirsN st + 1) ∧
      GotAt I (addTheirs st g) .commit x'.commit_got (theirsN st + 1 - I.nonceOpenings) ⦄ := by
  obtain ⟨g₁, g₂⟩ := a.got
  obtain ⟨k₁, k₂⟩ := got_agree a.got (agree_addTheirs g)
  have nb := now_base l
  have dn := a.counts.1
  have put {side planes q} (s : now I st = side) (u : GotAt I st (modelSide side) planes (theirsN st - base I side))
      (v : GotAt I (addTheirs st g) (modelSide side) planes (theirsN st - base I side))
      (w : Shaped q ((modelSide side).n - 3) (sideWords I (modelSide side)) ∧ ∀ p, ∀ c < 64 * sideWords I (modelSide side),
        bitAt q p c = if p = theirsN st - base I side then laneAt half.val c else bitAt planes p c) :
      GotAt I st (modelSide side) q (theirsN st - base I side) ∧
        GotAt I (addTheirs st g) (modelSide side) q (theirsN st - base I side + 1) := by
    subst s
    refine ⟨⟨w.1, fun c hc j hj => by rw [w.2 j c hc, if_neg (by omega)]; exact u.2 c hc j hj⟩, w.1, fun c hc j hj => ?_⟩
    rw [w.2 j c hc]
    split
    · rename_i y
      rw [h c hc, y]
      simp only [gotBits, Inputs.sentOn, openingOf_base, addTheirs_false, show base I (now I st) + (theirsN st - base I (now I st)) =
        (halvesOf st false).length from by rw [← theirsN]; omega, List.getD_eq_getElem?_getD, List.getElem?_concat_length,
        Option.getD_some]
    · exact v.2 c hc j (by omega)
  have op : (if x.plan.fresh > 0#usize then nunatak.adder.Side.openings .Nonce else ok 0#usize) ⦃ k => k.val = I.nonceOpenings ⦄ := by
    have := f.caps.1
    unfold Inputs.nonceOpenings
    split
    · rw [if_pos (by scalar_tac)]; exact openings_shape .Nonce
    · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  rw [← now_words] at n
  unfold Signer.record
  refine spec_bind op fun k ek => ?_
  by_cases d : I.nonceOpenings ≤ theirsN st
  · have s : now I st = .Commit := if_pos d
    rw [s] at n nb
    rw [if_neg (by scalar_tac)]
    simp only [bind_assoc, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨j, ej⟩
    refine spec_bind (record_loop_spec half _ j g₂.1 (by rw [ej, ek, dn]; exact nb.2) n) fun q w => (spec_ok _).2 ?_
    rw [ej, ek, dn] at w
    obtain ⟨p₁, p₂⟩ := put s g₂ k₂ w
    have big : I.rq.plan.fresh = 0 ∨ 16 ≤ theirsN st := by unfold Inputs.nonceOpenings at d; split at d <;> omega
    refine ⟨rfl, ⟨a.1, a.2, a.3, a.4, g₁, p₁⟩, ⟨k₁.1, fun c hc j hj => k₁.2 c hc j ?_⟩, ?_⟩
    · rw [words_nonce] at hc
      have : Side.n .nonce - 3 = 16 := rfl
      omega
    · rw [Nat.sub_add_comm d]; exact p₂
  · have s : now I st = .Nonce := if_neg d
    rw [s] at n nb
    rw [if_pos (by scalar_tac)]
    simp only [bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (record_loop_spec half _ x.done g₁.1 (by rw [dn]; exact nb.2) n) fun q w => (spec_ok _).2 ?_
    rw [dn] at w
    obtain ⟨p₁, p₂⟩ := put s g₁ k₁ w
    exact ⟨rfl, ⟨a.1, a.2, a.3, a.4, p₁, g₂⟩, p₂, k₂.1, fun c hc j hj => by omega⟩
omit [nunatak.Ext] in
/-- An evaluator opens its next value. -/
theorem open_eval (f : Fixed S I P x) (a : Adding I P st x) (l : theirsN st < I.total) (m : mineN st = theirsN st + 1)
    (half : Slice U64) {g e} (n : half.val.length = halfWords I.rq.plan (theirsN st))
    (h : Lane (modelSide (now I st)) (I.rq.plan.items (modelSide (now I st))) half.val g)
    (v : EvalAt I P st (now I st) e (theirsN st - base I (now I st))) : open_side (some e) half ⦃ r o => r = .Ok () ∧
      ∃ e', o = some e' ∧ EvalAt I P (addTheirs st g) (now I st) e' (theirsN st - base I (now I st) + 1) ⦄ := by
  have nb := now_base l
  have ag := agree_addTheirs (st := st) g
  have v' := v.agree ag (by omega)
  obtain ⟨⟨r, hr, at'⟩, fi, dn, k⟩ := v
  obtain ⟨-, -, -, k'⟩ := v'
  unfold open_side
  simp only [bind_assoc, bind_tc_ok]
  refine spec_bind (adds.open _ _ _ _ _ half at') ?_
  rintro ⟨b, e'⟩ q
  obtain ⟨rfl, a₁, a₂, -, -, a₃, a₄⟩ := (if_pos ⟨n.trans now_words.symm, dn ▸ nb.2⟩).mp q
  simp only [Std.uncurry_apply_pair, bind_tc_ok, if_true]
  refine (spec_ok _).2 ⟨rfl, e', rfl, ⟨r, by rw [← ag.rBits nb.1]; exact hr, by rw [ownLocals_eq _ st]; exact a₁⟩,
    a₂.trans fi, by rw [a₃, dn], fun c hc => ?_⟩
  obtain ⟨b₁, b₂⟩ := a₄ c hc
  have val : (ownLocals I P st (now I st) c).sends (bit (r c)) (shape (now I st)) (3 + e.done.val) (laneAt e.carry.val c) +
      laneAt half.val c = eBits I (addTheirs st g) (modelSide (now I st)) c (3 + (theirsN st - base I (now I st))) := by
    have lt : theirsN st < (halvesOf st true).length := by rw [← mineN]; omega
    simp only [eBits, Inputs.openedOn, Inputs.opened, openingOf_base, Nat.add_sub_cancel' nb.1, addTheirs_true, addTheirs_false]
    rw [List.getD_eq_getElem _ _ lt, a.honest _ _ (List.getElem?_eq_getElem lt), myHalf_now f hc, hr, dn, (k c hc).1, h c hc]
    simp [theirsN, List.getD_eq_getElem?_getD]
  rw [val] at b₁ b₂
  refine ⟨?_, fun j hj => ?_⟩
  · rw [b₁, dn, (k' c hc).1, hr, ag.rBits nb.1, ownLocals_eq st (addTheirs st g), ← Nat.add_assoc, shareAt,
      if_neg (by rw [shape_w]; omega)]
    rfl
  · rw [b₂ j (by omega), dn]
    split
    · rename_i y; rw [y]
    · exact (k' c hc).2 j (by omega)
include R f a in
theorem open_spec (l : theirsN st < I.total) (m : mineN st = theirsN st + 1) (half : Slice U64) {g}
    (n : half.val.length = halfWords I.rq.plan (theirsN st))
    (h : Lane (modelSide (now I st)) (I.rq.plan.items (modelSide (now I st))) half.val g)
    (got : GotAt I (addTheirs st g) .nonce x.nonce_got (theirsN st + 1) ∧
      GotAt I (addTheirs st g) .commit x.commit_got (theirsN st + 1 - I.nonceOpenings)) : Signer.open x half ⦃ r x' =>
      r = .Ok () ∧ Frame x x' ∧ x'.done = x.done ∧
      ∀ d : Usize, d.val = x.done.val + 1 → Adding I P (addTheirs st g) { x' with done := d } ⦄ := by
  have ag := agree_addTheirs (st := st) g
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := a.counts
  have hon (o y) (hy : y ∈ (halvesOf (addTheirs st g) true)[o]?) : y = I.myHalf P (addTheirs st g) o := by
    have : o < mineN st := (List.getElem?_eq_some_iff.1 hy).1
    exact (a.honest o y hy).trans (ag.mono (by omega)).myHalf
  unfold Signer.open
  refine spec_bind (on_commit_spec R f a) ?_
  rintro ⟨_, x'⟩ ⟨rfl, u, e, b⟩
  have s := open_eval f a l m half n h b.next.2
  have w := b.next.1
  have bn := b.nonce
  have bc := b.commit
  rw [← u] at c₁ c₂ got
  simp only [Std.uncurry_apply_pair, res_branch_ok, bind_tc_ok]
  unfold now at w s
  by_cases d : I.nonceOpenings ≤ theirsN st
  · rw [if_pos d] at w s
    rw [if_pos (by simpa), show x'.commit = some e from w]
    refine spec_bind s ?_
    rintro ⟨_, _⟩ ⟨rfl, e', rfl, v⟩
    refine (spec_ok _).2 ⟨rfl, by rw [← u]; rfl, by rw [← u], fun k hk => ⟨?_, hon, ?_, ?_, theirsN_add g ▸ got⟩⟩
    · rw [theirsN_add]; rw [← u] at hk
      exact ⟨hk.trans (congrArg (· + 1) c₁), c₂, m.ge, (m.le.trans (Nat.le_succ _) :), c₅⟩
    · obtain o | ⟨y, o⟩ := Option.eq_none_or_eq_some x'.nonce <;> rw [o] at bn <;> simp only [o]
      · exact bn
      · have : 16 ≤ theirsN st := by rwa [Inputs.nonceOpenings, if_pos bn.1] at d
        rw [theirsN_add, min_eq_right (by omega)]
        rw [min_eq_right this] at bn
        exact ⟨bn.1, bn.2.agree ag (by simpa [base])⟩
    · rw [theirsN_add, Nat.sub_add_comm d]; exact ⟨by omega, v⟩
  · rw [if_neg d] at w s
    rw [if_neg (by simpa using d), show x'.nonce = some e from w]
    refine spec_bind s ?_
    rintro ⟨_, _⟩ ⟨rfl, e', rfl, v⟩
    rw [show x'.nonce = some e from w] at bn
    have : I.nonceOpenings = 16 := if_pos bn.1
    refine (spec_ok _).2 ⟨rfl, by rw [← u]; rfl, by rw [← u], fun k hk => ⟨?_, hon, ?_, ?_, theirsN_add g ▸ got⟩⟩
    · rw [theirsN_add]; rw [← u] at hk
      exact ⟨hk.trans (congrArg (· + 1) c₁), c₂, m.ge, (m.le.trans (Nat.le_succ _) :), c₅⟩
    · rw [theirsN_add, min_eq_left (by omega)]; exact ⟨bn.1, v⟩
    · obtain o | ⟨y, o⟩ := Option.eq_none_or_eq_some x'.commit <;> rw [o] at bc <;> simp only [o]
      · rw [theirsN_add, ownLocals_eq _ st]
        exact ⟨by omega, (by omega : mineN st ≤ _), bc.2⟩
      · exact absurd bc.1 d

/-- What read_half does once the signer's own half of the opening is formed. -/
theorem tail_spec (W : Words64) (R : Serves S I) (f : Fixed S I P x) (a : Adding I P st x) (l : theirsN st < I.total)
    (m : mineN st = theirsN st + 1) (y : Slice U8) (s : Usize) (mine : alloc.vec.Vec (alloc.vec.Vec U64))
    (ha : s.val ≤ y.val.length) (hy : y.val.length < 2 ^ 40)
    (fill : Span → alloc.vec.Vec U64 → Slice U8 → Result (alloc.vec.Vec U64))
    (hf : ∀ (n : Usize) z (u : Slice U8), z.val.length = n.val → u.val.length = 8 * n.val → fill ⟨0#usize, n⟩ z u ⦃ v =>
      v.val.length = n.val ∧ ∀ w < n.val, (v.val[w]!).val = number (((bytes u.val).drop (8 * w)).take 8) ⦄) : (do
    let (r, self1) ← Signer.words x
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | .Continue val => do
      let half ← alloc.vec.from_elem core.clone.CloneU64 0#u64 val
      let i1 ← 8#usize * val
      let (r1, at1) ← take y s i1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | .Continue val1 => do
        let half1 ← fill { start := 0#usize, «end» := val } half val1
        let self2 ← Signer.record self1 half1.deref
        let (r2, self3) ← Signer.open self2 half1.deref
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | .Continue _ => do
          let i2 ← self3.done + 1#usize
          ok (core.result.Result.Ok (), { self3 with done := i2 }, at1, mine)
        | .Break residual => do
          let r3 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit
            (core.convert.FromSame Abort) residual
          ok (r3, self3, at1, mine)
      | .Break residual => do
        let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit
          (core.convert.FromSame Abort) residual
        ok (r2, self1, at1, mine)
    | .Break residual => do
      let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit
        (core.convert.FromSame Abort) residual
      ok (r1, self1, s, mine)) ⦃ r x' s' mine' => Frame x x' ∧
      Follows (readHalf I (theirsN st)) y s.val r s'.val fun g _ => mine' = mine ∧ Adding I P (addTheirs st g) x' ⦄ := by
  have big := usize_big
  have cap := f.words (theirsN st)
  have tot : I.total ≤ 31 := by unfold Inputs.total Inputs.nonceOpenings; split <;> omega
  refine spec_bind (words_spec R f a) ?_
  rintro ⟨_, x₁⟩ ⟨n, rfl, en, u₁, a₁⟩
  simp only [Std.uncurry_apply_pair, res_branch_ok, bind_tc_ok]
  step with zeros core.clone.CloneU64 (fun _ => rfl) as ⟨z, ez⟩
  step as ⟨k, ek⟩
  refine spec_bind (take_spec W y s k ha hy (by omega)) ?_
  rintro ⟨r, s'⟩ q
  have rd : readHalf I (theirsN st) ((bytes y.val).drop s.val) =
      (fun p : Bytes × Bytes => (halfFrom I.rq.plan (theirsN st) p.1, p.2)) <$> cut k.val ((bytes y.val).drop s.val) := by
    unfold readHalf refuse
    rw [if_neg (by omega), pure_bind, ek, en]; rfl
  dsimp only [Follows] at q ⊢
  simp only [rd]
  generalize hc : cut k.val ((bytes y.val).drop s.val) = o at q ⊢
  rcases o with e | ⟨v, rest⟩
  · subst q
    simp only [Std.uncurry_apply_pair, res_branch_err, bind_tc_ok, res_back]
    exact (spec_ok _).2 ⟨u₁, rfl⟩
  obtain ⟨t, rfl, b₁, b₂, b₃, rfl, b₄⟩ := q
  have lt : t.val.length = 8 * n.val := by
    unfold cut at hc
    split at hc
    · cases hc
    · have := congrArg List.length (Prod.mk.inj (Except.ok.inj hc)).1
      rw [bytes_length, List.length_take] at this; omega
  simp only [Std.uncurry_apply_pair, res_branch_ok, bind_tc_ok]
  refine spec_bind (hf n z t (by rw [ez, List.length_replicate]) lt) fun h ⟨lh, hh⟩ => ?_
  have ln : Lane (modelSide (now I st)) (I.rq.plan.items (modelSide (now I st))) h.deref.val
      (halfFrom I.rq.plan (theirsN st) (bytes t.val)) := by
    rw [now_side, deref_val]; exact lane_from (f.items _) (en ▸ hh)
  refine spec_bind (record_spec (u₁.fixed f) a₁ l h.deref (by rw [deref_val, lh, en]) ln) fun x₂ ⟨u₂, a₂, got⟩ => ?_
  have u₂' : Frame x₁ x₂ := by rw [← u₂]; rfl
  refine spec_bind (open_spec R ((u₁.trans u₂').fixed f) a₂ l m h.deref (by rw [deref_val, lh, en]) ln got) ?_
  rintro ⟨_, x₃⟩ ⟨rfl, u₃, d₃, a₃⟩
  have := a₂.counts.1
  have : x₃.done.val ≤ 31 := by rw [d₃]; omega
  simp only [Std.uncurry_apply_pair, res_branch_ok, bind_tc_ok]
  step as ⟨d, ed⟩
  exact ⟨(u₁.trans u₂').trans u₃, (), b₁, b₂, b₃, a₃ d (by rw [ed, d₃])⟩

variable (W : Words64) (h : Core S I P st x)
include W R h
theorem half_spec (e : mineN st = theirsN st) (l : theirsN st < I.total) : Signer.half x ⦃ r x' =>
    x'.failed = x.failed ∧ ∃ v, r = .Ok v ∧
    IsHalves I.rq.plan (mineN st) [v] [I.myHalf P st (mineN st)] ∧ Kept x x' ∧ x'.prover = x.prover ∧ x'.sent = x.sent ∧
    ∀ n : Usize, n.val = x.sent.val + 1 → CoreAt S I P { view st with mine := (view st).mine ++ [I.myHalf P st (mineN st)] }
      { x' with sent := n } ⦄ := by
  refine spec_mono (own_half R h.fixed h.adding e l) ?_
  rintro ⟨_, x'⟩ ⟨v, rfl, a, u, b, c⟩
  refine ⟨u.failed, v, rfl, a, u.kept.1, u.kept.2, b, fun n hn => ?_⟩
  have u' : Frame x { x' with sent := n } := u
  rw [← view_addMine]
  exact Core.at ⟨u'.fixed h.fixed, c n hn, u'.proving (h.proving.early l rfl rfl (by simp [addMine, coinsOut])
    (by simp [addMine, levelsOut]) fun y => by omega)⟩
theorem read_half_spec (y : Slice U8) (a : Usize) (mine : alloc.vec.Vec (alloc.vec.Vec U64)) (ha : a.val ≤ y.val.length)
    (hy : y.val.length < 2 ^ 40) (hm : mine.val.length < 2 ^ 20) : Signer.read_half x y a mine ⦃ r x' a' mine' =>
      x'.failed = x.failed ∧ Follows (readHalf I (theirsN st)) y a.val r a'.val fun g _ =>
        let hs := if mineN st = theirsN st then [I.myHalf P st (mineN st)] else []
        (∃ v, mine'.val = mine.val ++ v ∧ IsHalves I.rq.plan (mineN st) v hs) ∧ Kept x x' ∧ x'.prover = x.prover ∧
        CoreAt S I P { view st with mine := (view st).mine ++ hs, theirs := (view st).theirs ++ [g] } x' ⦄ := by
  have big := usize_big
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := h.adding.counts
  have tot : I.total ≤ 31 := by unfold Inputs.total Inputs.nonceOpenings; split <;> omega
  have mono {Q Q' : Opening .commit → Unit → Prop} {r a'} (q : Follows (readHalf I (theirsN st)) y a.val r a' Q)
      (i : ∀ g, Q g () → Q' g ()) : Follows (readHalf I (theirsN st)) y a.val r a' Q' := by
    unfold Follows at *
    split at q
    · exact q
    · obtain ⟨_, b₁, b₂, b₃, b₄, b₅⟩ := q; exact ⟨_, b₁, b₂, b₃, b₄, i _ b₅⟩
  have early (hs g) (l : theirsN st < I.total) (m : mineN st = I.total → hs = []) :
      Proving S I P (addTheirs (addMine st hs) g) x :=
    h.proving.early l (by simp [addTheirs, addMine, coinsIn]) (by simp [addTheirs, addMine, levelsIn])
      (by simp [addTheirs, addMine, coinsOut]) (by simp [addTheirs, addMine, levelsOut])
      fun y => (mineN_add hs).trans (by rw [m y, y]; rfl)
  unfold Signer.read_half
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind (total_spec h.fixed) fun n en => ?_
  split
  · rename_i e
    refine (spec_ok _).2 ⟨rfl, ?_⟩
    have : I.total ≤ theirsN st := by rw [← c₁, e, en]
    simp only [Follows, readHalf, refuse, if_pos this]
    rfl
  rename_i e
  have l : theirsN st < I.total := by
    have : x.done.val ≠ n.val := fun y => e (UScalar.eq_of_val_eq y)
    omega
  split
  · rename_i e'
    have e' : mineN st = theirsN st := by rw [← c₁, ← c₂, e']
    refine spec_bind (own_half R h.fixed h.adding e' l) ?_
    rintro ⟨_, x₁⟩ ⟨v, rfl, b, u, es, c⟩
    simp only [Std.uncurry_apply_pair, res_branch_ok, bind_tc_ok]
    have : x₁.sent.val ≤ 31 := by rw [es]; omega
    step as ⟨mine₁, em⟩
    step as ⟨k, ek⟩
    have u' : Frame x { x₁ with sent := k } := u
    refine spec_mono (tail_spec W R (u'.fixed h.fixed) (c k (by rw [ek, es])) l (by rw [mineN_add, e']; rfl) y a mine₁ ha hy
      (fun it z t => Signer.read_half_loop0 it z t) fun n z t p q => words_loop _ t n z (fun _ _ => rfl) p q) ?_
    rintro ⟨r, x', a', mine'⟩ ⟨u₂, q⟩
    refine ⟨(u'.trans u₂).failed, mono q ?_⟩
    rintro g ⟨rfl, ad⟩
    have w := u'.trans u₂
    simp only [if_pos e']
    refine ⟨⟨[v], em, b⟩, w.kept.1, w.kept.2, ?_⟩
    have := Core.at ⟨w.fixed h.fixed, ad, w.proving (early _ g l fun y => by omega)⟩
    rwa [view_addTheirs, view_addMine] at this
  · rename_i e'
    have e' : mineN st ≠ theirsN st := fun y => e' (UScalar.eq_of_val_eq (by omega))
    refine spec_mono (tail_spec W R h.fixed h.adding l (by omega) y a mine ha hy
      (fun it z t => Signer.read_half_loop1 it z t) fun n z t p q => words_loop _ t n z (fun _ _ => rfl) p q) ?_
    rintro ⟨r, x', a', mine'⟩ ⟨w, q⟩
    refine ⟨w.failed, mono q ?_⟩
    rintro g ⟨rfl, ad⟩
    simp only [if_neg e']
    refine ⟨⟨[], by simp, rfl, by simp⟩, w.kept.1, w.kept.2, ?_⟩
    have v : view (addTheirs (addMine st []) g) = view (addTheirs st g) := by
      rw [view_addTheirs, view_addTheirs, view_addMine, List.append_nil]
    have := Core.at ⟨w.fixed h.fixed, ad, w.proving ((early [] g l fun _ => rfl).congr v)⟩
    rw [List.append_nil]
    rwa [view_addTheirs] at this
theorem prepared_values (d : theirsN st = I.total) : (Signer.fresh_roundings x ⦃ g => g.val.length = I.rq.plan.fresh ∧
      ∀ k, ∀ z ∈ g.val[k]?, Below 8 z.val (I.gFresh st (toCap k)) ⦄) ∧ ∃ e ∈ x.commit,
    (do let o ← e.output; let v ← o.unslice; masked_of v.deref x.plan.attempts.len) ⦃ w =>
      w.val.length = I.rq.plan.attempts.length ∧ ∀ a, ∀ z ∈ w.val[a]?, Below 16 z.val (I.w1Hat st (toCap a)) ⦄ := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := h.fixed.caps
  have t : I.total = I.nonceOpenings + 15 := rfl
  constructor
  · unfold Signer.fresh_roundings
    split
    · rename_i e
      exact (spec_ok _).2 ⟨by rw [← c₁, e]; rfl, by simp⟩
    · refine spec_bind (roundings_spec h.fixed h.adding (by omega)) fun all ⟨l, g⟩ => ?_
      have : I.rq.plan.fresh ≤ all.val.length := by rw [l]; exact Nat.le_add_right _ _
      refine spec_bind (copy_loop _ all _ _ (fun _ _ => rfl) (by omega) (by simp; omega)) fun r e => ?_
      refine spec_bind (vec_zeroize_spec _ all) fun _ _ => (spec_ok _).2 ?_
      rw [e, c₁]
      refine ⟨by simpa, fun k z hz => ?_⟩
      have hz : (all.val.take I.rq.plan.fresh)[k]? = some z := by simpa using hz
      have lt : k < I.rq.plan.fresh := by have := (List.getElem?_eq_some_iff.1 hz).1; simp at this; omega
      have := g k z (by rwa [List.getElem?_take_of_lt lt] at hz)
      rwa [Inputs.gAt, if_pos lt] at this
  · have ac := h.adding.commit
    obtain o | ⟨e, o⟩ := Option.eq_none_or_eq_some x.commit <;> rw [o] at ac
    · omega
    have w : sideWords I (modelSide .Commit) = 24 * I.rq.plan.attempts.length := words_commit
    have n : x.plan.attempts.len.val = I.rq.plan.attempts.length := c₄
    refine ⟨e, o, outputs_spec (side := .Commit) (by rw [d, t, Nat.add_sub_cancel_left] at ac; exact ac.2) (by omega) (by omega)
      _ _ fun v lv hv => ?_⟩
    refine spec_mono (masked_of_spec v.deref _ (by rw [deref_val]; omega) (by omega)
      (deref_val v ▸ fun c hc => (hv c hc).2.trans (by decide))) fun r ⟨l, g⟩ => ⟨l.trans n, fun a z hz => ?_⟩
    have := (List.getElem?_eq_some_iff.1 hz).1
    rw [deref_val] at g
    exact Cut.below (side := .Commit) (g a z hz) rfl (show (a + 1) * 1536 ≤ v.val.length by omega) hv

end Refine.Nunatak.Engine.Exchange
