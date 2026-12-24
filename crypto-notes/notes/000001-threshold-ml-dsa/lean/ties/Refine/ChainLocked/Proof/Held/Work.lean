import Refine.ChainLocked.Proof.Held.Fixed
import Refine.Freshet.Proof.Progress.Verify
noncomputable section
namespace Refine.ChainLocked.Holder
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Common Rust chain_locked Spec Classical
open _root_.Consensus (Suite Committee Digest quorum)
open Refine.Chain (dig toProposal SignedBy encodeList)
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Oracles Setting be)
open Refine.RangeKeys (Wide)
open Refine.Maps

variable [Lock] {O : Oracles} {S : Suite} {K : Committee} [X : Ext] {x : held.Scope} {κ : Type} {i : ext.Keys κ} {keys : κ}
  {sign : Bytes → Option Bytes}

/-- What the calls of the holder rest on. -/
structure Ground (X : Ext) (S : Suite) (O : Oracles) (K : Committee) (x : held.Scope) {κ} (i : ext.Keys κ) (keys : κ)
    (sign : Bytes → Option Bytes) : Prop where
  (forms : Forms) (reads : Reads) (under : Under X.toFreshet O x.session.val.setting (scopeOf K x).s) (good : ScopeGood K x)
  (keys : KeysAre i keys S K (scopeOf K x).d sign)
def workOf (g : held.Gather) (l : Slice U32) (e : Node) : Work := ⟨gatherOf g, nats l.val, envOf e⟩
/-- The parts of a gather at work are good, and it is on the message of g. -/
structure WorkGood (O : Oracles) (s : Setting) (g z : held.Gather) (l : Slice U32) (e : Node) : Prop where
  (gather : GatherGood O s z) (message : z.message = g.message) (strikes : l.val.length = s.n) (node : NodeGood s.n e)

omit [Lock] X in
theorem in_parties {s : Setting} {p} {l : List ℕ} (h : l ⊆ s.parties.filter p) : ∀ i ∈ l, 1 ≤ i ∧ i ≤ s.n :=
  fun _ hi => mem_parties.1 (List.mem_of_mem_filter (h hi))
omit X in
theorem assembled {z : Refine.Freshet.Spec.Shares} {T o coins order fin liars} (h : (z.assemble O T o coins order).1 = some (fin, liars)) :
    fin.length = o.salt.length + 3309 ∧ ∀ i ∈ liars, 1 ≤ i ∧ i ≤ T.s.n := by
  constructor
  · obtain ⟨ch, -, m⟩ := Progress.assemble_made h
    obtain ⟨y, P, m⟩ := m fin rfl
    obtain ⟨σ, a, rfl⟩ := Option.map_eq_some_iff.1 m
    simp [Progress.verified_length (Progress.signed_verifies a)]
  · simp only [Refine.Freshet.Spec.Shares.assemble] at h
    repeat' split at h
    all_goals cases h
    all_goals first
      | exact fun i hi => mem_parties.1 (List.mem_of_mem_filter (List.mem_of_mem_filter hi))
      | simp

omit [Lock] in
theorem host_opened (h : Reads) (hw : Wide) {n e} (he : NodeGood n e) (view : U64) : host.opened e view ⦃ r =>
    r.2 = e ∧ r.1.map knownOf = (notesOf e.notes).opened view.val ∧ ∀ k ∈ r.1, OpenedGood n k.opened ⦄ :=
  spec_bind ((h hw n).2 e.notes view he.1).1 fun _ ⟨a, b⟩ => (spec_ok _).2 ⟨rfl, a, b⟩
omit [Lock] in
theorem host_open (h : Reads) (hw : Wide) {n e} (he : NodeGood n e) (view : U64) (hv : view.val < 2 ^ 61) (k)
    (hk : OpenedGood n k.opened) : host.open e view k ⦃ r =>
      envOf r = { envOf e with notes := (envOf e).notes.open view.val (knownOf k) } ∧ NodeGood n r ⦄ :=
  spec_bind ((((h hw n).2 e.notes view he.1).2.2 hv).1 k hk) fun _ ⟨a, b⟩ => (spec_ok _).2 ⟨by simp only [envOf, a], b, he.2⟩
omit [Lock] in
theorem host_settle (h : Reads) (hw : Wide) {n e} (he : NodeGood n e) (view : U64) (hv : view.val < 2 ^ 61) :
    host.settle e view ⦃ r => envOf r = { envOf e with notes := (envOf e).notes.settle view.val (envOf e).now } ∧ NodeGood n r ⦄ :=
  spec_bind ((((h hw n).2 e.notes view he.1).2.2 hv).2 e.now he.2).1 fun _ ⟨a, b⟩ => (spec_ok _).2 ⟨by simp only [envOf, a], b, he.2⟩

theorem salted_spec (G : Ground X S O K x i keys sign) (g l e) (view : U64) (order : Slice Usize)
    (W : WorkGood O (scopeOf K x).s g g l e) (hc : RowsCalm g) (hv : view.val < 2 ^ 61) :
    held.Scope.salted i host x g l keys e view order ⦃ r =>
      (workOf g l e).salted S O (scopeOf K x) view.val (nats order.val) = (r.1.map certOf, workOf r.2.1 r.2.2.1 r.2.2.2) ∧
      WorkGood O (scopeOf K x).s g r.2.1 r.2.2.1 r.2.2.2 ∧ (∀ c ∈ r.1, CertGood c) ∧ r.2.1.shares = g.shares ∧ r.2.1.kinds = g.kinds ⦄ := by
  have U := G.under
  have hn := U.setting.ok.2
  have hf := U.setting.ok.sizes.2.1
  have hg := W.gather
  unfold held.Scope.salted
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind (((gathers O _ _ U).2.2.2.2 g.rows hg.rows).2 order hc) fun ⟨o, r⟩ ⟨c, gr⟩ => ?_
  have g1 : GatherGood O (scopeOf K x).s { g with rows := r } := ⟨hg.message, gr, hg.signed, hg.shares, hg.two, hg.kinds⟩
  have c : (workOf g l e).g.rows.open O (scopeOf K x).s (nats order.val) = _ := c.symm
  rcases o with _ | ⟨head, who⟩
  · simp only [uncurry_apply_pair, branch_none, from_residual_eq, bind_tc_ok, spec_ok]
    exact ⟨by simp only [Work.salted, c, Option.map_none]; rfl, ⟨g1, rfl, W.strikes, W.node⟩, by simp, trivial, trivial⟩
  simp only [uncurry_apply_pair, branch_some, bind_tc_ok, Option.map_some] at c ⊢
  have shape : bytes head.val = bytes g.rows.tab.val ++ Refine.Freshet.Spec.encs (tallyOf r.tally).opened ∧
      (tallyOf r.tally).opened ≠ [] ∧ ∀ i ∈ nats who.val, 1 ≤ i ∧ i ≤ (scopeOf K x).s.n := by
    simp only [Refine.Freshet.Spec.Rows.open, Prod.mk.injEq] at c
    obtain ⟨c1, c2⟩ := c
    have c3 : Refine.Freshet.Spec.Tally.open O _ (workOf g l e).g.rows.tally (nats order.val) = tallyOf r.tally := congrArg (·.tally) c2
    rw [c3] at c1
    split_ifs at c1 with h
    obtain ⟨c4, c5⟩ := Prod.mk.inj (Option.some.inj c1)
    exact ⟨c4.symm, h, in_parties (c5 ▸ List.take_subset _ _)⟩
  have lh : head.val.length = 64 + 26 * ((scopeOf K x).s.f + 1) := by
    have := congrArg List.length shape.1
    rcases gr.2.opened with h | h
    · exact absurd (by simp only [tallyOf, h]; rfl) shape.2.1
    · simpa [tallyOf, h.1.1] using this
  refine spec_bind ((gathers O _ _ U).2.2.1 r.tally gr.2).2.1 fun v hv' => ?_
  refine spec_bind (strike_spec l v.deref (by
    rw [deref_val, hv', W.strikes]; exact in_parties (List.Subset.refl _))) fun l1 ⟨s1, s2⟩ => ?_
  refine spec_bind (chosen_spec _ g1.signed who.deref (by simpa using shape.2.2)) fun v1 ⟨p1, p2⟩ => ?_
  have nK : K.length = (scopeOf K x).s.n := G.good.2
  refine spec_bind (G.keys.list v1.deref (by rw [nK]; simpa using p2)) fun o1 ho1 => ?_
  simp only [deref_val] at s1 p1 ho1
  have q : quorumList (Gather.chosen { (workOf g l e).g with rows := votesOf r } (nats who.val)) = o1.map bytesOf := by
    rw [ho1, p1]; rfl
  have st : strike (workOf g l e).strikes ((votesOf r).tally.falseRows O (scopeOf K x).s) = nats l1.val := by rw [s1, hv']; rfl
  have W1 : WorkGood O (scopeOf K x).s g { g with rows := r } l1 e := ⟨g1, rfl, s2.trans W.strikes, W.node⟩
  rcases o1 with _ | list
  · simp only [branch_none, from_residual_eq, bind_tc_ok, spec_ok]
    exact ⟨by simp only [Work.salted, c, q, st, Option.map_none]; rfl, W1, by simp, trivial, trivial⟩
  simp only [branch_some, bind_tc_ok]
  refine spec_bind (fixed_spec (C := scopeOf K x) U G.keys _ g1 head.deref who.deref (by simpa using shape.2.2)) fun o2 ⟨f1, f2⟩ => ?_
  have f : Gather.fixed S O (scopeOf K x) { (workOf g l e).g with rows := votesOf r } (bytes head.val) (nats who.val) =
    o2.map openedOf := by rw [f1]; simp only [bytesOf, deref_val]; rfl
  rcases o2 with _ | o
  · simp only [host, bind_tc_ok, spec_ok]
    exact ⟨by simp only [Work.salted, c, q, st, f, Option.map_none, Option.map_some]; rfl, ⟨g1, rfl, W1.strikes, W.node⟩,
      by simp, trivial, trivial⟩
  simp only
  step as ⟨s6, h6, h6'⟩
  simp only [bytes.bytes.Bytes.copy_from_slice, vec_clone, bind_tc_ok]
  refine spec_bind (host_open G.reads U.wide W.node view hv ⟨g.message, head, o⟩ (f2 o rfl)) fun n ⟨n1, n2⟩ => (spec_ok _).2 ?_
  refine ⟨?_, ⟨g1, rfl, W1.strikes, n2⟩, ?_, rfl, rfl⟩
  · simp only [Work.salted, c, q, st, f, Option.map_some]
    simp only [workOf, n1, certOf, bytesOf, h6, bytes_drop]; rfl
  · rintro _ ⟨⟩
    refine ⟨?_, by rw [h6, List.length_drop]; omega⟩
    simpa [Small] using quorumList_small p2 hn ho1.symm

theorem signed_spec (G : Ground X S O K x i keys sign) (g l e) (view : U64) (order : Slice Usize)
    (W : WorkGood O (scopeOf K x).s g g l e) (hc : SharesCalm g) :
    held.Scope.signed host x g l e view order ⦃ r =>
      (workOf g l e).signed O (scopeOf K x) view.val (nats order.val) = (r.1.map certOf, workOf r.2.1 r.2.2.1 r.2.2.2) ∧
      WorkGood O (scopeOf K x).s g r.2.1 r.2.2.1 r.2.2.2 ∧ (∀ c ∈ r.1, CertGood c) ∧ r.2.1.kinds = g.kinds ⦄ := by
  have U := G.under
  have hg := W.gather
  unfold held.Scope.signed
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, core.option.Option.as_ref, bind_tc_ok]
  have tb : (scopeOf K x).session.table = x.session.val.table.map (tableOf ·.val) := rfl
  rcases eT : x.session.val.table with _ | T
  · simp only [branch_none, from_residual_eq, bind_tc_ok, spec_ok]
    exact ⟨by simp only [Work.signed, tb, eT, Option.map_none], W, by simp, trivial⟩
  obtain ⟨t1, t2, -⟩ := G.good.1.table T eT
  simp only [branch_some, bind_tc_ok]
  refine spec_bind (host_opened G.reads U.wide W.node view) fun ⟨k, e'⟩ ⟨k0, k1, k2⟩ => ?_
  dsimp only at k0 k1 k2
  subst k0
  have on : (workOf g l e').env.notes.openedOn view.val (workOf g l e').g.message =
      ((k.map knownOf).filter (·.message = ownedOf g.message)).map fun k => (k.head, k.opened) := by rw [k1]; rfl
  simp only [uncurry_apply_pair]
  rcases k with _ | k
  · simp only [branch_none, from_residual_eq, bind_tc_ok, spec_ok]
    exact ⟨by simp only [Work.signed, tb, eT, on, Option.map_some, Option.map_none, Option.filter_none], W, by simp, trivial⟩
  simp only [branch_some, bind_tc_ok, vec_ne]
  by_cases m : k.message.val = g.message.val
  swap
  · simp only [m, decide_false, Bool.not_false, if_true, spec_ok]
    exact ⟨by simp [Work.signed, tb, eT, on, knownOf, m], W, by simp, trivial⟩
  simp only [m, decide_true, Bool.not_true, Bool.false_eq_true, if_false, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have on : (workOf g l e').env.notes.openedOn view.val (workOf g l e').g.message = some (ownedOf k.head, openedOf k.opened) := by
    simp [on, knownOf, m]
  obtain ⟨o1, o2⟩ := k2 k rfl
  refine spec_bind (((assembles O _ _ U).2 g.shares hg.shares).2 T.val k.opened x.coins.val order t1 (fun _ _ => t2) o2
    (by rw [o1, t2]; rfl) hc.1 hc.2.1 hc.2.2) fun ⟨o, z⟩ ⟨c, gz⟩ => ?_
  have g1 : GatherGood O (scopeOf K x).s { g with shares := z } := ⟨hg.message, hg.rows, hg.signed, gz, hg.two, hg.kinds⟩
  have c : (workOf g l e').g.shares.assemble O (tableOf T.val) (openedOf k.opened) (scopeOf K x).coins (nats order.val) = _ := c.symm
  rcases o with _ | ⟨fin, missed⟩
  · simp only [uncurry_apply_pair, branch_none, from_residual_eq, bind_tc_ok, spec_ok]
    exact ⟨by simp only [Work.signed, tb, eT, on, c, Option.map_some, Option.map_none]; rfl, ⟨g1, rfl, W.strikes, W.node⟩,
      by simp, trivial⟩
  simp only [uncurry_apply_pair, branch_some, bind_tc_ok, Option.map_some] at c ⊢
  obtain ⟨a1, a2⟩ := assembled (congrArg Prod.fst c)
  refine spec_bind (strike_spec l missed.deref (by rw [deref_val, W.strikes]; rw [t2] at a2; exact a2)) fun l1 ⟨s1, s2⟩ => ?_
  refine spec_bind ((gathers O _ _ U).2.2.1 z.tally gz.tally).2.1 fun v hv' => ?_
  refine spec_bind (strike_spec l1 v.deref (by
    rw [deref_val, hv', s2, W.strikes]; exact in_parties (List.Subset.refl _))) fun l2 ⟨s3, s4⟩ => ?_
  simp only [bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from, bind_tc_ok, spec_ok, deref_val] at s1 s3 ⊢
  refine ⟨?_, ⟨g1, rfl, (s4.trans s2).trans W.strikes, W.node⟩, ?_, trivial⟩
  · simp only [Work.signed, tb, eT, on, c, Option.map_some]
    simp only [workOf, s3, s1, hv']; rfl
  · rintro _ ⟨⟩
    have : fin.val.length = 48 + 3309 := by simpa [openedOf] using a1
    show fin.val.length < _
    omega

end Refine.ChainLocked.Holder
