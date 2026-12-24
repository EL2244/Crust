import Refine.ChainLocked.Proof.Held.Small
import Refine.Freshet.Proof.Lock
import Refine.Freshet.Proof.Finalization
import Refine.Freshet.Proof.Notarization
noncomputable section
namespace Refine.ChainLocked.Holder
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Common Rust chain_locked Spec Classical
open _root_.Consensus (Suite Committee Digest quorum)
open Refine.Chain (dig toProposal SignedBy encodeList)
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Oracles Setting be)
open Refine.RangeKeys (Wide)
open Refine.Maps

variable [Lock] {O : Oracles} {S : Suite} {C : Scope}

def RowsCalm (g : held.Gather) : Prop := g.rows.tally.tests.val < 2 ^ 61
def SharesCalm (g : held.Gather) : Prop :=
  g.shares.tally.tests.val < 2 ^ 61 ∧ g.shares.met.val < 2 ^ 61 ∧ g.shares.decodings.val < 2 ^ 61
def KindGood (n : ℕ) (k : held.Kind) : Prop := Places n k.plain.val ∧ ∀ c ∈ k.done, CertGood c

theorem _root_.Refine.ChainLocked.GatherGood.kind {s g} (h : GatherGood O s g) (k : Bool) :
    ∃ x, g.kinds.val[k.toNat]? = some x ∧ (gatherOf g).kind k = kindOf x ∧ KindGood s.n x := by
  have hl : k.toNat < g.kinds.val.length := by rw [h.two]; cases k <;> simp
  exact ⟨_, List.getElem?_eq_getElem hl, by simp [gatherOf, hl], h.kinds _ (List.getElem_mem hl)⟩
theorem _root_.Refine.ChainLocked.GatherGood.setKind {s g} (h : GatherGood O s g) (k : Bool) {v : alloc.vec.Vec held.Kind} {x}
    (hv : v.val = g.kinds.val.set k.toNat x) (hx : KindGood s.n x) :
    gatherOf { g with kinds := v } = (gatherOf g).set k (kindOf x) ∧ GatherGood O s { g with kinds := v } := by
  refine ⟨?_, h.message, h.rows, h.signed, h.shares, by simp [hv, h.two], fun y hy => ?_⟩
  · simp only [gatherOf, Gather.set, Gather.mk.injEq, true_and]
    funext j
    have := h.two
    cases j <;> cases k <;> simp [hv, Function.update, this]
  · rcases List.mem_or_eq_of_mem_set (hv ▸ hy) with e | rfl
    · exact h.kinds y e
    · exact hx

variable [X : Ext] {y : freshet.setting.Setting}
theorem gather_new (ss : session.Session) (hs : sessionOf ss = C.session) (U : Under X.toFreshet O ss.setting C.s) (M : Slice U8)
    (hM : M.val.length < 2 ^ 60 + 73) : held.Gather.new ss M ⦃ g => gatherOf g = .new O C (bytesOf M) ∧ GatherGood O C.s g ∧
      RowsCalm g ∧ SharesCalm g ∧ g.message.val = M.val ⦄ := by
  have sM : Short M.val := by unfold Short; omega
  have n : ss.setting.n.val = C.s.n := U.setting.n
  have tb : bytes ss.carded.tab.val = C.tab := by rw [Scope.tab, ← hs]; rfl
  have := usize_big
  unfold held.Gather.new session.Session.tab
  simp only [bind_tc_ok]
  step as ⟨v0, h0⟩
  step as ⟨k1, hk1⟩
  step as ⟨v1, h1⟩
  step as ⟨k2, hk2⟩
  step as ⟨m, hm⟩
  refine spec_bind ((gathers O C.s _ U).2.2.2.1 ss.carded.tab M sM) fun r ⟨r1, r2⟩ => ?_
  step as ⟨v3, h3⟩
  refine spec_bind ((assembles O C.s _ U).1 ss.carded.tab M sM) fun z ⟨z1, z2⟩ => (spec_ok _).2 ?_
  have kv : k2.val = [⟨v0, none, none⟩, ⟨v1, none, none⟩] := by simp [hk2, hk1]
  have e1 : r.tally.tests.val = 0 := congrArg (·.tally.tests) r1
  have e2 : z.tally.tests.val = 0 := congrArg (·.tally.tests) z1
  have e3 : z.met.val = 0 := congrArg (·.met) z1
  have e4 : z.decodings.val = 0 := congrArg (·.decodings) z1
  refine ⟨?_, ⟨hm ▸ hM, r2, by rw [h3, n]; exact places_empty _, z2, by simp [kv], fun k hk => ?_⟩, by simp [RowsCalm, e1],
    by simp [SharesCalm, e2, e3, e4], hm⟩
  · simp only [gatherOf, Gather.new, Gather.mk.injEq, ownedOf, hm, r1, z1, tb, h3, kv, sigs, List.map_replicate, n, Option.map_none, true_and]
    funext k
    cases k <;> simp [kindOf, sigs, h0, h1, n]
  · rw [kv] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨by rw [h0, n]; exact places_empty _, by simp⟩
    · exact ⟨by rw [h1, n]; exact places_empty _, by simp⟩

omit X in
theorem tests_add {s i v} {a b : Refine.Freshet.Spec.Tally} (h : a.add s i v = .ok b) : b.tests = a.tests := by
  unfold Refine.Freshet.Spec.Tally.add at h
  split_ifs at h
  rcases e : Refine.Freshet.Spec.readBallot s a.lock v with _ | r <;> rw [e] at h <;> cases h
  rfl
omit X in
theorem rows_tests {s i v} {a b : Refine.Freshet.Spec.Rows} (h : a.add s i v = .ok b) : b.tally.tests = a.tally.tests := by
  unfold Refine.Freshet.Spec.Rows.add at h
  split_ifs at h
  rcases e : a.tally.add s i v with _ | r <;> rw [e] at h <;> cases h
  exact tests_add e
omit X in
theorem shares_counts {s i v} {a b : Refine.Freshet.Spec.Shares} (h : a.add s i v = .ok b) :
    b.tally.tests = a.tally.tests ∧ b.met = a.met ∧ b.decodings = a.decodings := by
  unfold Refine.Freshet.Spec.Shares.add at h
  split_ifs at h
  split at h
  · cases h
  · rcases e : a.tally.add s i v with _ | r <;> rw [e] at h <;> cases h
    exact ⟨tests_add e, rfl, rfl⟩
omit [Lock] X in
theorem changes_ok {σ τ} {g : σ → τ} {I x y s u} (h : Changes g I x (.Ok u) y s) : s = .ok (g y) ∧ I y := by
  obtain ⟨a, b⟩ := h
  rcases s with _ | s <;> cases a
  exact ⟨rfl, b⟩
omit [Lock] X in
theorem changes_err {σ τ} {g : σ → τ} {I x y s k} (h : Changes g I x (.Err k) y s) : s = .error k ∧ y = x := by
  obtain ⟨a, b⟩ := h
  rcases s with _ | s <;> cases a
  exact ⟨rfl, b⟩

theorem gather_add (U : Under X.toFreshet O y C.s) (g) (hg : GatherGood O C.s g) (k : Bool) (j i : Usize) (hj : j.val = k.toNat)
    (hi : i.val < C.s.n) (v) (hv : HeldGood v) : held.Gather.add g y j i v ⦃ b z =>
      (b, gatherOf z) = (gatherOf g).add C k i.val (heldOf v) ∧ GatherGood O C.s z ∧ z.message = g.message ∧
        (RowsCalm g → RowsCalm z) ∧ (SharesCalm g → SharesCalm z) ⦄ := by
  have := U.setting.ok.2
  have := usize_big
  unfold held.Gather.add
  rcases v with σ | ⟨σ, row⟩ | x
  · obtain ⟨q, q1, q2, q3⟩ := hg.kind k
    have hl : i.val < q.plain.val.length := by rw [q3.1.1]; exact hi
    simp only [sig_clone, at_mut (hj ▸ q1), at_mut (List.getElem?_eq_getElem hl), bind_tc_ok, uncurry_apply_pair, spec_ok]
    obtain ⟨a, b⟩ := hg.setKind k (v := g.kinds.set j { q with plain := q.plain.set i (some σ) })
      (x := { q with plain := q.plain.set i (some σ) }) (by simp [hj])
      ⟨by simpa using q3.1.set i.val hv, q3.2⟩
    refine ⟨?_, b, rfl, id, id⟩
    simp [a, Gather.add, heldOf, q2, kindOf, sigs, List.map_set]
  · simp only
    step as ⟨p, hp⟩
    refine spec_bind (((gathers O C.s _ U).2.2.2.2 g.rows hg.rows).1 p row.deref) fun ⟨r, z⟩ c => ?_
    have hl : i.val < g.signed.val.length := by rw [hg.signed.1]; exact hi
    simp only [deref_val, hp, uncurry'] at c
    rcases r with _ | e
    · obtain ⟨c, gz⟩ := changes_ok c
      simp only [uncurry_apply_pair, core.result.Result.is_ok, bind_tc_ok, if_true, sig_clone, at_mut' (List.getElem?_eq_getElem hl),
        held.malformed, spec_ok]
      refine ⟨?_, ⟨hg.message, gz, by simpa using hg.signed.set i.val hv, hg.shares, hg.two, hg.kinds⟩, rfl,
        fun h => lt_of_eq_of_lt (rows_tests c) h, id⟩
      simp [Gather.add, heldOf, gatherOf, c, sigs, List.map_set]
    · obtain ⟨d, rfl⟩ := changes_err c
      simp only [uncurry_apply_pair, core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false]
      step as ⟨b, hb⟩
      refine ⟨?_, hg, id, id⟩
      simp only [Gather.add, heldOf, gatherOf]
      rw [d]
      refine Prod.ext (Bool.eq_iff_iff.2 ?_) rfl
      simp only [hb, decide_eq_true_eq, core.result.Result.Err.injEq]
  · simp only
    step as ⟨p, hp⟩
    refine spec_bind (((assembles O C.s _ U).2 g.shares hg.shares).1 p x.deref) fun ⟨r, z⟩ c => ?_
    simp only [deref_val, hp, uncurry'] at c
    rcases r with _ | e
    · obtain ⟨c, gz⟩ := changes_ok c
      simp only [uncurry_apply_pair, held.malformed, bind_tc_ok, spec_ok]
      obtain ⟨c1, c2, c3⟩ := shares_counts c
      refine ⟨?_, ⟨hg.message, hg.rows, hg.signed, gz, hg.two, hg.kinds⟩, rfl, id,
        fun h => ⟨lt_of_eq_of_lt c1 h.1, lt_of_eq_of_lt c2 h.2.1, lt_of_eq_of_lt c3 h.2.2⟩⟩
      simp [Gather.add, heldOf, gatherOf, c]
    · obtain ⟨d, rfl⟩ := changes_err c
      simp only [uncurry_apply_pair]
      step as ⟨b, hb⟩
      refine ⟨?_, hg, id, id⟩
      simp only [Gather.add, heldOf, gatherOf]
      rw [d]
      refine Prod.ext (Bool.eq_iff_iff.2 ?_) rfl
      simp only [hb, decide_eq_true_eq, core.result.Result.Err.injEq]

omit X in
theorem chosen_spec {n} (g : held.Gather) (hg : Places n g.signed.val) (who : Slice Usize) (h : ∀ i ∈ nats who.val, 1 ≤ i ∧ i ≤ n) :
    held.Gather.chosen g who ⦃ r => sigs r.val = (gatherOf g).chosen (nats who.val) ∧ Places n r.val ⦄ := by
  unfold held.Gather.chosen held.Gather.chosen_loop
  step as ⟨o, ho⟩
  refine spec_mono (index_loop _ (fun i (z : alloc.vec.Vec _) => z.val = g.signed.val.zipIdx.map fun x =>
    if x.2 + 1 ∈ (nats who.val).take i then x.1 else none) (fun z => z.val = g.signed.val.zipIdx.map fun x =>
    if x.2 + 1 ∈ nats who.val then x.1 else none) _ _ _ (by simp) ?_ ?_ ?_) fun r hr => ⟨?_, by simp [hr, hg.1], fun σ hσ => ?_⟩
  · rw [ho]; apply List.ext_getElem <;> simp
  · intro i it it' z hi e hI
    have hl : i.val < who.val.length := by simpa using hi
    have hw := h who.val[i.val].val (List.mem_map_of_mem (List.getElem_mem hl))
    have lz : z.val.length = n := by simp [hI, hg.1]
    simp only [held.Gather.chosen_loop.body, e, bind_tc_ok, uncurry_apply_pair, at_slice (List.getElem?_eq_getElem hl)]
    step as ⟨p, hp⟩
    have lp : p.val < g.signed.val.length := by rw [hg.1]; omega
    simp only [at_vec' (List.getElem?_eq_getElem lp), option_clone_eq, bind_tc_ok]
    step as ⟨q, hq⟩
    simp only [at_mut' (List.getElem?_eq_getElem (show q.val < z.val.length by omega)), bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.take_add_one, show (nats who.val)[i.val]? = some (p.val + 1) by simp [nats, hl]; omega]
    apply List.ext_getElem (by simp [hI])
    intro k k1 k2
    have : q.val = p.val := by omega
    by_cases c : p.val = k
    · subst c; simp [this]
    · simp [hI, this, List.getElem_set, c, Ne.symm c]
  · intro it it' z e hI
    simp only [held.Gather.chosen_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hI⟩
  · rw [hr]; apply List.ext_getElem (by simp [sigs, Gather.chosen, gatherOf])
    intro k k1 k2
    simp [sigs, Gather.chosen, gatherOf, apply_ite (Option.map bytesOf)]
  · obtain ⟨x, hx, e⟩ := List.mem_map.1 (hr ▸ hσ)
    split_ifs at e
    exact hg.2 σ (e ▸ List.fst_mem_of_mem_zipIdx hx)

end Refine.ChainLocked.Holder
