import Refine.GyreHelpedBatch.Proof.KeygenRead
/-! # The links, the dealings and batch 1 -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

theorem flat_le {α β : Type} (f : α → List β) (c : ℕ) (h : ∀ a, (f a).length ≤ c) (l : List α) : (l.flatMap f).length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => have := h a; rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega
theorem enc_le (K : Kem) (e c : Bytes) : ((K.enc e c).getD ([], [])).1.length ≤ 1568 := by
  cases h : K.enc e c with
  | none => simp
  | some z => exact (K.enc_length e c z h).le
theorem peers_le (l : Linking) : l.peers.length ≤ l.n := (List.length_filter_le _ _).trans (by simp)
theorem first_facts {O K} {l : Linking} {z} (h : l.first O K = .ok z) (hn : l.n ≤ 2048) : z.2.n = l.n ∧ Small z.1 := by
  unfold Linking.first at h
  dsimp only at h
  split at h <;> cases h
  have := flat_le (fun p => ((l.enclose O K 0 (l.keys p) p).getD ([], [])).1) 1568 (fun _ => enc_le ..) l.peers
  have := peers_le l
  exact ⟨rfl, by rw [GyreHelped.Small, List.length_append, K.key_length]; omega⟩
theorem second_facts {O K b} {l : Linking} {z} (h : l.second O K b = .ok z) (hn : l.n ≤ 2048) : z.2.n = l.n ∧ Small z.1 := by
  unfold Linking.second at h
  dsimp only at h
  split at h <;> cases h
  have := peers_le l
  refine ⟨rfl, lt_of_le_of_lt (flat_le _ 1600 (fun p => ?_) _) (by omega)⟩
  have := enc_le K (l.part b 3136 0 1568 p) (ofFn (O.short (label "link-coins") [l.coins, l.own, l.part b 3136 0 1568 p, [1], le 4 p]))
  rw [List.length_append, Linking.mac, List.length_ofFn]
  exact Nat.add_le_add_right this 32
theorem two_steps {α β γ : Type} {m : Result α} {f : α → Result β} {k : β → Result γ} {P : β → Prop} {Q} (h : (do let a ← m; f a) ⦃ b => P b ⦄)
    (hk : ∀ b, P b → k b ⦃ Q ⦄) : (do let a ← m; let b ← f a; k b) ⦃ Q ⦄ := by
  rw [← bind_assoc_eq]
  exact WP.spec_bind h hk
theorem ok_or_some {T E : Type} (a : T) (e : E) : core.option.Option.ok_or (some a) e = ok (.Ok a) := rfl
theorem step_open (s : engine.Step) :
    core.cmp.PartialEq.ne.trait_default engine.Step.Insts.CoreCmpPartialEqStep s .Passed = ok (decide (s ≠ .Passed)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, step_passed]
variable [Wide] [X : Streams] {O : Oracles} {K : Kem} {raw : Bytes → List Bytes → ℕ → Fin 256} {w : Member} {y : Party w.c}
  {x : keygen.Party}
theorem sent_small {v : alloc.vec.Vec U8} {b} (h : Sent v b) (hb : Small b) : Small v.deref.val := by
  rw [deref_val, GyreHelped.Small, ← bytes_length, h]; exact hb
/-- The run keys with the helpers. -/
theorem helper_keys {l : links.Links} (m : Usize) (hm : m.val = w.c.M) (h : IsLinks w.c.parties l (y.lasting, y.runKey)) :
    (do let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice (Array U8 32#usize)) l.run ⟨m⟩
        alloc.slice.Slice.to_vec (core.clone.CloneArray 32#usize core.clone.CloneU8) s) ⦃ v =>
      Strings v.val (ofFn fun a : Fin w.c.M => y.runKey a) ⦄ := by
  have b := w.bounds
  have hl := cells_len h.2
  step as ⟨s, h1, h2⟩
  obtain ⟨⟨s'⟩, e, rfl⟩ := WP.spec_imp_exists (alloc.slice.Slice.to_vec_spec (core.clone.CloneArray 32#usize core.clone.CloneU8) s
    fun x _ => array_clone x)
  rw [e, spec_ok, Strings, vec_mk_val, h1, List.slice, List.drop_zero, Nat.sub_zero, List.map_take, h.2, ← List.map_take,
    List.take_range, hm, Nat.min_eq_left (by omega), ofFn_range]
/-- The first round of a batch, and each later one. -/
theorem Sim.round {g : Geometry} {P α : Type} {I : shows.Program P} {Y : P → α → Prop} {geo} {p : Part g α} {h z}
    (s : Sim O I Y geo p h z) (b : Slice U8) (hb : Small b.val) : h.round I geo b ⦃ r h' =>
      Gives Sent r (z.round O p (bytes b.val)).1 ∧ Sim O I Y geo p h' (z.round O p (bytes b.val)).2 ∧
        Tells O p (z.round O p (bytes b.val)).2 I Y h' ⦄ := by
  obtain ⟨R, a, c⟩ := s
  exact spec_mono ((c h z a).2 b hb) fun ⟨_, _⟩ ⟨u, v⟩ => ⟨u, ⟨R, v, c⟩, (c _ _ v).1⟩
variable (hX : Outside X O K raw)
include hX
theorem start_step (b : Slice U8) (h : Joining O w y x) : x.start b ⦃ r x' => Steps O w (if bytes b.val = w.task then
    (y.link.first O K).map fun z => (16 :: z.1, { y with phase := .keys, link := z.2 }) else .error .Rule) r x' ⦄ := by
  obtain ⟨l, e, hl, hn⟩ := h.link
  unfold keygen.Party.start
  simp only [Std.lift, bind_tc_ok]
  step with same_spec as ⟨c, hc⟩
  rw [to_slice_val, ← bytes_inj, h.steady.task] at hc
  split
  · rw [if_pos (hc.1 ‹_›)]
    simp only [e, core.option.Option.take, ok_or_some, branch_Ok, bind_tc_ok, Std.uncurry_apply_pair]
    step with link_first hX hl as ⟨r, l', g⟩
    cases r <;> cases ez : y.link.first O K <;> rw [ez] at g <;> try exact g.elim
    · obtain ⟨f1, f2⟩ := first_facts ez hl.range.2.1
      simp only [branch_Ok, bind_tc_ok]
      step with tagged_spec _ _ (sent_small g.1 f2) as ⟨v, hv⟩
      refine ⟨by rw [Sent, hv, deref_val, bytes_cons, g.1]; simp [keygen.LINK_FIRST]; rfl, rfl,
        ⟨⟨h.steady.1, h.steady.2, h.steady.3, h.steady.4, h.steady.5⟩, h.drawn, h.dg, h.holder, h.helper⟩, h.seed, h.view, l', rfl, g.2, f1.trans hn⟩
    · simp only [branch_Err, bind_tc_ok, residual_Err]
      exact (spec_ok _).2 g
  · rw [if_neg fun c => ‹¬ _› (hc.2 c)]
    exact (spec_ok _).2 rfl
theorem keys_step (b : Slice U8) (h : Joining O w y x) : x.keys b ⦃ r x' => Steps O w
    ((y.link.second O K (bytes b.val)).map fun z => (17 :: z.1, { y with phase := .ciphers, link := z.2 })) r x' ⦄ := by
  obtain ⟨l, e, hl, hn⟩ := h.link
  unfold keygen.Party.keys
  simp only [e, core.option.Option.take, ok_or_some, branch_Ok, bind_tc_ok, Std.uncurry_apply_pair]
  step with link_second hX hl b as ⟨r, l', g⟩
  cases r <;> cases ez : y.link.second O K (bytes b.val) <;> rw [ez] at g <;> try exact g.elim
  · obtain ⟨f1, f2⟩ := second_facts ez hl.range.2.1
    simp only [branch_Ok, bind_tc_ok]
    step
    step with tagged_spec _ _ (sent_small g.1 f2) as ⟨v, hv⟩
    refine ⟨by rw [Sent, hv, deref_val, bytes_cons, g.1]; simp [keygen.LINK_SECOND]; rfl, rfl,
      ⟨⟨h.steady.1, h.steady.2, h.steady.3, h.steady.4, h.steady.5⟩, h.drawn, h.dg, h.holder, h.helper⟩, h.seed, h.view, l', rfl, g.2, f1.trans hn⟩
  · simp only [branch_Err, bind_tc_ok, residual_Err]
    exact (spec_ok _).2 g
theorem ciphers_step (b : Slice U8) (h : Joining O w y x) : x.ciphers b ⦃ r x' => Steps O w
    ((y.link.third O K (bytes b.val)).map fun z =>
      let y' : Party w.c := { y with phase := if w.me < w.c.M then .deals else .final, lasting := z.1, runKey := z.2 }
      (y'.deal O w, y')) r x' ⦄ := by
  obtain ⟨l, e, hl, hn⟩ := h.link
  have st : ∀ {a b c d f}, Unmoved O w { x with linking := a, links := b, dealt := c, seed := d, step := f } :=
    ⟨h.steady.1, h.steady.2, h.steady.3, h.steady.4, h.steady.5⟩
  unfold keygen.Party.ciphers
  simp only [e, core.option.Option.take, ok_or_some, branch_Ok, bind_tc_ok, Std.uncurry_apply_pair]
  step with link_third hX hl b as ⟨r, l', g⟩
  cases r <;> cases ez : y.link.third O K (bytes b.val) <;> rw [ez] at g <;> try exact g.elim
  · rename_i k z
    rw [hn] at g
    simp only [branch_Ok, bind_tc_ok]
    step with party_deal_spec (y := { y with phase := if w.me < w.c.M then .deals else .final, lasting := z.1, runKey := z.2 })
      (x := { x with linking := none, links := some k }) hX.toDraws levels st ⟨k, rfl, g⟩ h.drawn as ⟨r, x', m, d, e1, e2, e3, e4, e5⟩
    subst e1 e3
    simp only [branch_Ok, bind_tc_ok, is_helper_eq h.steady.shape, h.steady.me]
    by_cases c : w.me < w.c.M
    · simp only [c, decide_true, if_true, bind_tc_ok] at e2 e5 ⊢
      exact (spec_ok _).2 ⟨e2, rfl, ⟨st, h.drawn, h.dg, h.holder, h.helper⟩, h.seed, h.view, ⟨k, rfl, g⟩, e4, ⟨_, c⟩, rfl, e5 _ rfl⟩
    · simp only [c, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, wipe_bytes] at e2 ⊢
      refine (spec_ok _).2 ⟨e2, rfl, st, ?_⟩
      rw [if_neg c]
      exact ⟨⟨k, rfl, g⟩, h.drawn, h.helper⟩
  · simp only [branch_Err, bind_tc_ok, residual_Err]
    exact (spec_ok _).2 g
theorem nonce_seed (seed task : Array U8 32#usize) (l : Slice U8) (hl : (l.val ≠ [] ∧ Small l.val) ∧ bytes l.val = label "nonce-seed") :
    (do let s ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) seed ()
        hash.short l (Array.make 2#usize [s, task.to_slice]).to_slice) ⦃ r =>
      bytes r.val = ofFn (O.short (label "nonce-seed") [bytes seed.val, bytes task.val]) ⦄ := by
  rw [show core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) seed () = ok seed.to_slice from rfl,
    bind_tc_ok]
  exact short_parts hX.toPlays _ hl.1 hl.2 (by simp [parts]) (by simp)
theorem deals_step (b : Slice U8) (hb : Small b.val) (hp : y.phase = .deals) (j : Fin w.c.M) (hj : j.val = w.me) (h : Keyless O w y x)
    (hs : bytes x.seed.val = w.seed) (hv : y.view = []) (hl : Linked w y x) (hd : x.dealt.val.length = w.c.parties)
    (own : Holds x.dealt.val[w.me]!.val (takenOf O w y j w.me)) : x.deals b ⦃ r x' => Steps O w (y.helps O w j (bytes b.val)) r x' ⦄ := by
  obtain ⟨l, el, hl'⟩ := id hl
  have sz := h.steady.sizes
  unfold keygen.Party.deals Party.helps
  rw [hp]
  step with parties_spec h.steady.shape as ⟨n, hn⟩
  step as ⟨r, hr⟩
  step with deals_loop_spec hX.toDraws levels j b n r h.steady hj hl hn hr hd own as ⟨x', s, i, going, why, d, ex, g⟩
  subst ex
  split <;> rename_i c <;> simp only [c, if_true, Bool.false_eq_true, if_false] at g
  swap
  · rw [g.2, g.1]; exact (spec_ok _).2 rfl
  obtain ⟨rest, a, g1, g2⟩ := g
  step with end_spec _ a as ⟨e, he⟩
  by_cases c : rest = []
  swap
  · simp only [he, if_neg c, branch_Err, bind_tc_ok, residual_Err, g1 c]
    exact (spec_ok _).2 rfl
  obtain ⟨v, ev, dealt⟩ := g2 c
  simp only [he, if_pos c, branch_Ok, bind_tc_ok, ev, links_eq (x := { x with dealt := d }) el, Std.lift]
  generalize hy : ({ y with phase := .circuit, got := fun p => if h : p < w.c.parties then v.1 ⟨p, h⟩ else [] } : Party w.c) = y'
  replace dealt : Dealt O w y' { x with dealt := d } j := hy ▸ dealt
  replace hl' : IsLinks w.c.parties l (y'.lasting, y'.runKey) := hy ▸ hl'
  refine two_steps (helper_keys _ sz.2.2.1 hl') fun keys hk => ?_
  refine WP.spec_bind (batch_task_spec hX.toDraws _ (by simp [GyreHelped.Small])) fun task ht => ?_
  replace ht : bytes task.val = (y'.first O w j).task := by rw [ht, h.steady.run, to_slice_val, made]; rfl
  refine two_steps (nonce_seed hX _ task _ (named "nonce-seed" rfl (by simp))) fun nonce hn1 => ?_
  refine WP.spec_bind (batch_task_spec hX.toDraws _ (by simp [GyreHelped.Small])) fun task2 ht2 => ?_
  replace ht2 : bytes task2.val = batchTask O w "products" := by rw [ht2, h.steady.run, to_slice_val, made]; rfl
  refine two_steps (nonce_seed hX _ task2 _ (named "nonce-seed" rfl (by simp))) fun nonce2 hn2 => ?_
  rw [hs, ht] at hn1
  rw [hs, ht2] at hn2
  simp only [wipe_bytes, bind_tc_ok]
  step with key_circuit (helperPt j) as ⟨kc, hkc⟩
  obtain ⟨R, r1, r2⟩ := follows ‹_› X O hX.toDraws x.geo _ h.steady.geo _ _ (y'.first O w j) kc hkc x.me keys x.run task nonce
    (h.steady.me.trans hj.symm) hk h.steady.run ht hn1
  step with r1 as ⟨hp, hR⟩
  step with Sim.round (p := y'.first O w j) ⟨R, hR, r2⟩ task.to_slice (by simp [GyreHelped.Small]) as ⟨o, hp', u1, u2, _⟩
  rw [to_slice_val, ht] at u1 u2
  unfold Party.relay
  cases o <;> cases ez : (Helper.round O (y'.first O w j) (.new _) (y'.first O w j).task).1 <;> rw [ez] at u1 <;> try exact u1.elim
  · simp only [branch_Ok, bind_tc_ok]
    subst hy
    exact (spec_ok _).2 ⟨u1, rfl, hv, j, hp', ⟨⟨⟨h.steady.1, h.steady.2, h.steady.3, h.steady.4, h.steady.5⟩, h.drawn, h.dg, h.holder,
      h.helper⟩, hj, hl, dealt⟩, ⟨ht2, hn2⟩, rfl, u2⟩
  · simp only [branch_Err, bind_tc_ok, residual_Err]
    exact (spec_ok _).2 u1
theorem circuit_step (b : Slice U8) (hb : Small b.val) (hp : y.phase = .circuit) (hv : y.view = []) {j g} (h : Helping O w y x j)
    (ha : Awaits O w x) (e : x.circuit = some g) (hs : x.step = .Circuit)
    (s : Sim O keycircuit.KeyCircuit.Insts.Gyre_helpedShowsProgram Drew x.geo (y.first O w j) g y.one) :
    keygen.Party.impl.circuit x b ⦃ r x' => Steps O w (y.helps O w j (bytes b.val)) r x' ⦄ := by
  have st : ∀ {a b c d f o}, Unmoved O w { x with circuit := a, s := b, rho_points := c, dg := d, step := f, opened := o } :=
    ⟨h.steady.1, h.steady.2, h.steady.3, h.steady.4, h.steady.5⟩
  unfold keygen.Party.impl.circuit Party.helps Party.relay
  rw [hp]
  simp only [e, core.option.Option.take, ok_or_some, branch_Ok, bind_tc_ok, Std.uncurry_apply_pair]
  step with s.round b hb as ⟨o, g', u1, u2, u3⟩
  generalize Helper.round O _ _ _ = z at u1 u2 u3 ⊢
  obtain ⟨z1, z⟩ := z
  cases o <;> cases z1 <;> try exact u1.elim
  swap
  · simp only [branch_Err, bind_tc_ok, residual_Err]
    exact (spec_ok _).2 u1
  simp only [branch_Ok, bind_tc_ok, Except.bind]
  refine WP.spec_bind u3.step fun t ⟨t1, _⟩ => ?_
  simp only [step_open, bind_tc_ok, decide_eq_true_eq]
  split
  · rw [if_neg fun c => ‹t ≠ _› (t1.2 c)]
    exact (spec_ok _).2 ⟨u1, hs, hv, j, g', ⟨⟨st, h.drawn, h.dg, h.holder, h.helper⟩, h.me, h.linked, h.dealt⟩, ha, rfl, u2⟩
  have ps : z.stage = .passed := t1.1 (not_not.1 ‹_›)
  rw [if_pos ps]
  refine WP.spec_bind (u3.names (.inr ps)).2 fun dg hdg => ?_
  refine WP.spec_bind u3.program fun q hq => ?_
  cases q with
  | none => exact absurd ps hq
  | some q =>
  obtain ⟨-, -, a, ea, ha'⟩ := hq
  generalize hy : Party.absorb O w { y with phase := .middle, one := z } z.dg = y'
  have dr : y'.drawn O w j = a := by
    subst hy
    show (match z.node O (y.first O w j) with | .pass o => o | _ => none) = a
    rw [ea]
  have v' : y'.view = [] := hy ▸ hv
  simp only [ok_or_some, branch_Ok, bind_tc_ok]
  cases a with
  | none =>
    refine WP.spec_bind ha' fun c hc => ?_
    have : y'.node O w j = .stop := by unfold Party.node Party.rest; rw [dr, v']; rfl
    rw [if_pos hc, Party.speak, this, v']
    exact (spec_ok _).2 rfl
  | some o =>
    obtain ⟨a1, a2, a3, a4⟩ := ha'
    have sa : StandsAt O w j y' (tailC w j o (y'.forms O w j)) := fun τ => by rw [rest_some O w j y' dr, v']; rfl
    step with a1 as ⟨c, hc⟩
    rw [if_neg (by simp [hc])]
    step with a2 as ⟨s1, b1⟩
    step with to_vec32 as ⟨v1, c1⟩
    step with a3 as ⟨s2, b2⟩
    step with to_vec32 as ⟨v2, c2⟩
    step with a4 as ⟨s3, b3⟩
    step with to_vec32 as ⟨v3, c3⟩
    simp only [Std.lift, bind_tc_ok]
    refine WP.spec_bind (party_absorb (y := { y with phase := .middle, one := z }) hX.toDraws _ dg.to_slice (by simp [GyreHelped.Small])
      (by exact h.dg)) fun x1 ⟨d, e1, e2⟩ => ?_
    subst e1
    rw [to_slice_val, hdg, hy] at e2
    step with party_open_spec _ v3 (c3 ▸ b3) (by simp [GyreHelped.Small]) as ⟨m, x2, f1, f2⟩
    subst f2
    rw [Party.speak, show y'.node O w j = _ from sa 0, tailC]
    refine ⟨by simpa [List.map_map, Function.comp_def] using f1, ?_⟩
    have sl : y'.seals w = 0 := by rw [Party.seals, v']; rfl
    subst hy
    exact ⟨j, o, ⟨⟨st, h.drawn, e2, h.holder, h.helper⟩, h.me, h.linked, h.dealt⟩, ⟨ha.1, ha.2⟩, dr, c1 ▸ b1, c2 ▸ b2, sl, sa, c3 ▸ b3⟩
end Refine.GyreHelpedBatch
