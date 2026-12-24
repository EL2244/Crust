import Refine.Gyre.Proof.ConductUse
import Refine.Gyre.Proof.ConductStrike
import Refine.Gyre.Proof.Newcomer
/-! # conduct.rs: a request to sign, its echo, and the signature -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre _root_.Gyre.Engine
open gyre.coordinator (Coordinator Stage)
variable [ofRecord : OfRecord] [gyre.Ext] {O : Party.Oracles} {c : Coordinator} {d : Party.Lead} {a : Slice (U32 × Str)}

/-- The node after the echo of the view. -/
theorem Prog.viewed (h : Prog c d) (hs : c.stage = .EchoView) {k} (e : d.plan = .echo k) :
    (c.task.kind = .Reshare → (core c).At (node (d.enter H E k)) .EchoUse) ∧ (c.task.kind ≠ .Reshare → (core c).At (node (d.enter H E k)) .Ends) := by
  rw [Prog, hs] at h
  obtain ⟨h1, ⟨hk, v, e'⟩ | ⟨K, Q, h2, e', h3⟩⟩ := h <;> obtain rfl := Plan.echo.inj (e.symm.trans e')
  · refine ⟨fun _ => ⟨rfl, h1.2.2.1, h1.2.2.2.1, ?_⟩, fun n => absurd hk n⟩
    rw [hk]; exact ⟨v, rfl⟩
  · refine ⟨fun r => absurd r h2.kind, fun _ => ?_⟩
    obtain ⟨u, g, rfl, -⟩ := id h3
    have : d.enter H E (.show u [] g) = { d with plan := .show u [] g } := if_pos (by rw [show d.locked = false from h1.1]; nofun)
    rw [this]
    exact ⟨h1, K, h2, h3⟩
theorem echo_use_done (hW : Words64) (hA : Answers O) (h : Takes O c d a) (hs : c.stage = .EchoUse) {k} (e : d.plan = .echo k) :
    conduct.Coordinator.in_use c a ⦃ e c' => Done O (if d.locked ∧ d.task.kind = .sign ∧ (said a.val).length < d.task.who.T then
      d.strike else let x := d.object O (said a.val)
      if x.Objected then x.askAnswers else if ¬ x.locked ∧ ∃ y ∈ said a.val, y.2 = [3] then x.vote
      else x.relay O (said a.val) 5 (fun d => { d with view := O.view d.view 5 [] }.enter H E k) .running) e c' ⦄ := by
  have hp := h.prog
  rw [Prog, hs] at hp
  obtain ⟨lk, st, tr, hp⟩ := hp
  have lk : d.locked = true := lk
  have kd := h.is.task.kind
  have go {next} (hP : (core c).At (node (d.enter H E k)) next) (hn : next = .First ∨ next = .Giving) :=
    echoes_done hW hA h (.inr hs) e (by simp [lk, hs]) next hP (by rcases hn with rfl | rfl <;> simp [Summing, mode])
  have few : a.len < c.task.committee.t ↔ (said a.val).length < d.task.who.T := by rw [← h.is.T]; simp [said, UScalar.lt_equiv]
  unfold conduct.Coordinator.in_use
  simp only [hs, kind_eq, bind_tc_ok]
  rw [show (core c).task = c.task from rfl] at hp
  cases ek : c.task.kind <;> rw [ek] at hp kd <;> dsimp only [kind] at hp kd
  · obtain ⟨sh, m, e'⟩ := hp
    obtain rfl := Plan.echo.inj (e.symm.trans e')
    rw [if_neg (by decide), if_neg (by decide), if_neg (by rw [kd]; simp), bind_tc_ok]
    obtain ⟨v, g, e2, -⟩ := key_first m
    refine go ?_ (.inl rfl)
    rw [e2, enter_next lk]
    exact ⟨lk, congrArg (· + 1) sh, .inl ⟨ek, st, m, e2.symm⟩⟩
  · obtain ⟨hc, ne, hi, m, Q, e', hm, hQ⟩ := hp
    obtain rfl := Plan.echo.inj (e.symm.trans e')
    rw [if_pos (by decide)]
    split
    · rename_i z
      rw [if_pos ⟨lk, kd, few.1 z⟩]
      exact strike_done h hs ek ⟨lk, ek, hc, hi⟩
    · rename_i z
      rw [if_neg (by decide), if_neg (fun c => z (few.2 c.2.2)), bind_tc_ok]
      obtain ⟨o1, -, s, y, hs', hy, hsy⟩ := signing h.is.task h.starts.valid ek
      obtain ⟨v, note, g, A, B, rfl, nn, b1, b2⟩ := hQ.begin ne (h.is.task.atOnce ▸ o1) h.is.task.wide hm fun _ h => Option.mem_unique h hy ▸ hsy
      refine go ?_ (.inl rfl)
      rw [enter_new lk nn]
      rw [show (node d).task.atOnce = c.task.at_once.val from h.is.task.atOnce] at b1 b2
      refine ⟨lk, rfl, .inr ⟨ek, hc, ne, (show d.tried = 0 from tr) ▸ Nat.zero_le _, rfl, A, B, b1, fun s' h' => ?_⟩⟩
      obtain rfl : s = s' := Option.some.inj (hs'.symm.trans h')
      exact b2
  · obtain ⟨v, e'⟩ := hp
    obtain rfl := Plan.echo.inj (e.symm.trans e')
    rw [if_neg (by decide), if_pos (by decide), if_neg (by rw [kd]; simp), bind_tc_ok]
    exact go ⟨lk, ek, v, rfl⟩ (.inr rfl)
attribute [local irreducible] High Fips204.assemble in
theorem signature_done (hW : Words64) (hA : Answers O) (h : Takes O c d a) (hs : c.stage = .Settle) {v K} (e : d.plan = .tell v K) :
    conduct.Coordinator.signature c a ⦃ e c' => Done O (d.signature O E decoder assemble v.length K (said a.val)) e c' ⦄ := by
  have hp := h.prog
  rw [Prog, hs] at hp
  obtain ⟨lk, hk, hc, v', A, ch, e', hK, hch, hp⟩ := hp
  obtain ⟨rfl, rfl⟩ := Plan.tell.inj (e.symm.trans e')
  obtain ⟨-, -, s, y, hs', hy, hsy⟩ := signing h.is.task h.starts.valid hk
  have hf := h.starts.toFirm
  have big := words_max hW
  obtain ⟨f1, f2, f3, -⟩ := hf.big
  have ef := h.is.batch.f
  unfold conduct.Coordinator.signature Party.Lead.signature
  refine spec_bind (form_eq _ _) fun wide hw => ?_
  obtain ⟨sg, hv, hS, hsg⟩ : ∃ sg, ((if wide then ok circuit.N1 else finish.MASK_VALUES) ⦃ n => n.val = v.length ∧ n.val ≤ 1280 ⦄) ∧
      Settles s.key ch sg v.length d.set ∧ ∀ mask : Words, (if wide then do
        let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice finish.Doubt) c.doubts 0#usize
        let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice finish.Challenge) c.challenges 0#usize
        finish.Doubt.signature b s.key x mask.deref
      else do
        let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice finish.Challenge) c.challenges 0#usize
        finish.signature s.key x c.psi.deref mask.deref) = sg mask.deref := by
    have hp := hp s hs'
    have := N1_val
    obtain ⟨_, e0, rfl⟩ := spec_imp_exists (vec_nth (v := c.challenges) (i := 0#usize) hch)
    rw [show (core c).task = c.task from rfl] at hp
    cases hf : c.task.form <;> rw [hf] at hp hw
    · obtain rfl : wide = false := by simpa using hw
      obtain ⟨h1, h2⟩ := hp
      refine ⟨_, ?_, h1 ▸ h2, fun mask => by simp only [Bool.false_eq_true, if_false, e0, bind_tc_ok]; rfl⟩
      unfold finish.MASK_VALUES; step*
      omega
    · obtain rfl : wide = true := hw.2 rfl
      obtain ⟨h1, b, hb, h2⟩ := hp
      obtain ⟨_, e1, rfl⟩ := spec_imp_exists (vec_nth (v := c.doubts) (i := 0#usize) hb)
      exact ⟨_, (spec_ok _).2 (by omega), h1 ▸ h2, fun mask => by simp only [if_true, e0, e1, bind_tc_ok]⟩
  refine spec_bind hv fun n ⟨en, ln⟩ => spec_bind (decoded_spec hW h.is hf a h.starts.ans _ n 0#usize (by omega) (by simp)) ?_
  rw [show message.MASK.val = 10 by unfold message.MASK; rfl, show (0#usize).val = 0 from rfl, en]
  rintro ⟨r, c1⟩ hr
  generalize d.decoded decoder (said a.val) 10 v.length 0 = z at hr ⊢
  obtain _ | ⟨good, vs⟩ := r <;> obtain _ | ⟨g, d1⟩ := z
  · exact fail_done hr (hf.name _)
  · exact hr.elim
  · exact hr.elim
  obtain ⟨i1, k1, ⟨l, rfl⟩, hg, many, am, -⟩ := hr
  have lg : good.val.length = g.length := by rw [← nats_length, ← hg.1, List.length_map]
  simp only [Std.uncurry_apply_pair, Option.elim_some]
  step as ⟨i, ei⟩; step as ⟨pts, ep⟩
  have np : nats pts.val = (g.take (d.batch.f + 1)).map (·.1) := by rw [List.map_take, hg.1, ep, ei, ef]; simp [nats]
  have sub : (nats pts.val).Sublist (g.map (·.1)) := np ▸ (List.take_sublist _ _).map _
  refine spec_bind (weights_spec pts 0#u32 (am.sub sub).nodup (fun p hp => (hf.entry (hf.members.2 p (am.2 p (sub.subset hp)))).2.2.trans_lt (by decide))
    (by decide) (by rw [ep]; simp; omega)) fun w hw' => spec_bind (combine_through _ _ n _ 0 (g.map (·.2)) (deref_val w ▸ hw')
      (by rw [deref_val]; exact List.forall₂_map_right_iff.2 (hg.2.imp fun _ _ h => ⟨h.1, by omega⟩)) (by rw [np]; simp) (by omega)) fun mask hm => ?_
  rw [np, en] at hm
  obtain ⟨r, f, w1, hfind, hhigh, hS⟩ := hS
  obtain ⟨σ, eσ, hσ⟩ := hS mask.deref _ (deref_val mask ▸ hm) (by simp [Party.through])
  obtain ⟨made, em, -, hσ⟩ := spec_imp_exists hσ
  have e1 : c1.doubts = c.doubts := congrArg Core.doubts k1.1
  have e2 : c1.challenges = c.challenges := congrArg Core.challenges k1.1
  have e3 : c1.psi = c.psi := congrArg Core.psi k1.1
  have hs1 : c1.task.sharing = some s := k1.task ▸ hs'
  rw [hs1]
  dsimp only
  simp only [alloc.vec.Vec.index_slice_index] at hsg
  rw [← e1, ← e2, ← e3] at hsg
  rw [hsg, em]
  simp only [bind_tc_ok, Std.uncurry_apply_pair, lift]
  refine spec_bind (hA.view _ _ _) fun V hV => ?_
  rw [i1.view, show message.SIGNED.val = 15 by unfold message.SIGNED; rfl] at hV
  unfold High at hhigh
  rw [hhigh, hsy.1.encoded] at hσ
  simp only [hy, hfind, Party.Lead.value, eσ, Option.bind_eq_bind, Option.bind_some, assemble, ← hσ, ← hs1]
  have i2 : Mirrors { c1 with stage := .Idle, view := V } { d.name l with view := O.view d.view 15 [], plan := K } :=
    { i1 with view := hV, mode := by rw [← i1.mode, k1.2, hs]; rfl }
  have o2 : Open O { d.name l with view := O.view d.view 15 [], plan := K } :=
    { h.starts.toOpen.name l with toFirm := { hf.name l with } }
  cases made
  · exact fail_done i2 o2.toFirm
  · refine (spec_ok _).2 ⟨⟨rfl, i1.tried⟩, i2, o2.waits (h.running (by rw [hs]; rfl)) (h.starts.locked (by simp [Past, hs])) (by simp [Summing])
      (by simp [Asking]), ?_⟩
    show (core c1).Idle _
    rw [k1.1]
    exact ⟨lk, hk, hc, hK⟩
theorem join_loop (body : Span × Str → Result (ControlFlow (Span × Str) Str)) (l : Slice Str) (out : Str)
    (hb : ∀ it (o : Str), body (it, o) = do
      let (x, it') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
      match x with
      | none => ok (done o)
      | some k => do
        let v ← Slice.index_usize l k
        let o' ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o v.deref
        ok (cont (it', o')))
    (h : out.val.length + (l.val.map (·.val.length)).sum ≤ Usize.max) :
    loop body (⟨0#usize, l.len⟩, out) ⦃ r => bytes r.val = bytes out.val ++ (l.val.map (bytes ·.val)).flatten ⦄ := by
  refine index_loop _ (fun j (r : Str) => bytes r.val = bytes out.val ++ ((l.val.take j).map (bytes ·.val)).flatten ∧
    r.val.length = out.val.length + ((l.val.take j).map (·.val.length)).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' r hj e ⟨h1, h2⟩
    have hj : j.val < l.val.length := by simpa using hj
    obtain ⟨s1, s2⟩ := sum_take_succ (fun v : Str => v.val.length) l.val hj
    simp only [hb, e, bind_tc_ok]
    step as ⟨v, hv⟩
    refine spec_bind (Rust.extend_spec _ _ (by rw [deref_val, hv]; omega)) fun r' hr => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [hr, bytes_append, h1, take_succ_getElem _ hj, deref_val, hv, List.map_append, List.flatten_append, List.append_assoc]; simp
    · rw [hr, List.length_append, deref_val, hv]; omega
  · rintro it it' r e ⟨h1, -⟩
    simp only [hb, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1⟩
theorem option_ne (a b : Option Usize) : core.cmp.PartialEq.ne.trait_default (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqUsize)
    a b ⦃ r => r = true ↔ a ≠ b ⦄ := by
  unfold core.cmp.PartialEq.ne.trait_default
  cases a <;> cases b <;> simp [core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqUsize.eq]
theorem lead_sign_spec (hW : Words64) (hA : Answers O) (h : CInv O c d) (hr : Room d) (m : Slice U8) (parties : Slice U32) (approvals : Slice Str)
    (hl : m.val.length + (approvals.val.map (·.val.length)).sum < 2 ^ 40) : conduct.Coordinator.sign c m parties approvals ⦃ ok c' =>
      let s := d.sign O (bytes m.val) (nats parties.val) (approvals.val.map (bytes ·.val))
      ok = s.1 ∧ CInv O c' s.2 ⦄ := by
  have hf := h.tidy.toFirm
  have sh := h.prog.shape h.is hf
  have big := words_max hW
  have no (e : ∀ k, d.mode = .running → d.plan ≠ .ask k) : d.sign O (bytes m.val) (nats parties.val) (approvals.val.map (bytes ·.val)) = (false, d) := by
    unfold Party.Lead.sign
    split
    · exact absurd ‹_› (e _ ‹_›)
    · rfl
  unfold conduct.Coordinator.sign
  by_cases hs : c.stage = .Idle
  swap
  · rw [no fun k hm e => ?_]
    · split
      · exact (spec_ok _).2 ⟨rfl, h⟩
      · rw [lead_stage_ne, bind_tc_ok, if_pos (by simpa using hs)]; exact (spec_ok _).2 ⟨rfl, h⟩
    · rw [← h.is.mode] at hm
      have e : (node d).plan = .ask k := e
      revert hs hm sh
      cases c.stage <;> simp [Shape, mode, e]
  have hp := h.prog
  rw [Prog, hs] at hp
  obtain ⟨lk, hk, hc, hp⟩ := hp
  obtain ⟨-, -, s, y, hs', hy, hsy⟩ := signing h.is.task hf.valid hk
  have md : d.mode = .running := by rw [← h.is.mode, hs]; rfl
  rw [hs']
  dsimp only
  rw [lead_stage_ne, bind_tc_ok, if_neg (by simp [hs])]
  refine spec_bind (left_spec hc) fun i hi => ?_
  split
  · rename_i z
    have e : (core c).rest = [] := by rw [← List.length_eq_zero_iff, ← hi, z]; rfl
    rw [no fun k _ e' => nomatch (Rest.nil (e ▸ hp)).symm.trans e']
    exact (spec_ok _).2 ⟨rfl, h⟩
  rename_i z
  have ne : (core c).rest ≠ [] := fun e => z (UScalar.eq_of_val_eq (by rw [hi, e]; rfl))
  obtain ⟨k, ek, hk'⟩ := hp.ask ne
  obtain ⟨Q, eQ, hQ⟩ := hk' (bytes m.val)
  obtain ⟨g0, tg, -, ⟨-, ts⟩, -, -, l3, sd⟩ := h.tidy.live (by rw [md]; nofun)
  have sd : d.side = .none := by_contra fun n => (sd n).2.2.2.2 md lk k ek
  have l3 := l3 (by simp [Past, hs])
  have go (msg : Str) (ne' : msg.val ≠ []) : (do
      let a ← online.mu_of s.key m
      let a1 ← hash.view c.view message.SIGN m
      let (_, self1) ← Coordinator.send { c with view := a1, idle_view := c.view, tried := 0#usize, mu := a } msg (alloc.vec.Vec.new Str) .EchoUse
      ok (true, self1)) ⦃ ok c' => ok = true ∧ CInv O c' ({ d with view := O.view d.view 7 (bytes m.val), idle := (d.view, d.plan), tried := 0, plan := k (bytes m.val), set := [] }.send (bytes msg.val) [] .running).2 ⦄ := by
    refine spec_bind (mu_of_spec hsy.1 m) fun mu hmu => spec_bind (hA.view _ _ _) fun V hV => ?_
    rw [h.is.view, show message.SIGN.val = 7 by unfold message.SIGN; rfl] at hV
    refine spec_bind (send_spec (c := { c with view := V, idle_view := c.view, tried := 0#usize, mu := mu }) (d := { d with view := O.view d.view 7 (bytes m.val), idle := (d.view, d.plan), tried := 0, plan := k (bytes m.val), set := [] })
      { h.is with view := hV, idle := h.is.view, tried := rfl } hr.log hW msg _ _) ?_
    rintro ⟨_, c'⟩ ⟨-, i1, e1, e2⟩
    refine (spec_ok _).2 ⟨rfl, i1, Firm.sends (d := { d with view := O.view d.view 7 (bytes m.val), idle := (d.view, d.plan), tried := 0, plan := k (bytes m.val), set := [] })
      (mode := .running) { hf with } sd g0 (ts (by rw [md]; nofun)) nofun (by simpa [bytes] using ne') (.inl rfl) (.inl tg)
      (by rw [e2]; simp [Summing]) fun _ => ⟨l3, tg⟩, ?_⟩
    unfold Prog
    rw [e1, e2]
    refine ⟨lk, rfl, rfl, ?_⟩
    rw [show (core { c with view := V, idle_view := c.view, tried := 0#usize, mu := mu }).task.kind = .Sign from hk]
    exact ⟨hc, ne, hp, _, Q, eQ, ⟨y, hy, hmu⟩, hQ⟩
  unfold Party.Lead.sign
  rw [md, show d.plan = .ask k from ek]
  dsimp only
  split
  · rename_i many
    rw [if_pos (.inl (by rw [nats_length]; scalar_tac))]
    exact (spec_ok _).2 ⟨rfl, h⟩
  rename_i many
  have few : parties.val.length ≤ 128 := by scalar_tac
  simp only [core.slice.Slice.is_empty, bind_tc_ok]
  split
  · rename_i z
    have z : nats parties.val = [] := by simpa [nats] using z
    step as ⟨m1, e1⟩; step as ⟨i1, _⟩; step as ⟨m2, e2⟩
    rw [if_neg (by simp [z]), if_pos z, show 7 :: bytes m.val = bytes m2.val by rw [e2, e1]; unfold message.SIGN; rfl, ← show d.plan = .ask k from ek]
    exact go m2 (by simp [e2, e1])
  rename_i z
  have z : nats parties.val ≠ [] := by simpa [nats] using z
  step as ⟨m1, e1⟩
  refine spec_bind (put_parties_spec _ _ (by simp [e1]; omega)) fun m2 e2 => ?_
  have l2 : m2.val.length = 2 + parties.val.length := by rw [← bytes_length, e2, e1]; simp [Party.putParties]; omega
  refine spec_bind (join_loop _ approvals m2 (fun _ _ => rfl) (by omega)) fun m3 e3 => ?_
  rw [e2, show bytes m1.val = [10] by rw [e1]; unfold message.SIGN_APPROVED; rfl] at e3
  generalize eh : Party.putParties (nats parties.val) ++ (approvals.val.map (bytes ·.val)).flatten = head
  have e3 : bytes m3.val = 10 :: head := by rw [e3, ← eh]; rfl
  have l3 : m3.val.length = head.length + 1 := by rw [← bytes_length, e3]; rfl
  have lh : head.length ≤ 2 ^ 40 + 129 := by
    rw [← eh, List.length_append, List.length_flatten, List.map_map]
    simp only [Party.putParties, List.length_cons, List.length_map, nats_length, Function.comp_def, bytes_length]; omega
  step as ⟨i1, ei⟩; step as ⟨m4, e4⟩; step as ⟨b, eb⟩
  have eb : bytes b.val = head ++ bytes m.val := by rw [eb, bytes_drop, e4, bytes_append, e3]; rfl
  refine spec_bind (approved_by_spec hW hA c.task (Party.replayed d.task 0 ⟨[], [], [], [], 0, 0⟩ [] ⟨[], [], []⟩ []) h.is.task
    (.of_valid (h.is.task.who ▸ hf.valid.1)) b
    (by rw [← bytes_length, eb]; simp; omega)) fun o ho => spec_bind (option_ne _ _) fun q hq => ?_
  have iff : q = true ↔ d.task.approvals O (head ++ bytes m.val) ≠ some head.length := by
    rw [hq, Party.Task.approvals, ← eb, ← ho, show head.length = i1.val by rw [ei]; simp; omega]
    cases o <;> simp [UScalar.eq_equiv]
  split
  · rw [if_pos (.inr ⟨z, iff.1 ‹_›⟩)]
    exact (spec_ok _).2 ⟨rfl, h⟩
  · rename_i nq
    rw [if_neg (by rw [nats_length]; rintro (c | c); omega; exact nq (iff.2 c.2)),
      show 10 :: head ++ bytes m.val = bytes m4.val by rw [e4, bytes_append, e3], ← show d.plan = .ask k from ek]
    exact go m4 (by rw [← List.length_pos_iff, e4]; simp; omega)
end Refine.Gyre
