import Refine.SeedEngine.Proof.After.Ready
import Refine.SeedEngine.Proof.After.Judge
import Refine.SeedEngine.Proof.After.Start
/-! # A run after the message: take, send, settle and finish -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.After
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Proof
variable {X : seed_engine.Ext} {aes : Cipher} {k : keys.Keys} {r : run.Run} {x : Online}

theorem restage (R : Drives r x) (s : run.Stage) : Drives { r with stage := s } { x with stage := s } :=
  ⟨R.fixed, ⟨R.view.1, rfl, R.view.2.2⟩, R.store, R.coins, R.waiting, R.tables, R.panels, R.bounds, R.unused, R.names, R.pending, R.seals⟩
theorem judged_keeps (x : Online) (n : ℕ) (b : Bytes) : (x.judged n b).2 = { x with kept := (x.judged n b).2.kept } := by
  unfold Online.judged
  split
  · rfl
  split <;> rfl

theorem taken_at (W : Words64) (h : Running x.plan) (S : Serves X aes k x.plan) (T : ServesRounds k x.plan) (R : Drives r x) (U : Settled x)
    (hs : x.stage = .Sent) (reply : Slice U8) {a} (e : x.takenTagged (bytes reply.val) = .ok a) :
    run.Run.taken r reply ⦃ o r' => Closes Done o { r' with stage := .Ready } (a.1, { a.2 with stage := .Ready }) ⦄ := by
  obtain ⟨ep, em, es, er, el⟩ := R.fixed
  obtain ⟨eg, est, ed, ek, eo⟩ := R.view
  have lt := (U.2.2.2 hs).1
  have := h.lengths.2.2.1
  have := umax W
  rw [cap_eq] at *
  unfold Online.takenTagged at e
  unfold run.Run.taken
  step as ⟨n, hn⟩
  have hn : n.val = x.done + 1 := by omega
  rw [ep]
  step with T.replied n r.me (by omega) (by omega) (em ▸ (me_bit R).1) as ⟨len, hlen⟩
  rw [hn, em] at hlen
  by_cases c : reply.val.length = repliedTo x.plan (x.done + 1) x.me + tailBytes x.plan (x.done + 1) + sumBytes x.plan (x.done + 1) x.me
  swap
  · rw [Party.untagged, bytes_length, if_pos c, halts_pure] at e
    subst e
    rw [if_pos (by simpa [UScalar.eq_equiv, hlen] using c)]
    exact (spec_ok _).2 (refuses (rel := Done) (restage R .Ready) U.1 _)
  rw [if_neg (by simpa [UScalar.eq_equiv, hlen] using c)]
  refine spec_bind (T.unseals r x reply _ rfl R lt c) fun o ho => ?_
  have cut {b} (g : x.untagged (repliedTo x.plan (x.done + 1) x.me + tailBytes x.plan (x.done + 1)) (bytes reply.val) = .ok b) :
      b.length = repliedTo x.plan (x.done + 1) x.me + tailBytes x.plan (x.done + 1) := by
    rw [Party.untagged, bytes_length, if_neg (not_not.2 c)] at g
    split at g <;> cases g
    rw [List.length_take, bytes_length]; omega
  generalize x.untagged _ _ = y at e ho cut
  rcases o with reply | _ <;> rcases y with _ | _ <;> simp only [Matches] at ho <;> subst ho <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
  swap
  · cases halts_pure.1 e
    exact (spec_ok _).2 (refuses (rel := Done) (restage R .Ready) U.1 _)
  replace c := (bytes_length _).symm.trans (cut rfl)
  simp only [Online.taken] at e
  rw [bytes_length, if_neg (not_not.2 c)] at e
  step as ⟨ch, hch⟩
  step with T.reads r x reply ch _ _ rfl R U hs (by omega) hch as ⟨o, r1, ch1, e1, St, ho⟩
  generalize r1.store = s at *
  subst e1
  have R1 : Drives { r with store := s } { x with mem := x.afterReply (bytes reply.val) } :=
    ⟨R.fixed, R.view, St, R.coins, R.waiting, R.tables, R.panels, R.bounds, R.unused, R.names, R.pending, R.seals⟩
  split at ho <;> rename_i q
  · rw [if_pos q, halts_pure] at e
    subst e ho
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    exact (spec_ok _).2 (refuses (rel := Done) (restage R1 .Ready) U.1 _)
  rw [if_neg q] at e
  obtain ⟨rfl, ho⟩ := ho
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with Refine.SeedEngine.Proof.close_spec ho as ⟨g, coins, hg, G⟩
  rw [hn, eg] at hg G
  generalize oracle "seed-engine/chain" _ = t at *
  apply spec_bind (Pₘ := fun _ => True)
  · split <;> simp
  rintro ws -
  apply spec_bind (Pₘ := fun _ => True)
  · split <;> step
  rintro u -
  step as ⟨hd, hhd⟩
  simp only [hhd, if_true, bind_tc_ok, R.unused.1]
  apply spec_bind (Pₘ := fun y => y = (r.plan.link, none))
  · cases r.plan.link <;> simp
  rintro _ rfl
  have R2 : Drives { r with store := s, g := g, done := n, link := none }
      { x with mem := x.afterReply (bytes reply.val), g := read t 0 64, done := x.done + 1 } :=
    ⟨R.fixed, ⟨hg, est, hn, ek, eo⟩, St, R.coins, R.waiting, R.tables, R.panels, ⟨R.bounds.1, lt⟩, ⟨rfl, R.unused.2⟩, R.names, R.pending,
      R.seals⟩
  show (run.after.Run.judged { r with store := s, g := g, done := n, link := none } n reply >>= _) ⦃ _ ⦄
  refine spec_bind (judged_spec W (by exact h) (by exact S) R2 n reply (by rw [hn]; show tailBytes x.plan _ ≤ _; omega)) fun ⟨o, r2⟩ ⟨m, R3⟩ => ?_
  rw [hn] at m R3
  generalize hy : Online.judged _ (x.done + 1) (bytes reply.val) = y at e m R3
  have keep : y.2.plan = x.plan := by rw [← hy, judged_keeps]
  obtain ⟨y1, y⟩ := y
  dsimp only at e m R3 keep
  cases o <;> cases y1 <;> simp only [Matches] at m
  swap
  · rw [if_pos nofun, halts_pure] at e
    subst e m
    simp only [Std.uncurry_apply_pair, bind_tc_ok, Take.passed_on]
    exact (spec_ok _).2 (refuses (rel := Done) (restage R3 .Ready) (keep ▸ U.1) _)
  rw [if_neg (by simp)] at e
  obtain ⟨b, e2, e⟩ := halts_bind.1 e
  cases halts_pure.1 e
  simp only [Std.uncurry_apply_pair, bind_tc_ok]
  step with fold_active_spec (keep ▸ h) (keep ▸ S) R3 n G (hn ▸ e2) as ⟨gd, r3, c3, h1, R4, h3⟩
  have c0 : r3.claims.len = 0#usize := UScalar.eq_of_val_eq (by simp [R4.unused.2.2.1])
  rw [c0]
  unfold run.Run.taken_loop
  refine spec_bind (index_loop _ (fun _ z => z = (r3.claims, c3, gd)) (fun z => z = (r3.plan, r3.claims, c3, gd)) _ _ _ le_rfl rfl (by simp) ?_) ?_
  · rintro it it' _ e rfl
    simp [run.Run.taken_loop.body, e]
  rintro _ rfl
  have R5 : Drives { r3 with coins := some c3, stage := .Ready } { y with pending := b.2.1, coins := some (t, b.2.2), stage := .Ready } :=
    ⟨R4.fixed, ⟨R4.view.1, rfl, R4.view.2.2⟩, R4.store, .some h3, R4.waiting, R4.tables, R4.panels, R4.bounds, R4.unused, R4.names, R4.pending,
      R4.seals⟩
  simp only [Std.uncurry_apply_pair, h1]
  split <;> rw [spec_ok]
  · exact ⟨trivial, R5, keep ▸ U.1, nofun, nofun, nofun⟩
  · exact refuses (rel := Done) R5 (keep ▸ U.1) _

theorem take_at (W : Words64) (h : Running x.plan) (S : Serves X aes k x.plan) (T : ServesRounds k x.plan) (R : Drives r x) (U : Settled x)
    (reply : Slice U8) (a) (eq : x.take k (bytes reply.val) = .ok a) :
    run.Run.take r k reply ⦃ o r' => Matches Done o a.1 ∧ Drives r' a.2 ∧ Settled a.2 ⦄ := by
  obtain ⟨b, ea, rfl⟩ := halts_map.1 eq
  have K : Closes Done (.Err .Order) { r with stage := .Ready } (.error .Order, { x with stage := .Ready }) := refuses (restage R .Ready) U.1 _
  unfold run.Run.take
  rw [if_neg (by simp [R.seals.1])]
  step with fits_spec W R k as ⟨f, hf⟩
  rw [R.view.2.1]
  by_cases c : x.On k
  swap
  · rw [if_neg fun z => c z.1, halts_pure] at ea
    subst ea
    rw [if_neg (mt hf.1 c), bind_tc_ok]
    exact closes_spec K
  rw [if_pos (hf.2 c)]
  cases hs : x.stage <;> simp only [hs, c, true_and, reduceCtorEq, if_true, if_false] at ea <;> dsimp only
  case Joined => exact absurd hs U.2.1
  case Sent =>
    obtain ⟨⟨o, r'⟩, e, E⟩ := spec_imp_exists (taken_at W h S T R U hs reply ea)
    rw [e, bind_tc_ok]
    show (ok (r', o) >>= _) ⦃ _ ⦄
    rw [bind_tc_ok]
    exact closes_spec E
  all_goals
    cases halts_pure.1 ea
    rw [bind_tc_ok]
    exact closes_spec K

theorem round_keeps {y : Party} {e z} (g : y.round k = .ok (e, z)) :
    z.plan = y.plan ∧ z.done = y.done ∧ z.me = y.me ∧ z.setup = y.setup ∧ z.print = y.print := by
  simp only [Party.round, need_bind] at g
  repeat' first | split at g | (cases halts_pure.1 g; exact ⟨rfl, rfl, rfl, rfl, rfl⟩) | (obtain ⟨-, g⟩ : _ ∧ _ := g) |
    (obtain ⟨_, g⟩ : ∃ _, _ := g) | (rw [need_bind] at g) | (rw [draws_bind] at g) | cases g
theorem tail_keeps {a} (e : x.tail aes k = .ok a) : Keeps a.2 x := by
  unfold Online.tail at e
  rcases c : verdictIn x.plan (x.done + 1) with _ | c <;> rw [c] at e
  · cases halts_pure.1 e; exact .rfl
  · simp only [Option.elim, Online.judge, need_bind, draws_bind, halts_pure] at e
    obtain ⟨-, _, -, _, -, rfl⟩ := e
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem seal_keeps (y : Party) (out : Bytes) : (y.seal k out).2 = { y with sum := (y.seal k out).2.sum } := by
  unfold Party.seal; dsimp only; split <;> rfl

/-- After the places come the Verdict of a check and the seal. -/
theorem round_at (W : Words64) (F : Either k) (h : Running x.plan) (S : Serves X aes k x.plan) (T : ServesRounds k x.plan) (R : Drives r x)
    (fit : x.On k) (lt : x.done < rounds x.plan) {r₀ out a} (p : run.Run.places r₀ k = .ok (.Ok out, r)) (ho : out.val.length < 2 ^ 58)
    (e : x.tail aes k = .ok a) : run.after.Run.round r₀ k ⦃ o r' => let d := a.2.toParty.seal k (bytes out.val ++ a.1)
      Matches Same o (.ok d.1) ∧ Drives r' { a.2 with toParty := d.2 } ⦄ := by
  have M := umax W
  have hd : r.done.val < 4294967296 := cap_eq ▸ R.view.2.2.1 ▸ R.bounds.2.trans_lt h.lengths.2.2.1
  have K := tail_keeps e
  simp only [run.after.Run.round, p, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨n, hn⟩
  step with verdict_in_spec as ⟨o, eo⟩
  rw [hn, R.fixed.1, R.view.2.2.1] at eo
  rw [Online.tail, ← eo] at e
  refine spec_bind (Pₘ := fun y => bytes y.2.val = bytes out.val ++ a.1 ∧ y.2.val.length < 2 ^ 59 ∧ Drives y.1 a.2) ?_ fun ⟨r1, o1⟩ ⟨h1, h2, R1⟩ => ?_
  · rcases o with _ | c
    · cases halts_pure.1 e
      exact (spec_ok _).2 ⟨by simp, by dsimp only; omega, R⟩
    · exact judge_spec W F h S R fit c eo.symm out ho e
  rw [← h1]
  exact spec_bind (T.seals r1 a.2 o1 K.1 R1 (K.on fit) (K.2.1 ▸ lt) h2) fun _ g => (spec_ok _).2 g

theorem message_at (W : Words64) (F : Either k) (h : Running x.plan) (S : Serves X aes k x.plan) (T : ServesRounds k x.plan) (R : Drives r x)
    (U : Settled x) {a} (g : x.message aes k = .ok a) : run.Run.message r k ⦃ o r' => Closes Same o r' a ⦄ := by
  unfold Online.message at g
  unfold run.Run.message run.Run.prepared
  simp only [bind_assoc_eq]
  step with fits_spec W R k as ⟨f, hf⟩
  have no (c : ¬ x.On k ∨ x.done = rounds x.plan) : Closes Same (.Err .Order) r a := by
    rw [if_pos c, halts_pure] at g
    exact g ▸ refuses R U.1 _
  by_cases fit : x.On k
  swap
  · rw [if_neg (mt hf.1 fit)]
    simpa [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on] using no (.inl fit)
  rw [if_pos (hf.2 fit), if_pos (R.fixed.1 ▸ U.1)]
  simp only [bind_assoc_eq]
  step as ⟨n, hn⟩
  have ec : r.done = n ↔ x.done = rounds x.plan := by rw [← R.view.2.2.1, ← R.fixed.1, ← hn]; simp [nums]
  by_cases d : x.done = rounds x.plan
  · rw [if_pos (ec.2 d)]
    simpa [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on] using no (.inr d)
  rw [if_neg (mt ec.1 d), stageNe_eq]
  rw [if_neg (not_or.2 ⟨not_not.2 fit, d⟩)] at g
  obtain ⟨⟨e1, y⟩, g1, g⟩ := halts_bind.1 g
  simp only [bind_tc_ok]
  refine spec_bind (Pₘ := fun z => Closes Done z.1 z.2 (e1, y) ∧ (e1 = .ok () → Keeps y x ∧ y.stage = .Prepared)) ?_ fun ⟨o, r1⟩ ⟨E, K⟩ => ?_
  · split <;> rename_i c
    · exact ready_spec W h S R U (by rwa [if_neg (by simpa [R.view.2.1] using c)] at g1)
    · have c : x.stage = .Prepared := by simpa [R.view.2.1] using c
      rw [if_pos c, halts_pure] at g1
      cases g1
      exact (spec_ok _).2 ⟨⟨trivial, R, U⟩, fun _ => ⟨.rfl, c⟩⟩
  cases o <;> cases e1 <;> simp only [Closes] at E <;>
    simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
  swap
  · cases halts_pure.1 g; exact (spec_ok _).2 E
  obtain ⟨K, k5⟩ := K rfl
  obtain ⟨k1, k2, -⟩ := id K
  obtain ⟨-, R1, U1⟩ := E
  obtain ⟨⟨e2, z⟩, g2, g⟩ := halts_bind.1 g
  have fit1 := K.on fit
  have lt : y.done < rounds y.plan := lt_of_le_of_ne R1.bounds.2 (by rwa [k1, k2])
  rw [← k1] at h S T
  obtain ⟨⟨o, r2⟩, ep, E⟩ := spec_imp_exists (T.writes r1 y _ rfl R1 fit1 k5 lt g2)
  unfold run.Run.next
  simp only [bind_assoc_eq]
  step as ⟨n1, hn1⟩
  rw [if_neg fun c => by rw [← R1.view.2.2.1, ← R1.fixed.1, ← hn1, c] at lt; exact lt_irrefl _ lt]
  simp only [bind_assoc_eq]
  obtain ⟨j1, j2, j3, j4, j5⟩ := round_keeps g2
  cases o <;> cases e2 <;> simp only [uncurry'] at E
  swap
  · cases halts_pure.1 g
    unfold run.after.Run.round
    simp only [ep, bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on]
    exact (spec_ok _).2 ⟨E.1, U1.1, E.2⟩
  obtain ⟨E1, E2, E3, R2⟩ := E
  obtain ⟨c, g3, g⟩ := halts_bind.1 g
  cases halts_pure.1 g
  refine spec_bind (round_at W F (x := { y with toParty := z }) (j1 ▸ h) (j1 ▸ S) (j1 ▸ T) R2 (by rwa [Party.On, j1, j3, j4, j5])
    (by rwa [j1, j2]) ep (by rw [← bytes_length, E1]; exact E2) g3) fun ⟨o, r3⟩ ⟨m, R3⟩ => ?_
  obtain ⟨t1, t2, t3, -, t5, -⟩ := tail_keeps g3
  rw [show bytes _ = _ from E1] at m R3
  rw [seal_keeps] at R3 ⊢
  cases o <;> simp only [Matches] at m
  simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  have et := R3.tables.1
  have ld : r3.done.val < r3.dropped.val.length := by
    have := congrArg List.length et
    have := R3.waiting.2.1
    have := R3.bounds.2
    have := R3.view.2.2.1
    simp at *; omega
  step as ⟨w, hw⟩
  have c0 : w.len = 0#usize := UScalar.eq_of_val_eq (by
    have := congrArg (·[r3.done.val]?) et
    have lw : r3.done.val < c.2.waiting.length := by have := congrArg List.length et; simp at this; omega
    simpa [ld, lw, ← hw, nats] using this)
  rw [c0]
  unfold run.Run.message_loop
  refine spec_bind (index_loop _ (fun _ s => s = r3.store) (fun s => s = r3.store) _ _ _ le_rfl rfl (by simp) ?_) ?_
  · rintro it it' _ e rfl
    simp [run.Run.message_loop.body, e]
  rintro _ rfl
  step
  refine ⟨m, restage R3 .Sent, ?_, nofun, nofun, fun _ => ?_⟩
  · show c.2.plan.run = true
    rw [t1]; exact j1 ▸ U1.1
  · show c.2.done < rounds c.2.plan ∧ c.2.lists.length = ((places c.2.plan (c.2.done + 1)).map fun p => ownBytes (step c.2.plan p) c.2.me).sum
    rw [t1, t2, t3, t5]
    dsimp only
    rw [j1, j2, j3]
    exact ⟨lt, E3⟩

theorem finish_at (R : Drives r x) (U : Settled x) (reply : Slice U8) :
    run.Run.finish r reply ⦃ o r' => o = .Err .Order ∧ Drives r' x.stop ⦄ := by
  unfold run.Run.finish run.Run.passes
  rw [if_neg (by simp [R.seals.1]), stageNe_eq, bind_tc_ok, if_pos (by simpa [R.view.2.1] using U.2.2.1), bind_tc_ok]
  have l1 := R.store.points.1
  have l2 := R.store.values.1
  refine spec_bind (Pₘ := fun s => s.publics = r.store.publics) ?_ fun s hs => ?_
  · unfold run.Run.finish_loop
    refine span_loop stepsSize _ (fun _ (s : store.Store) => s.publics = r.store.publics ∧ s.points.val.length = x.plan.nodes.val.length ∧
      s.values.val.length = x.plan.nodes.val.length) _ _ _ _ ⟨rfl, l1, l2⟩ ?_ ?_
    · rintro i it it' s - hi e ⟨I1, I2, I3⟩
      have hi : i.val < x.plan.nodes.val.length := by simpa [R.fixed.1] using hi
      simp only [run.Run.finish_loop.body, e, bind_tc_ok]
      step as ⟨_, b1, _, h1⟩
      step as ⟨_, b2, _, h2⟩
      exact .inl ⟨_, rfl, I1, by simp [h1, I2], by simp [h2, I3]⟩
    · rintro it it' s e I
      simp only [run.Run.finish_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I.1⟩
  step with wipe_spec as ⟨v, hv⟩
  unfold run.Run.ends
  simp only [core.result.Result.is_err, bind_tc_ok, if_true]
  obtain ⟨r', e, D⟩ := spec_imp_exists (stop_spec R)
  have : run.Run.stop { r with stage := .Passed, store := s, kept := v } = run.Run.stop r := by
    simp only [run.Run.stop, alloc.vec.Vec.clear, hs, alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, all_zero, bind_tc_ok]
  rw [this, e]
  simpa using D

theorem rounds_of (W : Words64) (r : run.Run) (x : Online) (F : Either k) (h : Running x.plan) (S : Serves X aes k x.plan)
    (T : ServesRounds k x.plan) (R : Drives r x) (U : Settled x) :
    (∀ (reply : Slice U8) a, x.take k (bytes reply.val) = .ok a →
      run.Run.take r k reply ⦃ o r' => Matches Done o a.1 ∧ Drives r' a.2 ∧ Settled a.2 ⦄) ∧
    (∀ a, x.send aes k = .ok a → run.Run.send r k ⦃ o r' => Matches Same o a.1 ∧ Drives r' a.2 ∧ Settled a.2 ⦄) ∧
    run.Run.settle r ⦃ o r' => Matches Done o x.settle.1 ∧ Drives r' x.settle.2 ∧ Settled x.settle.2 ⦄ ∧
    run.Run.stop r ⦃ r' => Drives r' x.stop ∧ Settled x.stop ⦄ ∧
    ∀ reply, run.Run.finish r reply ⦃ o r' => o = .Err .Order ∧ Drives r' x.stop ⦄ := by
  refine ⟨take_at W h S T R U, fun a g => ?_, ?_, spec_mono (stop_spec R) fun _ D => ⟨D, settled_stop U.1⟩, finish_at R U⟩
  · obtain ⟨b, g1, rfl⟩ := halts_map.1 g
    unfold run.Run.send
    rw [if_neg (by simp [R.seals.1])]
    step with message_at W F h S T R U g1 as ⟨o, r1, E⟩
    exact closes_spec E
  · unfold run.Run.settle Online.settle
    step with form_spec W h R U as ⟨o, r1, E⟩
    exact closes_spec E

theorem staysSettled_holds : StaysSettled := by
  intro aes k P
  refine ⟨fun id names x e => ?_, fun x U => ?_⟩
  · unfold Online.start at e
    split at e
    swap
    · cases e
    rename_i c
    dsimp only at e
    generalize hy : Online.masks aes k _ 0 = y at e
    have : Settled y.2 := by rw [← hy, masks_keeps]; exact ⟨c.2.1, nofun, nofun, nofun⟩
    obtain ⟨_ | _, y⟩ := y <;> cases e
    exact this
  · unfold Online.grow
    split
    · rename_i c
      generalize hy : Online.masks aes k _ _ = y
      have : Settled y.2 := by
        rw [← hy, masks_keeps]
        exact ⟨c.2.2.runs.1, U.2.1, U.2.2.1, fun d => nomatch c.1.symm.trans d⟩
      obtain ⟨_ | _, y⟩ := y
      exacts [settled_stop this.1, this]
    · exact settled_stop U.1

end Refine.SeedEngine.Batch.Proof.After
