import Refine.MoulinHelped.Proof.Engine.CheckSpec
import Refine.MoulinHelped.Proof.Key.Whole
open Common MoulinHelped
/-! # Key generation meets its claim -/
noncomputable section
namespace Refine.Helped.Key
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts
variable {G : Setup} (X : Tables)

/-- What follows the steps up to the commit point. -/
def keyRest : Last (PrepResult G) → Run G (Last Unit)
  | .last m => pure (.last m)
  | .done κ => do
    let keep ← pass κ 0; let H ← get
    Helped.late X.K keep (serve keep) (keygenFinish H.l.task H.l.party (H.reply 1).sid 0 0)
theorem keyRun_eq (d : Duty G) : keyRun X.K d = startRun X.K d (keyRest X) := by
  unfold keyRun; congr 1
theorem keyRest_done {H : Here G} {ρ} (ht : H.l.task = .keygen ρ) (κ : PrepResult G) (l : Line) :
    next X ((keyRest X (.done κ)).run H).run l = next X ((Helped.late X.K (keepAt κ H) (serve (keepAt κ H))
      (.send (moveSent H) (after24 H.l.task H.l.party (H.reply 1).sid)) >>= pure).run (passed H)).run l := by
  rw [bind_pure, moveSent, ← keying_eq]
  obtain ⟨⟨⟩⟩ := H
  obtain rfl := ht
  rfl
variable (kem : Dig) (C : engine.Engine → Here G → ℕ → CheckRest G → Prop) (ρ : ℕ) (y : Bytes) (j : Party G)
/-- The states of the code and the programs that wait. -/
def At (s : Whole) : Helped.Stage G (Last Unit) → Prop
  | .waits w => ∃ H : Here G, H.l.party = j ∧ Waiting' X .live s.inner H ∧
      ((∃ k, s.testing = none ∧ EarlyAt X .live kem C ρ y s.inner H k ∧ w = earlyK X H k (H.l.n = 22) (keyRest X)) ∨
        ∃ sid keep k, PastAt X .live ρ y sid keep s H k ∧ w = lateK X H keep k false pure)
  | .confirms w => ∃ (H : Here G) (keep : OutputShares) (key : KeyInfo), Waiting' X .live s.inner H ∧ ChannelIs .live false 0 s.inner.ch H ∧ H.l.n = 31 ∧
      H.l.task = .keygen ρ ∧ s.testing = none ∧ w = lateK X H keep (after28 key) false pure
  | .ended => Over s
variable {X kem C ρ y j} {s : Whole} {H : Here G}
theorem unspent (ht : H.l.task = .keygen ρ) (x) : ¬ H.SpentAt X x := fun u => u.2.1 (by rw [ht]; rfl)
theorem lineAfter_stored (l : Line) : (H.lineAfter l).stored = l.stored := by unfold Here.lineAfter; split_ifs <;> rfl
theorem taken_round {z d} {c : channel.Channel} (T : Takes X .live H z (fun x => ChannelIs .live false 0 c { H with l := H.linkAt X x z.1 }) (.Ok d))
    (st : H.l.start = 0) (hn : 27 ≤ H.l.n) : c.round.val ≠ 23 := by
  unfold Takes at T
  dsimp only at T
  split at T
  · obtain ⟨_, -, -, h⟩ := T
    have : c.round.val + H.l.start = H.l.n + 1 + 1 + 0 := h.round
    omega
  · obtain ⟨_, ⟨⟩, -⟩ := T
/-- A reply that the channel refuses, from round 28 on. -/
theorem refused_late (hc : ChannelIs .live false 0 s.inner.ch H) (w : Waiting' X .live s.inner H) (hn : 27 ≤ H.l.n) (inc : Slice U8) (seed)
    {P : Abort → Prop} (q : ∀ good r, Takes X .live H (unframe (bytes inc.val)) good r → (∃ a, r = .Err a ∧ P a) ∨ s.testing = none ∧ P .OutOfTurn ∧ ∃ d, r = .Ok d) :
    moulin_helped.keygen.KeyGen.round (X := X.ext) s inc seed ⦃ r => (∃ a, r.1 = .Err a ∧ P a) ∧ Over r.2 ⦄ := by
  have rd := hc.round; have := w.start; have cv := commit_val
  have L := hc.take_spec w.flies w.waits (by omega) inc
  obtain ⟨⟨r, c⟩, e, T, cl, r0, -⟩ := spec_imp_exists L
  have ne : c.round.val ≠ 23 := by
    obtain ⟨a, rfl, -⟩ | ⟨-, -, d, rfl⟩ := q _ _ T
    · rw [show c.round = _ from r0 ⟨a, rfl⟩]; omega
    · exact taken_round T w.start hn
  obtain ⟨s, ts⟩ := s
  unfold moulin_helped.keygen.KeyGen.round
  rcases ts with _ | ⟨x, tt⟩ <;> simp only [core.option.Option.take, Std.uncurry_apply_pair]
  · rw [if_neg (by scalar_tac), e]
    obtain ⟨a, rfl, p⟩ | ⟨-, p, d, rfl⟩ := q _ _ T <;> simp only [Std.uncurry_apply_pair, try_ok, try_err, try_back, bind_tc_ok] <;>
      exact (spec_ok _).2 ⟨⟨_, rfl, p⟩, rfl, cl, fun u => absurd u ne⟩
  · rw [e]
    obtain ⟨a, rfl, p⟩ | ⟨⟨⟩, -⟩ := q _ _ T
    simp only [Std.uncurry_apply_pair, try_err, try_back, bind_tc_ok]
    exact (spec_ok _).2 ⟨⟨_, rfl, p⟩, rfl, cl, fun u => absurd u ne⟩
/-- The same before round 28. -/
theorem refused {e} (ht : s.testing = none) (hc : ChannelIs .live e 0 s.inner.ch H) (w : Waiting' X .live s.inner H) (hn : H.l.n ≤ 26)
    (sp : s.inner.ch.round.val = 23 → Spare s.inner) (h0 : H.l.n = 0 → H.l.attempts = 0 ∧ TaskIs s.inner.task H.l.task H.l.parts)
    (inc : Slice U8) (seed) {h u} (q : H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 = .error (h, u)) (l : Line) :
    moulin_helped.keygen.KeyGen.round (X := X.ext) s inc seed ⦃ r =>
      (∃ a, r.1 = .Err a ∧ Names a h (u.elim l fun z => { l with left := some (some z) })) ∧ Over r.2 ⦄ := by
  have rd := hc.round; have := w.start
  refine before_spec hc.group.sound.wide ht (by omega) sp inc seed fun p _ => spec_mono (round_refused (s := { s.inner with more := p }) inc seed
    (P := fun a => Names a h (u.elim l fun z => { l with left := some (some z) })) (spec_mono (land_spec (s := { s.inner with more := p }) hc (w.more p) h0 inc) fun z ⟨c, e, cl, T⟩ => ?_)) ?_
  · simp only [Takes, q] at T
    obtain ⟨a, a1, a2⟩ := T
    refine ⟨⟨a, a1, a2 l⟩, e ▸ cl.1, fun v => cl.2 ⟨a, a1⟩ (fun v => (sp v).more p) (by rwa [e] at v)⟩
  · rintro ⟨_, kg⟩ ⟨⟨a, rfl, p⟩, v⟩ m
    exact ⟨⟨a, rfl, p⟩, rfl, v.more m⟩
theorem stored_elim (u : Option Bytes) (l : Line) : (u.elim l fun z => { l with left := some (some z) }).stored = l.stored := by cases u <;> rfl
theorem source_given {seed : Array U8 64#usize} {l : Line} (g : Given (some kem) 3 [seed] l) :
    l.host.seed = kem ∧ l.host.source X = X.gOf "source" [bytes seed.val, [], le 8 3] :=
  ⟨g.2.2.1 _ rfl, by rw [Host.source, g.2.2.2.1, g.2.2.2.2 0 (by simp), ofFn_fixed _ _ (by simp)]; rfl⟩
abbrev Keeps' (X : Tables) (ρ : ℕ) (y : Bytes) (j : Party G) (s : committee.Share) (x : Stored) : Prop := ShareIs X s j ⟨0, 0, ρ, x.rho, x.T⟩ y x
/-- The step past the commit point, where the steps go on as f in H. -/
theorem late_steps {sid keep f r} {l : Line} (h : PastTurn X .live ρ y sid keep H f r) (hj : H.l.party = j) (ht : H.l.task = .keygen ρ)
    (hl : l.stored = none) : Steps (At X kem C ρ y j) (Keeps' X ρ y j) (fun _ _ _ _ => False)
      (next X ((Helped.late X.K keep (serve keep) f >>= pure).run H).run l) r := by
  cases f with
  | fail => exact ⟨_, h.1, names_fault _ _, h.2, hl⟩
  | send S k =>
    obtain ⟨st, v, q1, q2, q3, q4, q5⟩ := h
    rw [late_send]
    simp only [if_neg q3, Steps, hl, Here.message_getD]
    exact ⟨v, q1, q2, H.sending (S.body keep) S.echo S.lists S.spread S.step, hj, q5, .inr ⟨sid, keep, k, q4, by
      revert st; cases S.step <;> first | exact fun _ => rfl | exact False.elim⟩⟩
  | done => exact h.elim
  | ask z k =>
    cases z with
    | store key share =>
      obtain ⟨a, b, x, v, q1, -, q2, q3, q4, q5, q6, q7, n⟩ := h
      rw [late_ask X H l keep _ _ _ (serve_store X ..), a, late_send]
      simp only [if_neg q4, Steps, Here.message_getD]
      refine ⟨x, v, q1, q3, ?_, _, keep, key, q6, q5, n, ht, q7, rfl⟩
      have := q2 rfl
      rw [hj, b, ht] at this
      exact this
    | _ => exact h.elim
theorem rounds (hw : System.Platform.numBits = 64) (hK : Sized X.K) (K : Checks X .live C) : letI := X.ext
    Rounds X kem (At X kem C ρ y j) (Keeps' X ρ y j) (fun _ _ _ _ => False) moulin_helped.keygen.KeyGen.round where
  waits s w inc seed l h g := by
    obtain ⟨H, hj, W, ⟨k, ht, h, rfl⟩ | ⟨sid, keep, k, h, rfl⟩⟩ := h
    · rw [earlyK_reply X H l _ _ _ (W.back rfl) _ _ fun n x => first_ct X hK h.ch.group.sound n h.attempts]
      split
      · exact spec_mono (refused ht h.ch W (h.le.trans (by omega)) h.spare (fun _ => ⟨h.attempts, h.taskIs⟩) inc seed ‹_› l) fun r ⟨⟨a, a1, a2⟩, q⟩ => ⟨a, a1, a2, q, (stored_elim ..).trans g.2.1⟩
      rename_i x hx
      rw [if_neg (unspent h.task x)]
      refine spec_mono (whole_early K ht h W inc seed (x := x) hx l.host fun _ => source_given g) fun r ⟨q, t1⟩ => ?_
      obtain ⟨-, e2, -⟩ := after_link (X := X) (H := H) l.host x (unframe (bytes inc.val)).1
      have hl := (lineAfter_stored (H := H) l).trans g.2.1
      generalize k _ _ = f at q ⊢
      generalize H.afterAt X l.host x _ = H' at q e2 ⊢
      cases f with
      | fail => exact ⟨_, q.1, names_fault _ _, ⟨t1, q.2⟩, hl⟩
      | send S k' =>
        obtain ⟨st, v, q1, q2, q3, q4, q5⟩ := q
        rw [early_send]
        simp only [if_neg (show ¬ (H'.sending _ _ _ _ _).IsLast from q3), Steps, hl, Here.message_getD]
        exact ⟨v, q1, q2, H'.sent' S, e2.trans hj, q5, .inl ⟨k', t1, q4, congrArg (earlyK X (H'.sent' S) k' · (keyRest X))
          (by show _ = decide (H'.l.n = 22); rw [st]; by_cases c : H'.l.n = 22 <;> simp [c])⟩⟩
      | done κ =>
        rw [early_done, keyRest_done X q.1]
        obtain ⟨a, -, v, q1, q2, q3, q4, q5⟩ := q
        exact late_steps (f := .send (moveSent H') _) ⟨trivial, v, q1, q2, q3, .inl ⟨t1, q4⟩, q5⟩ (e2.trans hj) a hl
      | ask z => exact z.elim
    · obtain ⟨hc, tk, n1, n2⟩ := h.facts
      rw [lateK_reply X H l _ _ _ _ (W.back rfl) _ _ (by omega)]
      have rd := hc.round; have := W.start
      split
      · rename_i e u hx
        refine spec_mono (P₀ := fun r => (∃ a, r.1 = .Err a ∧ Names a e (u.elim l fun z => { l with left := some (some z) })) ∧ Over r.2) ?_
          fun r ⟨⟨a, a1, a2⟩, q⟩ => ⟨a, a1, a2, q, (stored_elim ..).trans g.2.1⟩
        obtain ⟨ht, h⟩ | ⟨_, _, _, _, _, _, -, _, _, -⟩ := h
        · exact refused ht hc W (by rcases h.stage with q | q | q | q <;> have := q.1 <;> omega) (fun _ => by omega) (fun _ => by omega) inc seed hx l
        · exact refused_late hc W (by omega) inc seed fun _ _ T => by simp only [Takes, hx] at T; exact .inl (T.imp fun a q => ⟨q.1, q.2 l⟩)
      rename_i x hx
      rw [if_neg (unspent tk x), late_answered]
      obtain ⟨e1, e2, -⟩ := after_link (X := X) (H := H) l.host x (unframe (bytes inc.val)).1
      have hl := (lineAfter_stored (H := H) l).trans g.2.1
      obtain ⟨ht, h⟩ | h := h
      · exact spec_mono (whole_late ht h W inc seed (x := x) hx l.host ((if_neg fun u => nomatch u.1).mpr rfl)) fun r q =>
          late_steps q (e2.trans hj) (e1.trans tk) hl
      · have sp : H.spread = false := by obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, a, -⟩ := h; exact a
        rw [show (H.landingAt X x _).lst = (H.landingAt X x _).r.list from if_neg (by simp [sp])]
        exact spec_mono (whole_test (sid := sid) h W inc seed (x := x) hx l.host) fun r q => late_steps q (e2.trans hj) (e1.trans tk) hl
  ended s inc seed h := by
    by_cases lt : s.inner.ch.round.val < 28
    · refine before_spec hw h.1 lt h.2.2 inc seed fun p _ => spec_mono (round_refused (s := { s.inner with more := p }) (P := (· = .OutOfTurn)) inc seed
        (spec_mono (land_ended (h.2.more p) inc) fun _ q => ⟨⟨_, q.1, rfl⟩, q.2⟩)) ?_
      rintro ⟨_, kg⟩ ⟨⟨_, rfl, rfl⟩, v⟩ m
      exact ⟨rfl, rfl, v.more m⟩
    · have cv := commit_val
      obtain ⟨s, _⟩ := s
      obtain ⟨rfl, h⟩ : _ = none ∧ Ended s := h
      unfold moulin_helped.keygen.KeyGen.round
      simp only [core.option.Option.take, Std.uncurry_apply_pair]
      rw [if_neg (by scalar_tac)]
      refine spec_bind (h.1.take_spec inc) ?_
      rintro ⟨_, c⟩ ⟨rfl, rfl⟩
      simp only [Std.uncurry_apply_pair, try_err, try_back, bind_tc_ok]
      exact (spec_ok _).2 ⟨rfl, rfl, h.1, fun u => absurd (show s.ch.round.val < 28 from u ▸ by omega) lt⟩
  stored s w inc seed l h g := by
    obtain ⟨H, keep, key, W, hc, n, ht, t0, rfl⟩ := h
    rw [lateK_reply X H l _ _ _ _ (W.back rfl) _ _ (by omega)]
    cases hx : H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 with
    | error e => exact spec_mono (refused_late hc W (by omega) inc seed fun _ _ T => by
        simp only [Takes, hx] at T; exact .inl (T.imp fun a q => ⟨q.1, q.2 l⟩)) fun r ⟨a, q⟩ => ⟨q, a⟩
    | ok x =>
      simp only [if_neg (unspent ht x)]
      exact spec_mono (refused_late (P := (· = .OutOfTurn)) hc W (by omega) inc seed fun _ _ T => by
        simp only [Takes, hx] at T; exact .inr ⟨t0, rfl, T.imp fun _ q => q.1⟩) fun r ⟨⟨a, a1, a2⟩, q⟩ => ⟨q, a2 ▸ a1⟩
theorem confirming : letI := X.ext; Confirming X kem (At X kem C ρ y j) moulin_helped.keygen.KeyGen.confirm where
  due s w inc l h g := by
    obtain ⟨H, keep, key, W, hc, n, ht, -, rfl⟩ := h
    have rd := hc.round; have cv := commit_val
    rw [W.start, n] at rd
    rw [lateK_reply X H l _ _ _ _ (W.back rfl) _ _ (by omega)]
    unfold moulin_helped.keygen.KeyGen.confirm
    step as ⟨i, ei⟩
    rw [require_eq, bind_tc_ok, if_pos (by scalar_tac), try_ok, bind_tc_ok]
    refine spec_bind (hc.take_spec W.flies W.waits (by omega) inc) ?_
    rintro ⟨r, c⟩ ⟨T, -⟩
    cases hx : H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 with
    | error e =>
      simp only [Takes, hx] at T
      obtain ⟨a, rfl, a2⟩ := T
      simp only [Std.uncurry_apply_pair, try_err, try_back, bind_tc_ok]
      exact (spec_ok _).2 ⟨a, rfl, a2 l, (stored_elim ..).trans g.2.1⟩
    | ok x =>
      simp only [Takes, hx] at T
      obtain ⟨d, rfl, -⟩ := T
      simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok, if_neg (unspent ht x)]
      exact (spec_ok _).2 ⟨rfl, (lineAfter_stored l).trans g.2.1, rfl⟩
  early s w inc h := by
    have cv := commit_val
    unfold moulin_helped.keygen.KeyGen.confirm
    step as ⟨i, ei⟩
    rw [require_eq, bind_tc_ok]
    by_cases r : s.inner.ch.round = i
    · rcases h with ⟨H, -, W, ⟨k, -, h, -⟩ | ⟨sid, keep, k, h, -⟩⟩ | h
      · have rd := h.ch.round; have := h.le
        rw [W.start, r] at rd; omega
      · have rd := h.facts.1.round; have := h.facts.2.2.2
        rw [W.start, r] at rd; omega
      · rw [if_pos (decide_eq_true r), try_ok, bind_tc_ok]
        refine spec_bind (h.2.1.take_spec inc) ?_
        rintro ⟨_, c⟩ ⟨rfl, -⟩
        simp only [Std.uncurry_apply_pair, try_err, try_back, bind_tc_ok]; exact (spec_ok _).2 rfl
    · rw [if_neg (by simpa using r), try_err]; simp only [bind_tc_ok, try_back]; exact (spec_ok _).2 rfl
theorem task_eq (v : alloc.vec.Vec U8) (t : Slice U8) : alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global core.cmp.PartialEqU8 v t ⦃ b =>
    b = true ↔ bytes v.val = bytes t.val ⦄ := by
  unfold alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq
  split
  · rw [core.cmp.listEq_lawful _ fun _ _ => rfl]; simp [bytes_injective.eq_iff]
  · simp only [spec_ok, Bool.false_eq_true, false_iff, bytes_injective.eq_iff]; intro e; simp_all
theorem begun_sized {g d o parts} (h : GreetingIs g kem (begun X d o j (.keygen ρ : MoulinHelped.Task G) parts)) : (begun X d o j (.keygen ρ : MoulinHelped.Task G) parts).Sized X := by
  intro f hf _ _
  have e : (begun X d o j (.keygen ρ : MoulinHelped.Task G) parts).l.fields = [.nonces, .ciphertexts (Task.keygen ρ : MoulinHelped.Task G).partyList (Task.keygen ρ : MoulinHelped.Task G).partyList] := rfl
  rw [e] at hf
  rcases List.mem_pair.1 hf with rfl | rfl
  · simp [Here.entryAt, begun, setupAt, Here.sending, Here.staged, Stream.read, routeOf, shapeSize, entryShape]
  · show (List.flatMap _ _).length = _ * 1568
    rw [List.length_flatMap]
    exact (congrArg List.sum (List.map_congr_left (g := fun _ => 1568) h.sized)).trans (by
      rw [List.map_const', List.sum_replicate, smul_eq_mul]; exact congrArg (· * 1568) (if_pos rfl).symm)
theorem ours_eq (c : committee.Committee) : moulin_helped.committee.ours c ⦃ b => b = true ↔ Ours c ⦄ := by
  unfold moulin_helped.committee.ours
  rw [form_eq, bind_tc_ok]
  exact spec_mono (task_eq _ _) fun b e => e.trans (by rw [Ours, show bytes moulin_helped.committee.VERSION.val = text "moulin-h-1" by
    unfold moulin_helped.committee.VERSION; rfl])
theorem start_of {c kem task seeds} (hc : Ours c) {P} (h : keygen.KeyGen.start (X := X.ext) c kem task seeds ⦃ r => match r with
    | .Ok z => P (.Ok (⟨z.1, none⟩, z.2)) | .Err a => P (.Err a) ⦄) : moulin_helped.keygen.KeyGen.start (X := X.ext) c kem task seeds ⦃ P ⦄ := by
  unfold moulin_helped.keygen.KeyGen.start
  refine spec_bind (ours_eq c) fun b hb => ?_
  rw [require_eq, bind_tc_ok, if_pos (hb.2 hc), try_ok, bind_tc_ok]
  refine spec_bind h ?_
  rintro (⟨a, b⟩ | a) u <;> simp only [try_ok, try_err, try_back, bind_tc_ok, Std.uncurry_apply_pair] <;> exact (spec_ok _).2 u
/-- Key generation takes the steps of the model on every input. -/
theorem keygen_claim (hw : System.Platform.numBits = 64) (L : Laid G) (hK : Sized X.K) : KeyGenClaim X G := by
  intro c ρ y kem hc
  obtain ⟨C, K⟩ := checks (G := G) X .live
  have pre : ∀ (task : Slice U8) seeds {post}, (∀ tk, TaskIs tk (.keygen ρ : MoulinHelped.Task G) (taskParts X y [] [] (.keygen ρ : MoulinHelped.Task G)) →
      if bytes task.val = encode (taskParts X y [] [] (.keygen ρ : MoulinHelped.Task G)) then
        pairs.Greeting.start (X := X.ext) tk c c false kem (alloc.vec.Vec.new U8) seeds ⦃ r => match r with
          | .Ok z => keygen.KeyGen.new (X := X.ext) c z.1 z.2.1 z.2.2 ⦃ p => post (.Ok p) ⦄
          | .Err a => post (.Err a) ⦄ else post (.Err .Task)) → keygen.KeyGen.start (X := X.ext) c kem task seeds ⦃ post ⦄ := by
    intro task seeds post h
    unfold keygen.KeyGen.start
    refine spec_bind (keygen_spec X hw L hc) fun tk htk => spec_bind (task_write htk) fun v hv => spec_bind (task_eq v task) fun b hb => ?_
    rw [require_eq, bind_tc_ok, hv] at *
    have := h tk htk
    split_ifs at this with q
    · rw [if_pos (hb.2 q.symm), try_ok, bind_tc_ok]
      simp only [empty_eq, bind_tc_ok]
      step as ⟨a, ha⟩; step as ⟨a1, ha1⟩
      have es : Array.make 2#usize [a, a1] = seeds := by
        obtain ⟨p, q, e⟩ := List.length_eq_two.1 (show seeds.val.length = 2 by simp)
        refine Aeneas.Std.Array.ext _ _ ?_
        show [a, a1] = seeds.val
        simp only [ha, ha1, e]; rfl
      rw [es]
      refine spec_bind this ?_
      rintro (⟨ch, g, m⟩ | a) u
      · simp only [bind_tc_ok, try_ok, Std.uncurry_apply_pair]; exact spec_bind u fun p v => (spec_ok _).2 v
      · simp only [bind_tc_ok, try_err, try_back]; exact (spec_ok _).2 u
    · rw [if_neg fun u => q (hb.1 u).symm, try_err]; simp only [bind_tc_ok, try_back]; exact (spec_ok _).2 this
  refine ⟨fun j hj hk => ⟨At X (_root_.Rust.fixed 64 kem.val) C ρ y j, fun task seeds l e g => start_of hc.2.2.2.1.2.2.2.1
    (pre task seeds fun tk htk => ?_), rounds hw hK K, confirming⟩, fun task seeds h => start_of hc.2.2.2.1.2.2.2.1 (pre task seeds fun tk htk => ?_)⟩
  · have hs : j ∈ partyList (.keygen ρ : MoulinHelped.Task G) := mem_partiesOf.2 (.inl hj)
    rw [if_pos e, opening, keyRun_eq, start_eq X _ _ htk.group.sound hs]
    refine spec_mono (greeting_start X L hK htk rfl (d := { hostKey := keyIn y }) (registered_make hc) false kem _ seeds hj hk (.inl ⟨rfl, fun _ => rfl⟩) g) fun r q => ?_
    by_cases ok : ∀ i ∈ greeted (.keygen ρ : MoulinHelped.Task G) j, X.K.key (keyIn y i)
    · obtain ⟨ch, gr, m, rfl, q1, q2, q3⟩ := (if_pos ok).mp q
      rw [if_pos ok]
      exact spec_mono (new_spec (role := .live) (C := C) hw L hc rfl rfl ⟨rfl, rfl, rfl, rfl⟩ nofun q1 q3 (fun _ => begun_sized q2)
        (fun _ => ⟨q2, fun _ => rfl⟩) ⟨rfl, rfl, rfl⟩) fun ⟨s, v⟩ ⟨u1, u2, u3⟩ => ⟨_, v, rfl, u1, begun X _ l.host j _ _, rfl, u3, .inl ⟨_, rfl, u2, rfl⟩⟩
    · obtain rfl : r = _ := (if_neg ok).mp q
      rw [if_neg ok]; exact ⟨_, rfl, rfl⟩
  · split_ifs with e
    · refine spec_mono (greeting_refuses X L hK htk (registered_make hc) false kem _ seeds (h.resolve_left (not_not.2 e))) ?_
      rintro _ rfl; rfl
    · rfl
end Refine.Helped.Key
