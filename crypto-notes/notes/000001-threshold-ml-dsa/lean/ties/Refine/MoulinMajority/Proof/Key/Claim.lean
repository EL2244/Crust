import Refine.MoulinMajority.Proof.Engine.CheckSpec
import Refine.MoulinMajority.Proof.Key.TurnLate
open Common MoulinMajority
/-! # Key generation meets its claim -/
noncomputable section
namespace Refine.Moulin.Key
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Moulin.Circ Refine.Moulin.Pts
variable {G : Setup} (X : Tables)

/-- What follows the steps up to the commit point. -/
def keyRest : Last (PrepResult G) → Run G (Last Unit)
  | .last m => pure (.last m)
  | .done κ => do
    let keep ← pass κ 0; let H ← get
    Moulin.late X.K keep (serve keep) (keygenFinish H.l.task H.l.party (H.reply 1).sid 0 0)
theorem keyRun_eq (d : Duty G) : keyRun X.K d = startRun X.K d (keyRest X) := by
  unfold keyRun; congr 1
theorem keyRest_done {H : Here G} {ρ} (ht : H.l.task = .keygen ρ) (κ : PrepResult G) (l : Line) :
    next X ((keyRest X (.done κ)).run H).run l = next X ((Moulin.late X.K (keepAt κ H) (serve (keepAt κ H))
      (.send (moveSent H) (after24 H.l.task H.l.party (H.reply 1).sid)) >>= pure).run (passed H)).run l := by
  rw [bind_pure, moveSent, ← keying_eq]
  obtain ⟨⟨⟩⟩ := H
  obtain rfl := ht
  rfl
variable (kem : Dig) (C : engine.Engine → Here G → ℕ → CheckRest G → Prop) (ρ : ℕ) (y : Bytes) (j : Party G)
/-- The states of the code and the programs that wait. -/
def At (s : keygen.KeyGen) : Moulin.Stage G (Last Unit) → Prop
  | .waits w => ∃ H : Here G, H.l.party = j ∧ Waiting' X .live s H ∧
      ((∃ k, EarlyAt X .live kem C ρ y s H k ∧ w = earlyK X H k (H.l.n = 22) (keyRest X)) ∨
        ∃ sid keep k, LateAt X .live ρ y sid keep s H k ∧ w = lateK X H keep k false pure)
  | .confirms w => ∃ (H : Here G) (keep : OutputShares) (key : KeyInfo), Waiting' X .live s H ∧ ChannelIs .live false 0 s.ch H ∧ H.l.n = 27 ∧ H.l.task = .keygen ρ ∧
      w = lateK X H keep (after28 key) false pure
  | .ended => Ended s
variable {X kem C ρ y j} {s : keygen.KeyGen} {H : Here G}
theorem unspent (ht : H.l.task = .keygen ρ) (x) : ¬ H.SpentAt X x := fun u => u.2.1 (by rw [ht]; rfl)
theorem lineAfter_stored (l : Line) : (H.lineAfter l).stored = l.stored := by unfold Here.lineAfter; split_ifs <;> rfl
/-- A reply that the channel refuses. -/
theorem refused {e} (hc : ChannelIs .live e 0 s.ch H) (w : Waiting' X .live s H) (h0 : H.l.n = 0 → H.l.attempts = 0 ∧ TaskIs s.task H.l.task H.l.parts)
    (inc : Slice U8) (seed) {h u} (q : H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 = .error (h, u)) (l : Line) :
    keygen.KeyGen.round (X := X.ext) s inc seed ⦃ r => (∃ a, r.1 = .Err a ∧ Names a h (u.elim l fun z => { l with left := some (some z) })) ∧ Ended r.2 ⦄ :=
  round_refused inc seed (spec_mono (land_spec hc w h0 inc) fun z ⟨c, e, cl, T⟩ => by
    simp only [Takes, q] at T
    obtain ⟨a, a1, a2⟩ := T
    exact ⟨⟨a, a1, a2 l⟩, e ▸ cl⟩)
theorem stored_elim (u : Option Bytes) (l : Line) : (u.elim l fun z => { l with left := some (some z) }).stored = l.stored := by cases u <;> rfl
theorem source_given {seed : Array U8 64#usize} {l : Line} (g : Given (some kem) 3 [seed] l) :
    l.host.seed = kem ∧ l.host.source X = X.gOf "source" [bytes seed.val, [], le 8 3] :=
  ⟨g.2.2.1 _ rfl, by rw [Host.source, g.2.2.2.1, g.2.2.2.2 0 (by simp), ofFn_fixed _ _ (by simp)]; rfl⟩
abbrev Keeps' (X : Tables) (ρ : ℕ) (y : Bytes) (j : Party G) (s : committee.Share) (x : Stored) : Prop := ShareIs X s j ⟨0, 0, ρ, x.rho, x.T⟩ y x
/-- The step past the commit point, where the steps go on as f in H. -/
theorem late_steps {sid keep f r} {l : Line} (h : LateTurn X .live ρ y sid keep H f r) (hj : H.l.party = j) (ht : H.l.task = .keygen ρ)
    (hn : ∀ z k, f = .ask z k → H.l.n = 27) (hl : l.stored = none) : Steps (At X kem C ρ y j) (Keeps' X ρ y j) (fun _ _ _ _ => False)
      (next X ((Moulin.late X.K keep (serve keep) f >>= pure).run H).run l) r := by
  cases f with
  | fail => exact ⟨_, h.1, names_fault _ _, h.2, hl⟩
  | send S k =>
    obtain ⟨st, v, q1, q2, q3, q4, q5⟩ := h
    rw [late_send]
    simp only [if_neg q3, Steps, hl, Here.message_getD]
    exact ⟨v, q1, q2, H.sending (S.body keep) S.echo S.lists S.spread S.step, hj, q5, .inr ⟨sid, keep, k, q4, by rw [st]⟩⟩
  | done => exact h.elim
  | ask z k =>
    have n := hn _ _ rfl
    cases z with
    | store key share =>
      obtain ⟨a, b, x, v, q1, q2, q3, q4, q5, q6⟩ := h
      rw [late_ask X H l keep _ _ _ (serve_store X ..), a, late_send]
      simp only [if_neg q4, Steps, Here.message_getD]
      refine ⟨x, v, q1, q3, ?_, _, keep, key, q6, q5, n, ht, rfl⟩
      have := q2.2 rfl
      rw [hj, b, ht] at this
      exact this
    | _ => exact h.elim
theorem rounds (hK : Sized X.K) (K : Checks X .live C) : letI := X.ext
    Rounds X kem (At X kem C ρ y j) (Keeps' X ρ y j) (fun _ _ _ _ => False) keygen.KeyGen.round where
  waits s w inc seed l h g := by
    obtain ⟨H, hj, W, ⟨k, h, rfl⟩ | ⟨sid, keep, k, h, rfl⟩⟩ := h
    · rw [earlyK_reply X H l _ _ _ (W.back rfl) _ _ fun n x => first_ct X hK h.ch.group.sound n h.attempts]
      split
      · exact spec_mono (refused h.ch W (fun _ => ⟨h.attempts, h.taskIs⟩) inc seed ‹_› l) fun r ⟨⟨a, a1, a2⟩, q⟩ => ⟨a, a1, a2, q, (stored_elim ..).trans g.2.1⟩
      rename_i x hx
      rw [if_neg (unspent h.task x)]
      refine spec_mono (early_turn K h W inc seed (x := x) hx l.host fun _ => source_given g) fun r q => ?_
      obtain ⟨-, e2, -⟩ := after_link (X := X) (H := H) l.host x (unframe (bytes inc.val)).1
      have hl := (lineAfter_stored (H := H) l).trans g.2.1
      generalize k _ _ = f at q ⊢
      generalize H.afterAt X l.host x _ = H' at q e2 ⊢
      cases f with
      | fail => exact ⟨_, q.1, names_fault _ _, q.2, hl⟩
      | send S k' =>
        obtain ⟨st, v, q1, q2, q3, q4, q5⟩ := q
        rw [early_send]
        simp only [if_neg (show ¬ (H'.sending _ _ _ _ _).IsLast from q3), Steps, hl, Here.message_getD]
        exact ⟨v, q1, q2, H'.sent' S, e2.trans hj, q5, .inl ⟨k', q4, congrArg (earlyK X (H'.sent' S) k' · (keyRest X))
          (by show _ = decide (H'.l.n = 22); rw [st]; by_cases c : H'.l.n = 22 <;> simp [c])⟩⟩
      | done κ =>
        rw [early_done, keyRest_done X q.1]
        exact late_steps (f := .send (moveSent H') _) ⟨rfl, q.2.2⟩ (e2.trans hj) q.1 nofun hl
      | ask z => exact z.elim
    · rw [lateK_reply X H l _ _ _ _ (W.back rfl) _ _ h.past]
      split
      · exact spec_mono (refused h.ch W (fun n => absurd n h.past) inc seed ‹_› l) fun r ⟨⟨a, a1, a2⟩, q⟩ => ⟨a, a1, a2, q, (stored_elim ..).trans g.2.1⟩
      rename_i x hx
      rw [if_neg (unspent h.task x), late_answered]
      obtain ⟨e1, e2, e3, -⟩ := after_link (X := X) (H := H) l.host x (unframe (bytes inc.val)).1
      refine spec_mono (late_turn h W inc seed (x := x) hx l.host ((if_neg fun u => nomatch u.1).mpr rfl)) fun r q =>
        late_steps q (e2.trans hj) (e1.trans h.task) (fun z k' u => ?_) ((lineAfter_stored l).trans g.2.1)
      rcases h.stage with ⟨_, _, _, rfl⟩ | ⟨_, _, _, d, _, rfl⟩ | ⟨_, _, d, ω, _, _, rfl, _⟩ | ⟨n, _⟩
      · cases u
      · unfold after25 at u; generalize fit G.point H.l.task.parties H.l.task.f (H.landingAt X x _).lst = c at u; cases c <;> cases u
      · unfold after26 at u; generalize fit G.point H.l.task.parties H.l.task.f (H.landingAt X x _).lst = c at u; cases c <;> cases u
      · omega
  ended s inc seed h := spec_mono (round_refused (P := (· = .OutOfTurn)) inc seed (spec_mono (land_ended h inc) fun _ q => ⟨⟨_, q.1, rfl⟩, q.2⟩))
    fun r ⟨⟨a, a1, a2⟩, q⟩ => ⟨a2 ▸ a1, q⟩
  stored s w inc seed l h g := by
    obtain ⟨H, keep, key, W, hc, n, ht, rfl⟩ := h
    rw [lateK_reply X H l _ _ _ _ (W.back rfl) _ _ (by omega)]
    cases hx : H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 with
    | error e => exact spec_mono (refused hc W (fun _ => by omega) inc seed hx l) fun r ⟨a, q⟩ => ⟨q, a⟩
    | ok x =>
      simp only [if_neg (unspent ht x)]
      exact spec_mono (stored_turn hc W n nofun inc seed (x := x) hx) fun r q => ⟨q.2, q.1⟩
theorem confirming : letI := X.ext; Confirming X kem (At X kem C ρ y j) keygen.KeyGen.confirm where
  due s w inc l h g := by
    obtain ⟨H, keep, key, W, hc, n, ht, rfl⟩ := h
    have rd := hc.round
    rw [W.start, n] at rd
    rw [lateK_reply X H l _ _ _ _ (W.back rfl) _ _ (by omega)]
    unfold keygen.KeyGen.confirm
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
    unfold keygen.KeyGen.confirm
    rw [require_eq, bind_tc_ok]
    by_cases r : s.ch.round = 28#usize
    · rcases h with ⟨H, -, W, ⟨k, h, -⟩ | ⟨sid, keep, k, h, -⟩⟩ | h
      · have rd := h.ch.round
        have : H.l.n ≤ 22 := by
          cases h.stage with
          | «show» _ _ _ _ _ _ P => have := P.counts; omega
          | _ => omega
        rw [W.start, r] at rd; simp at rd; omega
      · have rd := h.ch.round
        have : H.l.n ≤ 26 := by rcases h.stage with q | q | q | q <;> have := q.1 <;> omega
        rw [W.start, r] at rd; simp at rd; omega
      · rw [if_pos (decide_eq_true r), try_ok, bind_tc_ok]
        refine spec_bind (Closed.take_spec h inc) ?_
        rintro ⟨_, c⟩ ⟨rfl, -⟩
        simp only [Std.uncurry_apply_pair, try_err, try_back, bind_tc_ok]; exact (spec_ok _).2 rfl
    · rw [if_neg (by simpa using r), try_err]; simp only [bind_tc_ok, try_back]; exact (spec_ok _).2 rfl
theorem task_eq (v : alloc.vec.Vec U8) (t : Slice U8) : alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global core.cmp.PartialEqU8 v t ⦃ b =>
    b = true ↔ bytes v.val = bytes t.val ⦄ := by
  unfold alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq
  split
  · rw [core.cmp.listEq_lawful _ fun _ _ => rfl]; simp [bytes_injective.eq_iff]
  · simp only [spec_ok, Bool.false_eq_true, false_iff, bytes_injective.eq_iff]; intro e; simp_all
theorem begun_sized {g d o parts} (h : GreetingIs g kem (begun X d o j (.keygen ρ : MoulinMajority.Task G) parts)) : (begun X d o j (.keygen ρ : MoulinMajority.Task G) parts).Sized X := by
  intro f hf _ _
  have e : (begun X d o j (.keygen ρ : MoulinMajority.Task G) parts).l.fields = [.nonces, .ciphertexts (Task.keygen ρ : MoulinMajority.Task G).partyList (Task.keygen ρ : MoulinMajority.Task G).partyList] := rfl
  rw [e] at hf
  rcases List.mem_pair.1 hf with rfl | rfl
  · simp [Here.entryAt, begun, setupAt, Here.sending, Here.staged, Stream.read, routeOf, shapeSize, entryShape]
  · show (List.flatMap _ _).length = _ * 1568
    rw [List.length_flatMap]
    exact (congrArg List.sum (List.map_congr_left (g := fun _ => 1568) h.sized)).trans (by
      rw [List.map_const', List.sum_replicate, smul_eq_mul]; exact congrArg (· * 1568) (if_pos rfl).symm)
/-- Key generation takes the steps of the model on every input. -/
theorem keygen_claim (hw : System.Platform.numBits = 64) (L : Laid G) (hK : Sized X.K) : KeyGenClaim X G := by
  intro c ρ y kem hc
  obtain ⟨C, K⟩ := checks (G := G) X .live
  have pre : ∀ (task : Slice U8) seeds {post}, (∀ tk, TaskIs tk (.keygen ρ : MoulinMajority.Task G) (taskParts X y [] [] (.keygen ρ : MoulinMajority.Task G)) →
      if bytes task.val = encode (taskParts X y [] [] (.keygen ρ : MoulinMajority.Task G)) then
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
  refine ⟨fun j hj hk => ⟨At X (_root_.Rust.fixed 64 kem.val) C ρ y j, fun task seeds l e g => pre task seeds fun tk htk => ?_, rounds hK K, confirming⟩,
    fun task seeds h => pre task seeds fun tk htk => ?_⟩
  · have hs : j ∈ partyList (.keygen ρ : MoulinMajority.Task G) := mem_partiesOf.2 (.inl hj)
    rw [if_pos e, opening, keyRun_eq, start_eq X _ _ htk.group.sound hs]
    refine spec_mono (greeting_start X L hK htk rfl (d := { hostKey := keyIn y }) (registered_make hc) false kem _ seeds hj hk (.inl ⟨rfl, fun _ => rfl⟩) g) fun r q => ?_
    by_cases ok : ∀ i ∈ greeted (.keygen ρ : MoulinMajority.Task G) j, X.K.key (keyIn y i)
    · obtain ⟨ch, gr, m, rfl, q1, q2, q3⟩ := (if_pos ok).mp q
      rw [if_pos ok]
      exact spec_mono (new_spec (role := .live) (C := C) hw L hc rfl rfl ⟨rfl, rfl, rfl, rfl⟩ nofun q1 q3 (fun _ => begun_sized q2)
        (fun _ => ⟨q2, fun _ => rfl⟩) ⟨rfl, rfl⟩) fun ⟨s, v⟩ ⟨u1, u2, u3⟩ => ⟨s, v, rfl, u1, begun X _ l.host j _ _, rfl, u3, .inl ⟨_, u2, rfl⟩⟩
    · obtain rfl : r = _ := (if_neg ok).mp q
      rw [if_neg ok]; exact ⟨_, rfl, rfl⟩
  · split_ifs with e
    · refine spec_mono (greeting_refuses X L hK htk (registered_make hc) false kem _ seeds (h.resolve_left (not_not.2 e))) ?_
      rintro _ rfl; rfl
    · rfl
end Refine.Moulin.Key
