import Graupel.Witness.Release.BitSpec
import Graupel.Witness.Release.Other
open Graupel.Proof Common.Hop
/-! # Graupel: the rule of a true release reads the accept bit, under the premise -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold Graupel.Live Graupel.Luck.Tie
open Graupel.Release (Entry entries padInputs Released)
open scoped ENNReal
set_option maxRecDepth 100000
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {t : Task}
  {I : Finset Attempt} {msg : Bytes}

theorem rejected_eq : rejected F T N C t I msg =
    (Env.random Oracle.dist).Pr (Live.opening F T N C t I msg >>= fun y => pure (Rejected t y.1 y.2.1 y.2.2.state)) := by
  simp only [rejected, Live.opening, LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind]
  rfl
variable (t msg) in
/-- The last round and the forger, under the test. -/
def closing (test : Test E) (lie : Fin P4 → Fin P4) (y : Keys × Record × Conf F T N) : Prog Oracle Oracle.Ans Prop :=
  (round F T N 1 (.inr (.values fun a => (y.2.1.values a).map lie)) t.signers.toList >>= fun _ =>
    breaker F T N y.1.table.pk msg).serve (noting (entriesBy F T N test)) (y.2.2, []) >>= fun r => Release.goal F T N r.2.2 r.1 r.2.1
theorem by_early (test) (w : Conf F T N) (x r) (early : Builds.Early F T N x) : entriesBy F T N test w x r = [] := by
  unfold entriesBy
  split
  exacts [early.elim, rfl]
theorem by_opens : entriesBy F T N Release.Opens = entries F T N := rfl
theorem counted_eq (test lie event) : counted F T N C t I msg test lie event = (Env.random Oracle.dist).Pr
    (Live.opening F T N C t I msg >>= fun y => (· ∧ event y.1 y.2.1 y.2.2.state) <$> closing t msg test lie y) := by
  have : counted F T N C t I msg test lie event = (Env.random Oracle.dist).Pr (keyGen >>= fun κ => sample (unif (Fin (T - 1) → RQ)) >>= fun a =>
      sample (unif (Party × Party → Key)) >>= fun K => (firstRounds F T N κ.table.pk t I msg).serve (noting (entriesBy F T N test))
        ((dealtBy F T N κ a K).start F C, []) >>= fun r => (round F T N 1 (.inr (.values fun a => (r.1.values a).map lie)) t.signers.toList >>=
          fun _ => breaker F T N κ.table.pk msg).serve (noting (entriesBy F T N test)) r.2 >>= fun z =>
            (· ∧ event κ r.1 r.2.1.state) <$> Release.goal F T N z.2.2 z.1 z.2.1) := rfl
  rw [this]
  unfold Live.opening closing
  simp only [LawfulMonad.bind_assoc, bind_map_left, serve_early (by_early test) (Builds.early_first ..), _root_.map_bind]
theorem sameGame : SameGame := fun E F T N C t I msg lie => by
  have := play_dealt (C := C) fun tb => stopped F T N lie tb.pk t I msg t.signers >>= fun _ => breaker F T N tb.pk msg
  rw [counted_eq, Release.forge]
  erw [this]
  unfold Live.opening closing
  simp only [stopped_lie, LawfulMonad.bind_assoc, bind_map_left, serve_noted, and_true, id_map', by_opens]
  simp only [show Release.answer F T N = noting (entries F T N) from rfl, serve_early entries_early (Builds.early_first ..), bind_map_left,
    Text.serve_then, LawfulMonad.bind_assoc]
section
variable {κ : Keys} {a₀ : Fin (T - 1) → RQ} {K : Party × Party → Key} {r : Record} {w : Conf F T N} {view : Digest} {lie : Fin P4 → Fin P4}
  {kept : Party → ByAttempt (Kept E)} (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C)
  (told : Live.Told F T N g (C := C) (dealtBy F T N κ a₀ K) t I msg r w view kept) (held : Kept' (dealtBy F T N κ a₀ K) w)
  (logs : Plays g (round F T N 1 (.inr (.values fun a => (r.values a).map lie)) t.signers.toList) w fun z => ∃ rid view o vs,
    Shape κ.table C 1024 (Asked T N κ.table.pk t rid I msg t.signers) z.2.log ∧ ((∃ a, (r.picks a).isSome) → ∀ j ∈ t.signers,
      Finished F T N z.2.log (view, o, vs) j (request T N κ.table.pk t rid I msg) ∧ z.2.log.Started j 1 (.sign (request T N κ.table.pk t rid I msg))))
include few told held logs good in
theorem closing_wins (opens : ∃ s, Opens κ.table.pk s) {j₀} (m₀ : j₀ ∈ t.signers) (shut : ∀ w' : Conf F T N, Kept' (dealtBy F T N κ a₀ K) w' →
    ∀ a, ∀ k ∈ (kept j₀ a).bind fun k => (r.picks a).map (k, ·.2.2), ∀ v ∈ (r.values a).map lie,
      ¬ Release.Opens w'.state t.signers ((dealtBy F T N κ a₀ K).state E T N j₀).secrets a k v) :
    Sure g (closing t msg Release.Opens lie (κ, r, w)) id := by
  refine sure_bind.2 (Noted.bind (Sure.and (Plays.lift logs held) (Inside.round_none (j₀ := j₀) _ t.signers.nodup_toList held
    (fun _ => told.run j₀ m₀) shut fun _ m => by cases m)) ?_)
  rintro ⟨_, w', l⟩ ⟨⟨⟨rid, -, -, -, sh, -⟩, kept', -⟩, none⟩
  refine Sure.mono (Plays.noted (c := Causes fun _ => False) (K := fun e => e.1 ≠ j₀) (fun _ x _ u _ e m => ?_) (within_asks _)
    (plays_breaker _) kept' none) ?_
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, -⟩ := mem_entries m
    exact (u Output.refused []).elim
  rintro ⟨_, _, l⟩ ⟨⟨rfl, rfl⟩, -, -, all⟩
  refine sure_unreleased sh few opens (by rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u) ?_
  rintro _ _ _ y z (⟨-, u⟩ | ⟨-, u⟩) each <;> cases u
  exact let ⟨_, run, _, e⟩ := each j₀ m₀ (good j₀ m₀).2; all _ e rfl
include many told held logs good in
theorem released_loses {test : Test E} {last : ByParty Output → Player F T N (Forgery types)} (ends : ∀ y w', Plays g (last y) w' fun z =>
    z.2 = w' ∧ ∃ σ, z.1 = ⟨⟨κ.table.pk, committee T N⟩, msg, σ⟩) (alike : E.Alike) {a v} (value : r.values a = some v) (passes : ∀ w' : Conf F T N,
    Kept' (dealtBy F T N κ a₀ K) w' → ∀ j ∈ t.signers, ∀ k ∈ (kept j a).bind fun k => (r.picks a).map (k, ·.2.2),
      test w'.state t.signers ((dealtBy F T N κ a₀ K).state E T N j).secrets a k (lie v)) (j₀ : Party) :
    Sure g ((round F T N 1 (.inr (.values fun a => (r.values a).map lie)) t.signers.toList >>= last).serve (noting (entriesBy F T N test))
      (w, []) >>= fun z => Release.goal F T N z.2.2 z.1 z.2.1) Not := by
  obtain ⟨y, pick, -⟩ := Option.map_eq_some_iff.1 ((told.values a).symm.trans value)
  obtain ⟨b, u, -, -, made, -⟩ := told.made a (by_contra fun n => by rw [told.out a n] at pick; cases pick)
  obtain ⟨cmd, sh⟩ := told.shape
  let z (j : Party) := padInputs F ((dealtBy F T N κ a₀ K).state E T N j).secrets (F.hash (.values view fun a => (r.values a).map lie)) a
    (keptOf F ((dealtBy F T N κ a₀ K).state E T N j).secrets t.signers (u j) r.rid a b, y.2.2) (lie v)
  refine sure_bind.2 (sure_serve_bind.2 (Sure.mono (Sure.and (Plays.noting logs) (round_gets (z := fun j => (j, 1, z j)) _
    t.signers.nodup_toList held (fun j m c => (good j (mem_toList.1 m)).2 ((sh.corrupt j).1 c))
    (by have := sh.short; have : t.signers.toList.length ≤ 128 := by simpa using card_le_univ t.signers
        omega)
    (fun j m => ⟨told.run j (mem_toList.1 m), told.alive j (mem_toList.1 m), listed_map told lie (mem_toList.1 m)⟩)
    fun w' held' j m now _ _ => ?_)) ?_))
  · have mk : ((kept j a).bind fun k => (r.picks a).map (k, ·.2.2)) = some (keptOf F ((dealtBy F T N κ a₀ K).state E T N j).secrets
        t.signers (u j) r.rid a b, y.2.2) := by rw [made j (mem_toList.1 m), pick]; rfl
    simp only [entriesBy, now]
    refine List.mem_filterMap.2 ⟨a, List.mem_finRange a, ?_⟩
    rw [mk, value, Option.map_some, Option.bind_some, Option.bind_some, (held' j).secrets]
    exact if_pos (passes w' held' j (mem_toList.1 m) _ mk)
  rintro ⟨_, w', l⟩ ⟨⟨⟨rid, view', o, vs, sh', done⟩, -⟩, -, got⟩
  refine Sure.mono (Plays.noting (ends _ w')) ?_
  rintro ⟨_, _, l'⟩ ⟨⟨rfl, _, rfl⟩, sub⟩
  refine sure_map.2 (sure_all _ fun _ won => trivial_of sh' many good (fun j m => ?_) _ (won.2 (view', o, vs) (z j₀)))
  have done := done ⟨a, by rw [pick]; rfl⟩ j m
  refine ⟨done.1, 1, done.2, sub ?_⟩
  simpa only [z, padInputs, Evaluator.lockInput, alike.value, alike.reject, alike.switch, Dealt.state, keptOf] using got j (mem_toList.2 m)
include many told held logs good in
theorem closing_loses {test : Test E} (alike : E.Alike) {a v} (value : r.values a = some v) (passes : ∀ w' : Conf F T N,
    Kept' (dealtBy F T N κ a₀ K) w' → ∀ j ∈ t.signers, ∀ k ∈ (kept j a).bind fun k => (r.picks a).map (k, ·.2.2),
      test w'.state t.signers ((dealtBy F T N κ a₀ K).state E T N j).secrets a k (lie v)) (j₀ : Party) :
    Sure g (closing t msg test lie (κ, r, w)) Not := released_loses many good told held logs
  (fun _ w' => Sure.mono (plays_breaker w') fun _ e => ⟨e.2, _, e.1⟩) alike value passes j₀
end
theorem sure_opening (lie) (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (any : I.Nonempty)
    (has : ∀ a ∈ I, t.Has a) (passes : ∀ b, E.passes b) {P : Keys × Record × Conf F T N → Prop} (h : ∀ κ a₀ K r w view kept,
      (∃ s, Opens κ.table.pk s) → Live.Told F T N g (C := C) (dealtBy F T N κ a₀ K) t I msg r w view kept → Kept' (dealtBy F T N κ a₀ K) w →
      Plays g (round F T N 1 (.inr (.values fun a => (r.values a).map lie)) t.signers.toList) w (fun z => ∃ rid view o vs,
        Shape κ.table C 1024 (Asked T N κ.table.pk t rid I msg t.signers) z.2.log ∧ ((∃ a, (r.picks a).isSome) → ∀ j ∈ t.signers,
          Finished F T N z.2.log (view, o, vs) j (request T N κ.table.pk t rid I msg) ∧
            z.2.log.Started j 1 (.sign (request T N κ.table.pk t rid I msg)))) → P (κ, r, w)) : Sure g (Live.opening F T N C t I msg) P := by
  refine Inside.sure_opens.bind fun κ opens a₀ _ K _ => sure_map.2 (Sure.mono (((plays_lied lie (dealtBy F T N κ a₀ K) passes few many good any
    has).and (plays_first (msg := msg) _ few many good any has)).and (plays_kept .start _)) ?_)
  rintro ⟨r, w⟩ ⟨⟨logs, told⟩, held⟩
  obtain ⟨view, kept, told⟩ := told.resolve_left fun ⟨⟨_, fails⟩, _⟩ => fails (passes _)
  exact h κ a₀ K r w view kept opens told held logs
theorem bitCounts : BitCounts := fun E F T N C t I msg few many good any has ε most pos right alike passes => by
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  have room := room_of many good
  have bad := opening_bad (F := F) (t := t) (I := I) (msg := msg) room most few pos right
  have seen {g κ a₀ K r w view kept} (told : Live.Told F T N g (C := C) (dealtBy F T N κ a₀ K) t I msg r w view kept)
      (held : Kept' (dealtBy F T N κ a₀ K) w) (ev : Rejected t κ r w.state) (exact : Two.Up.Setup.Exact (setup E T N C) κ.below)
      j (m : j ∈ t.signers) a k (mk : k ∈ (kept j a).bind fun k => (r.picks a).map (k, ·.2.2)) (w' : Conf F T N)
      (held' : Kept' (dealtBy F T N κ a₀ K) w') : ∃ v ∈ r.values a, let p := ((dealtBy F T N κ a₀ K).state E T N j).secrets
        onValue w'.state t.signers p a k v ∧ ¬ Release.Opens w'.state t.signers p a k v := by
    obtain ⟨_, _, run, all⟩ := ev.2 j m
    cases run.symm.trans (told.run j m)
    obtain ⟨α, block, value, no⟩ := all a k mk
    have fine := (held j).run 1
    rw [told.run j m] at fine
    have := reads_clear held' few many room most exact (a := a) block (passes _) (fine.2 a k mk).2 j
    exact ⟨_, value, this.1, fun o => no ((this.2 _).1 o).2⟩
  rw [rejected_eq, counted_eq, counted_eq, sub_le_iff_le_add]
  refine ⟨(random_le _ fun g => fixed_le (sure_opening id few many good any has passes fun κ a₀ K r w view kept opens told held logs => ?_)).trans
    (add_le_add_right bad _), (Reuse.random_mono fun g => Reuse.fixed_mono (sure_opening id few many good any has passes
      fun κ a₀ K r w view kept opens told held logs => ?_)).trans bad⟩
  all_goals
    dsimp only
    by_cases exact : Two.Up.Setup.Exact (setup E T N C) κ.below
    swap; · rw [fixed_one (p := pure (¬ _)) exact]; exact (PMF.coe_le_one ..).trans (by simp)
    by_cases ev : Rejected t κ r w.state
  · refine (PMF.coe_le_one ..).trans (le_add_right (fixed_one (sure_map.2 ((closing_wins few good told held logs opens m₀
      fun w' held' a k mk v mv => ?_).mono fun _ u => by exact ⟨u, ev⟩))).ge)
    obtain ⟨_, value, -, shut⟩ := seen told held ev exact j₀ m₀ a k mk w' held'
    rw [Option.mem_def.1 value] at mv
    cases mv
    exact shut
  · exact (fixed_zero (p := pure _) ev).trans_le zero_le
  · obtain ⟨a, value⟩ := ev.1
    obtain ⟨v, value⟩ := Option.isSome_iff_exists.1 value
    refine (fixed_zero (sure_map.2 ((closing_loses many good told held logs alike value (fun w' held' j m k mk => ?_) j₀).mono
      fun _ u e => u e.1))).trans_le zero_le
    obtain ⟨_, value', reads, -⟩ := seen told held ev exact j m a k mk w' held'
    cases value'.symm.trans value
    exact reads
  · exact (fixed_zero (sure_map.2 (sure_all _ fun _ u => ev u.2))).trans_le zero_le
variable (t msg) in
/-- The last round and the forger, counted at the last message. -/
def closingLate (lie : Fin P4 → Fin P4) (y : Keys × Record × Conf F T N) : Prog Oracle Oracle.Ans Prop :=
  (round F T N 1 (.inr (.values fun a => (y.2.1.values a).map lie)) t.signers.toList >>= fun _ => breaker F T N y.1.table.pk msg).serve
    (model F T N).answer y.2.2 >>= fun z => goal F T N .answered z.1 z.2
theorem late_eq (lie) : forge F T N .answered C (fun i => stopped F T N lie i.1.pk t I msg t.signers >>= fun _ => breaker F T N i.1.pk msg) =
    (Env.random Oracle.dist).Pr (Live.opening F T N C t I msg >>= closingLate t msg lie) := by
  unfold closingLate
  simp only [forge, stopped_lie, Model.adv, Model.game, Model.play, show (scheme F T N).setup = (fun d => (d.1, d.2, ())) <$> deal F T N from rfl,
    deal, Live.opening, LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind]
  exact congrArg _ ((LawfulMonad.bind_assoc ..).trans ((LawfulMonad.bind_assoc ..).trans (bind_congr fun κ => (LawfulMonad.bind_assoc ..).trans
    (bind_congr fun a => (LawfulMonad.bind_assoc ..).trans (bind_congr fun K => (pure_bind ..).trans
      ((congrArg (· >>= _) (Text.serve_then ..)).trans (LawfulMonad.bind_assoc ..)))))))
theorem sure_late (lie) (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (any : I.Nonempty)
    (has : ∀ a ∈ I, t.Has a) (passes : ∀ b, E.passes b) : Sure g (Live.opening F T N C t I msg) fun y =>
      Rejected t y.1 y.2.1 y.2.2.state → Sure g (closingLate t msg lie y) Not := by
  refine sure_opening lie few many good any has passes fun κ a₀ K r w view kept _ told _ logs ev => ?_
  obtain ⟨a, value⟩ := ev.1
  obtain ⟨v, value⟩ := Option.isSome_iff_exists.1 value
  obtain ⟨y, pick, -⟩ := Option.map_eq_some_iff.1 ((told.values a).symm.trans value)
  refine sure_bind.2 (Plays.bind logs ?_)
  rintro ⟨z, w'⟩ ⟨rid, view', o, vs, sh, done⟩
  refine Sure.mono (plays_breaker w') ?_
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  exact sure_map.2 (sure_all _ fun _ u => trivial_of sh many good (fun j m => (done ⟨a, by rw [pick]; rfl⟩ j m).1) _ (u.2 _))
theorem answered : Answered := fun E F T N C t I msg few many good any has passes lie => by
  rw [late_eq, rejected_eq, ← pr_not, _root_.map_bind]
  refine Reuse.random_mono fun g => Reuse.fixed_mono ((sure_late lie few many good any has passes).mono fun y u => ?_)
  by_cases ev : Rejected t y.1 y.2.1 y.2.2.state
  exacts [(fixed_zero (u ev)).trans_le zero_le, (PMF.coe_le_one ..).trans_eq (fixed_one (p := pure _) ev).symm]
/-- Off the event the count at a release is at least the count at the last message, and on the event the latter is 0. -/
theorem late_gap (lie) (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (any : I.Nonempty)
    (has : ∀ a ∈ I, t.Has a) (passes : ∀ b, E.passes b) : forge F T N .answered C (fun i => stopped F T N lie i.1.pk t I msg t.signers >>= fun _ =>
      breaker F T N i.1.pk msg) + counted F T N C t I msg Release.Opens lie (Rejected t) ≤ Release.forge F T N C fun i =>
        stopped F T N lie i.1.pk t I msg t.signers >>= fun _ => breaker F T N i.1.pk msg := by
  rw [← sameGame, late_eq, counted_eq, counted_eq]
  refine (random_two (h := fun y => (· ∧ True) <$> closing t msg Release.Opens lie y) (h' := fun _ => pure False) _ fun g => (sure_late lie few many good any has passes).mono fun y u => le_add_right ?_).trans_eq
    (by rw [chance_zero (p := Live.opening F T N C t I msg >>= fun _ => pure False) _ fun g => sure_skip fun _ => id, add_zero])
  by_cases ev : Rejected t y.1 y.2.1 y.2.2.state
  · simp only [fixed_zero (u ev), zero_add, ev, le_refl]
  rw [fixed_zero (p := _ <$> closing ..) (sure_map.2 (sure_all _ fun _ e => ev e.2)), add_zero]
  simp only [and_true, id_map', closingLate, closing, ← drop (l := []), bind_map_left]
  refine Reuse.fixed_mono (sure_all _ fun z => Reuse.fixed_mono (sure_all _ fun ok => ?_))
  by_cases e : ok ∧ Unsigned F T N .answered z.2.1.log z.1
  swap; · exact (fixed_zero (p := pure _) e).trans_le zero_le
  refine (PMF.coe_le_one ..).trans_eq (fixed_one (p := pure _) ?_).symm
  exact ⟨e.1, fun y _ k l ⟨r, own, enough, all, exact⟩ => e.2 y k l ⟨r, own, enough.trans (card_le_card fun c m => mem_filter.2
    ((mem_filter.1 m).imp_right (.imp_left (·.1)))), fun c m u => (all c m u).1, exact⟩⟩
theorem opening_batch (f : Keys × Record × Conf F T N → Prog Oracle Oracle.Ans Prop) : Live.opening F T N C t I msg >>= f =
    batchThen F T N C t fun κ y => (session F T N 1 κ.table.pk t y.1 I msg).serve (model F T N).answer y.2 >>= fun r => f (κ, r) := by
  unfold Live.opening batchThen
  simp only [first_session, LawfulMonad.bind_assoc, bind_map_left, Text.serve_then]
/-- The first good challenge for the rounded w has the verdict b. -/
def probe (msg : Bytes) (a : Attempt) (b : Bool) (κ : Keys) (α : Streams) (W : Attempt → Rounded) : Prog Oracle Oracle.Ans Bool :=
  call (Oracle.H κ.table.pk.encode) >>= fun o => stage κ.table.A (take 64 o) msg (W a) >>= fun c =>
    pure (decide (Meets κ.s κ.Γ a.position b (residues (seedOf κ.sk) α) c))
theorem decided_low {P : Prop} {_ : Decidable P} (T) : (if P then 1 else 0) ≤ lazy Oracle.dist (pure (decide P)) T true + 0 := by
  show _ ≤ PMF.pure (decide P) true + 0
  split_ifs with x
  exacts [by simp [x], zero_le]
theorem probe_low (a b κ α W T) (apart : Luck.Tie.Apart κ.table.A) (new : ∀ x, T (.H x) = none) :
    meets κ.s κ.Γ (Attempt.position a) b (residues (seedOf κ.sk) α) ≤ lazy Oracle.dist (probe msg a b κ α W) T true + (slip + (slip + 0)) :=
  key_low _ new (meets_le ..) fun o _ old fresh => stage_low apart (length_take' (by norm_num) o) _ old (fresh _) (by simp)
    (fun _ => by split_ifs <;> simp) fun _ _ _ _ _ _ => decided_low _
theorem probe_no {a b κ α W} (no : ¬ Meets κ.s κ.Γ a.position b (residues (seedOf κ.sk) α)
    (challenges g κ.table.A (digestOf g κ.table.pk msg) (W a))) : fixed g (probe msg a b κ α W) true = 0 := by
  refine fixed_false (P := False) ?_ id
  unfold probe
  with_reducible refine Sure.next (sure_ask _) (Sure.next (sure_stage κ.table.pk ..) (sure_pure.2 fun e => ?_))
  exact no (of_decide_eq_true e)
variable {κ : Keys} {a₀ : Fin (T - 1) → RQ} {K : Party × Party → Key} {w : Conf F T N} {view : Digest} {blocks : List E.Block}
  {u : Party → Seed} {b : Digest × Bodies} {a : Attempt} {α : Streams}
/-- The challenge that the probe finds is the one of the run. -/
theorem probe_picked (h : Prepared F T N C g (dealtBy F T N κ a₀ K) t b w view blocks u) {k} (eb : blocks[a.val / 7]? = some k) {ρ before r after view'}
    (told : Reuse.ToldAt F T N g (dealtBy F T N κ a₀ K) ρ t b.1 blocks u I msg before r after view') (m : a ∈ I) {j}
    (first : firstGood (challenges g κ.table.A (digestOf g κ.table.pk msg) (roundedAt F t w.state b.1 a)) = some j) :
    ∃ y, r.picks a = some y ∧ y.2.2.2 = challenges g κ.table.A (digestOf g κ.table.pk msg) (roundedAt F t w.state b.1 a) j := by
  obtain ⟨k, ct, found⟩ := offset_of first
  have pick := told.picks a m _ eb
  dsimp only at pick
  rw [← h.rounded eb, show (dealtBy F T N κ a₀ K).table = κ.table from rfl, found, Option.map_some] at pick
  exact ⟨_, pick, by dsimp only⟩
variable (t) in
/-- Attempt a is live at all signers with a true value, and its verdict is v. -/
def Judged (a : Attempt) (v : Bool) : After E := fun κ r state => ∃ α y, r.picks a = some y ∧
  let x := rejectionTest (generate (seedOf κ.sk) α) a.position y.2.2.2 κ.s κ.Γ
  r.values a = some x.1 ∧ (x.2 (rangeOf x.1) ↔ v) ∧ ∀ j ∈ t.signers, ∃ view live, (state j).run 1 = .told t r.rid view live ∧
    ∀ k ∈ live a, k.1.block = E.eval κ.table α ∧ k.2 = y.2.2
theorem sure_judged {v} (h : Prepared F T N C g (dealtBy F T N κ a₀ K) t b w view blocks u) (eb : blocks[a.val / 7]? = some (E.eval κ.table α))
    (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (m : a ∈ I) (has : ∀ a ∈ I, t.Has a)
    (small : #t.signers ≤ 4) (most : N ≤ 128) (exact : Two.Up.Setup.Exact (setup E T N C) κ.below) (alike : E.Alike) (passes : ∀ b, E.passes b)
    (meets : Meets κ.s κ.Γ a.position v (residues (seedOf κ.sk) α)
      (challenges g κ.table.A (digestOf g κ.table.pk msg) (roundedAt F t w.state b.1 a))) :
    Plays g (session F T N 1 κ.table.pk t b I msg) w fun r => Judged t a v κ r.1 r.2.state := by
  refine plays_session (Sure.mono (plays_open good h.shape (by omega) (fun _ _ u => by cases u.1) h.batch
    (fun j m => h.holding one_ne_zero has m) ⟨a, m⟩) ?_)
  rintro ⟨⟨_, r⟩, w'⟩ ⟨-, -, view₁, o, told, -⟩
  obtain ⟨j, first, verdict⟩ := meets
  obtain ⟨y, pick, ec⟩ := probe_picked h eb told m first
  rw [← ec] at verdict
  refine ⟨α, y, pick, (toldAt_true told (fun j m => (h.ready j m).secrets) few many good small most exact alike passes pick eb).2,
    verdict ▸ Iff.rfl, fun i n => ⟨_, _, told.named ▸ told_run told n, fun k' mk => ?_⟩⟩
  obtain ⟨-, b', eb', y', pick', rfl⟩ := mem_live.1 mk
  obtain rfl := Option.some.inj (eb.symm.trans eb')
  obtain rfl := Option.some.inj (pick.symm.trans pick')
  exact ⟨rfl, rfl⟩
theorem judged_often (v) (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (m : a ∈ I) (has : ∀ a ∈ I, t.Has a)
    {ε : ℝ} (small : #t.signers ≤ 4) (most : N ≤ 128) (pos : 0 ≤ ε) (right : E.Correct ε) (alike : E.Alike) (passes : ∀ b, E.passes b) :
    rateOf v * 0.4344 - 1 / 2 ^ 20 - (ε + 2 ^ (-193 : ℝ)) ≤
      (Env.random Oracle.dist).Pr (Live.opening F T N C t I msg >>= fun y =>
        pure (Judged t a v y.1 y.2.1 y.2.2.state ∧ Two.Up.Setup.Exact (setup E T N C) y.1.below)) := by
  let bad (κ : Keys) : Prop := ¬ Two.Up.Setup.Exact (setup E T N C) κ.below
  have either : (Env.random Oracle.dist).Pr (Live.opening F T N C t I msg >>= fun y => pure (Judged t a v y.1 y.2.1 y.2.2.state ∨ bad y.1)) ≤
      (Env.random Oracle.dist).Pr (Live.opening F T N C t I msg >>= fun y =>
        pure (Judged t a v y.1 y.2.1 y.2.2.state ∧ Two.Up.Setup.Exact (setup E T N C) y.1.below)) + (ε + 2 ^ (-193 : ℝ)) := by
    refine (random_le _ fun g => fixed_le (sure_all _ fun y => ?_)).trans (add_le_add_right (opening_bad (F := F) (t := t) (I := I) (msg := msg)
      (room_of many good) most few pos right) _)
    by_cases e : bad y.1
    · rw [fixed_one (p := pure (bad _)) e]; exact (PMF.coe_le_one ..).trans le_add_self
    by_cases u : Judged t a v y.1 y.2.1 y.2.2.state
    · rw [fixed_one (p := pure (_ ∧ _)) ⟨u, not_not.1 e⟩]; exact (PMF.coe_le_one ..).trans le_self_add
    · exact (fixed_zero (p := pure _) fun x => x.elim u e).trans_le zero_le
  rw [opening_batch] at either
  have rate : 0 ≤ rateOf v := by unfold rateOf; split_ifs <;> norm_num
  refine sub_le_iff_le_add.2 (le_trans (le_trans ?_ (real_low (e := slip + (slip + 0)) (by rw [add_zero, ← two_mul]; gcongr; norm_num)
    ((meets_dealt a.position v).trans (add_le_add_left (batch_low passes few many good (has a m) (fun _ _ => meets_le ..)
      (probe msg a v) (probe_low a v) _ fun g κ a₀ K b w view blocks u α h eb => ?_) _)))) either)
  · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal rate]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left Builds.Value.found_ge rate) _
  by_cases meets : Meets κ.s κ.Γ a.position v (residues (seedOf κ.sk) α)
    (challenges g κ.table.A (digestOf g κ.table.pk msg) (roundedAt F t w.state b.1 a))
  swap; · exact (probe_no meets).trans_le zero_le
  refine (PMF.coe_le_one ..).trans_eq (fixed_one (sure_bind.2 ?_)).symm
  by_cases exact : bad κ
  · exact sure_all _ fun _ => .inr exact
  · exact Sure.mono (sure_judged h eb few many good m has small most (not_not.1 exact) alike passes meets) fun _ => .inl
theorem bitOften : BitOften := fun E F T N C t I msg few many good any has ε one small most pos right alike passes => by
  obtain ⟨a, rfl⟩ := card_eq_one.1 one
  have often := judged_often (F := F) (msg := msg) false few many good (mem_singleton_self a) has small most pos right alike passes
  rw [rejected_eq]
  refine le_trans (by norm_num [rateOf]) (often.trans (Reuse.random_mono fun g => Reuse.fixed_mono
    (sure_opening id few many good any has passes fun κ a₀ K r w view kept _ told _ _ => ?_)))
  by_cases ev : Judged t a false κ r w.state
  swap; · exact (fixed_zero (p := pure _) fun u => ev u.1).trans_le zero_le
  refine (PMF.coe_le_one ..).trans_eq (fixed_one (p := pure _) ?_).symm
  obtain ⟨α, y, pick, value, no, all⟩ := ev
  refine ⟨⟨a, by rw [value]; rfl⟩, fun j m => ⟨_, _, told.run j m, fun a' k mk => ?_⟩⟩
  obtain rfl : a' = a := mem_singleton.1 (by_contra fun n => by
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 mk
    rw [told.out a' n] at e; cases e)
  obtain ⟨_, _, run, all⟩ := all j m
  cases run.symm.trans (told.run j m)
  obtain ⟨block, same⟩ := all k mk
  exact ⟨α, block, same ▸ ⟨value, fun yes => Bool.false_ne_true (no.1 yes)⟩⟩
theorem nearby_spec (v : Fin P4) : nearby v ≠ v ∧ rangeOf (nearby v) = rangeOf v := by
  have lt := v.2
  have next : (v + 1).val = (v.val + 1 % P4) % P4 := Fin.val_add ..
  have back : (v - 1).val = (P4 - 1 % P4 + v.val) % P4 := Fin.val_sub ..
  unfold nearby
  refine ⟨fun e => ?_, Fin.ext ?_⟩
  · have := congrArg Fin.val e
    split_ifs at this <;> simp only [P4, P] at * <;> omega
  · show 32 * ((ite _ _ _ : Fin P4).val / P ^ 3) / P = 32 * (v.val / P ^ 3) / P
    congr 2
    split_ifs <;> simp only [P4, P] at * <;> omega
theorem valueCounts : ValueCounts := fun E F T N C t I msg few many good any has ε small most pos right alike passes => by
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  obtain ⟨a, m⟩ := id any
  have room := room_of many good
  have bad := opening_bad (F := F) (t := t) (I := I) (msg := msg) room most few pos right
  have often := judged_often (F := F) (msg := msg) true few many good m has small most pos right alike passes
  have one := chance_one (p := Live.opening F T N C t I msg >>= fun _ => pure True) Oracle.dist fun g => sure_skip fun _ => trivial
  simp only [counted_eq, and_true, id_map']
  refine ⟨sub_le_iff_le_add.2 (one.ge.trans ((random_le _ fun g => fixed_le (sure_opening nearby few many good any has passes
    fun κ a₀ K r w view kept opens told held logs => (PMF.coe_le_one ..).trans ?_)).trans (add_le_add_right bad _))), ?_⟩
  · by_cases exact : Two.Up.Setup.Exact (setup E T N C) κ.below
    swap; · rw [fixed_one (p := pure (¬ _)) exact]; exact le_add_self
    refine le_add_right (fixed_one (closing_wins few good told held logs opens m₀ fun w' held' b k mk v mv o => ?_)).ge
    obtain ⟨k', mk', mk⟩ := Option.bind_eq_some_iff.1 mk
    obtain ⟨y, pick, rfl⟩ := Option.map_eq_some_iff.1 mk
    obtain ⟨_, id, rfl, ok, fine, blocks, value⟩ := told_true told few many good small most exact alike pick
    obtain ⟨_, e, block⟩ := blocks j₀ m₀
    cases mk'.symm.trans e
    rw [Option.mem_def, value] at mv
    exact (nearby_spec _).1 ((Option.some.inj mv).trans
      (((reads_clear held' few many room most exact (k := (k', y.2.2)) block (block ▸ ok) fine j₀).2 _).1 o).1)
  suffices all : ∀ (test : Test E) lie, (∀ st S p a k v, Release.Opens st S p a k v → test st S p a k (lie v)) →
      (Env.random Oracle.dist).Pr (Live.opening F T N C t I msg >>= closing t msg test lie) ≤ 1 - (0.19 - (ε + 2 ^ (-193 : ℝ))) from
    ⟨all _ _ fun _ _ _ _ _ v o => by unfold onBit; rw [(nearby_spec v).2]; exact o.2, all _ _ fun _ _ _ _ _ _ => id⟩
  intro test lie keeps
  refine le_trans ?_ (sub_le_sub_left (le_trans (by norm_num [rateOf]) often) 1)
  rw [← pr_not, _root_.map_bind]
  refine Reuse.random_mono fun g => Reuse.fixed_mono (sure_opening lie few many good any has passes fun κ a₀ K r w view kept _ told held logs => ?_)
  by_cases ev : Judged t a true κ r w.state ∧ Two.Up.Setup.Exact (setup E T N C) κ.below
  swap; · exact (PMF.coe_le_one ..).trans_eq (fixed_one (p := pure _) ev).symm
  obtain ⟨⟨α, y, pick, value, yes, all⟩, exact⟩ := ev
  refine (fixed_zero (closing_loses many good told held logs alike value (fun w' held' j n k mk => ?_) j₀)).trans_le zero_le
  obtain ⟨_, _, run, all⟩ := all j n
  cases run.symm.trans (told.run j n)
  obtain ⟨block, same⟩ := all k mk
  have fine := (held j).run 1
  rw [told.run j n] at fine
  rw [← same] at yes ⊢
  exact keeps _ _ _ _ _ _ (((reads_clear held' few many room most exact (a := a) block (passes _) (fine.2 a k mk).2 j).2 _).2 ⟨rfl, yes.2 rfl⟩)
theorem bitAlone : BitAlone := ⟨sameGame, bitCounts, bitOften, nearby_spec, valueCounts, answered⟩
end Graupel.Control
