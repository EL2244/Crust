import Block.Signer.Proof.View
/-! # From the ideal signer to the first game of the chain -/
noncomputable section
namespace BlockSigner
open Common Moulin Classical Function
open IdealSigner (Oracle Run Stage Attempt wide Output ValidKey Fresh Table Code width Instance fixed_digest fixed_verify val_via
  modq_shift okAt muAt fixed_ok fixed_mu pure_le up aside_up Side simLaw real fixed_balls lazy_mul Written write_ne digest_length calls_read
  left random_law rom_pr aside_then lazy_aside pure_true rom_map length_pk Fixed plainH seenH read_at seen_free ok_iff mu_eq fixed_left ok_free
  pkOf Rare rare_of Log Met logs check fixed_check watched mark law_flat)
open MoulinTracked.Signer (newRun newStage newAttempt newPick lines18 Widths oldOra back oldOutput pull hash_new hash_old lazy_rename wideWidth_eq key_eq)
open Moulin.Proof.Lines.Box (Ora)
open Common.Hop (under fixed_map fixed_bind fixed_pure avg_le_avg eval fixed_eval noDraw_call noDraw_bind chance_on val_ask val_le_rel)
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
attribute [local instance] lines18 widthsOf
variable [S : Setting]

abbrev Inner := Prog Moulin.Proof.Lines.Box.Call Moulin.Proof.Lines.Box.Call.Reply
def using' (u : Moulin.Proof.Lines.Box.Use) : Inner (Option u.Value) := call (Moulin.Proof.Lines.Box.Call.under 0 (.use u))
/-- Answers each call with at most one call of the box with a list of keys, under its key 0. The relay numbers the blocks and keeps the files. -/
def relay : (x : Call) → Seats → Inner (x.Reply × Seats)
  | .oracle z, f => (fun o => (back z o, f)) <$> call (Moulin.Proof.Lines.Box.Call.ora (oldOra z))
  | .mask n sid, f => (·, f) <$> call (Moulin.Proof.Lines.Box.Call.under 0 (.mask n sid))
  | .seed n, f => (·, f) <$> call (Moulin.Proof.Lines.Box.Call.under 0 (.seed n))
  | .sums n, f => (·, f) <$> call (Moulin.Proof.Lines.Box.Call.under 0 (.sums n))
  | .publish, f => (·, f) <$> call (Moulin.Proof.Lines.Box.Call.under 0 .publish)
  | .coin no, f => if f.seat no = none ∧ no.2 ∈ S.D.sets then
      (fun r => (r, if r.isSome then f.take no else f)) <$> using' (.draw (f.next no.2)) else pure (none, f)
  | .block no file a, f => (f.seat no).elim (pure (none, f)) fun n =>
      (fun r => (r, if r.isSome then f.file no file else f)) <$> using' (.block n a)
  | .commit no j m r p, f => (f.seat no).elim (pure (none, f)) fun n =>
      (·, f) <$> using' (.commit (n.pair (Encodable.encode (f.files no))) j m r p)
  | .test no j c, f => (f.seat no).elim (pure (none, f)) fun n => (·, f) <$> using' (.test n j c)
  | .release no j, f => (f.seat no).elim (pure (none, f)) fun n => (·, f) <$> using' (.release n j)
def caller (A : Adversary) : Moulin.Proof.Lines.Box.Caller := fun _ => .ask (.key .c32) fun _ => (fun y => oldOutput y.1) <$> (A ()).serve relay .empty
omit S in
theorem law_mapped {Q σ β : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (y : Q) (f : R y → β) (s : σ) (F) :
    avg (lawWith h (f <$> call y) s) F = avg (h y s) fun r => F (f r.1, r.2) := by
  exact (avg_bind ..).trans (congrArg (avg (h y s)) (funext fun r => avg_pure (f r.1, r.2) F))

variable (g : (z : Ora) → z.Ans)
abbrev oldHost := fun x l => fixed g (Moulin.Proof.Lines.Box.answer (Moulin.Proof.Lines.Chain.one caps) (Chain.step (Moulin.Proof.Lines.Chain.one caps)) x l)
def Shows (σ : Pair × State) (z : Seats × List Moulin.Proof.Lines.Box.KeyState) : Prop := ∃ runs shown live t log,
  z.2 = [⟨.c32, σ.1, runs, shown, live, t⟩] ∧ σ.2 = view runs shown.isSome live t log z.1 ∧ log.map Prod.snd = t.mus ∧
    (live = none → t = ⟨[], [], []⟩) ∧ (shown = none → live = none) ∧ Seated z.1 t
theorem under_law {β : Type} (y : Moulin.Proof.Lines.Box.Step) (f : Option y.Value → β) (k : Moulin.Proof.Lines.Box.KeyState) (F) :
    avg (lawWith (oldHost g) (f <$> call (Moulin.Proof.Lines.Box.Call.under 0 y)) [k]) F =
    avg (fixed g (Chain.step caps y k)) fun | some r => F (f (some r.1), [r.2]) | none => F (f none, [k]) := by
  refine (law_mapped ..).trans ?_
  simp only [oldHost, Moulin.Proof.Lines.Box.answer, List.getElem?_cons_zero, fixed_map]
  refine (Shared.Gauss.Core.avg_map ..).trans (congrArg _ (funext fun r => ?_))
  cases r <;> rfl

theorem enter_step (x : Call) (σ z) (F F' : _ → ℝ≥0∞) (rel : Shows σ z) (H : ∀ r σ' z', Shows σ' z' → F (r, σ') ≤ F' (r, z')) :
    avg (fixed (pull g) ((fun y => (y.1, σ.1, y.2)) <$> answer S.D S.R S.C σ.1 x σ.2)) F ≤
      avg ((lawWith (oldHost g) (relay x z.1) z.2).map fun y => (y.1.1, y.1.2, y.2)) F' := by
  obtain ⟨s, σ⟩ := σ
  obtain ⟨files, l⟩ := z
  dsimp only [Shows] at rel
  obtain ⟨runs, shown, live, t, log, rfl, rfl, hl, dead, unshown, I⟩ := rel
  have same (r) : F (r, s, view runs shown.isSome live t log files) ≤ F' (r, files, [⟨.c32, s, runs, shown, live, t⟩]) :=
    H _ _ _ ⟨_, _, _, _, _, rfl, rfl, hl, dead, unshown, I⟩
  have len : log.length = t.mus.length := by rw [← hl, List.length_map]
  have stay (r) : avg (PMF.pure (r, view runs shown.isSome live t log files)) (fun y => F (y.1, s, y.2)) ≤
      avg (PMF.pure ((r, files), [(⟨.c32, s, runs, shown, live, t⟩ : Moulin.Proof.Lines.Box.KeyState)])) fun b => F' (b.1.1, b.1.2, b.2) := by
    rw [avg_pure, avg_pure]; exact same r
  dsimp only
  rw [fixed_map, Shared.Gauss.Core.avg_map, Shared.Gauss.Core.avg_map]
  cases x with
  | oracle z => cases z <;> exact (stay _).trans_eq ((avg_pure ..).trans ((law_mapped ..).trans (avg_pure ..)).symm)
  | mask n sid =>
    refine le_of_le_of_eq ?_ (under_law g (.mask n sid) _ _ _).symm
    simp only [answer, Chain.step, Moulin.Proof.Lines.Box.step, view_starts, caps]
    by_cases h : runs.lookup n = none ∧ runs.length ≤ S.C.resharings ∧ (n = 0 ∨ live.isSome) <;> simp only [h, if_true, if_false, and_self, fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, wide, wideWidth_eq]
    · refine avg_le_avg fun m _ => H _ _ _ ⟨runs ++ [(n, ⟨sid, _, none, none⟩)], shown, live, t, log, rfl, ?_, hl, dead, unshown, I⟩
      simp only [view, List.map_append]; rfl
    · exact same _
  | seed n =>
    refine le_of_le_of_eq ?_ (under_law g (.seed n) _ _ _).symm
    simp only [answer, Chain.step, Moulin.Proof.Lines.Box.step, view_run]
    rcases runs.lookup n with _ | ⟨rid, D, _ | ω, Xi⟩ <;> simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newRun] <;> try exact same _
    exact avg_le_avg fun ω _ => H _ _ _ ⟨_, shown, live, t, log, rfl, view_setRun n ⟨rid, D, some ω, Xi⟩, hl, dead, unshown, I⟩
  | sums n =>
    refine le_of_le_of_eq ?_ (under_law g (.sums n) _ _ _).symm
    simp only [answer, Chain.step, Moulin.Proof.Lines.Box.step, view_run]
    rcases runs.lookup n with _ | ⟨rid, D, _ | ω, _ | Xi⟩ <;>
      simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newRun, Option.isSome_some, Option.isSome_none, wide, wideWidth_eq] <;> try exact same _
    refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
    exact avg_le_avg fun m _ => H _ _ _ ⟨_, shown, live, t, log, rfl, view_setRun n ⟨rid, D, some ω, some _⟩, hl, dead, unshown, I⟩
  | publish =>
    refine le_of_le_of_eq ?_ (under_law g (.publish) _ _ _).symm
    have pub : (view runs shown.isSome live t log files).published = shown.isSome := rfl
    simp only [answer, Chain.step, Moulin.Proof.Lines.Box.step, view_run, pub]
    rcases runs.lookup 0 with _ | ⟨rid, D, _ | ω, Xi⟩ <;> rcases shown with _ | sh <;>
      simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newRun, Option.isSome_some, Option.isSome_none, bits_eq] <;> try exact same _
    refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
    exact avg_le_avg fun m _ => H _ _ _ ⟨runs, some _, _, t, log, rfl, rfl, hl, fun _ => dead (unshown rfl), nofun, I⟩
  | coin no =>
    by_cases ok : files.seat no = none ∧ no.2 ∈ S.D.sets
    swap
    · rw [relay, if_neg ok, answer, if_neg fun c => ?_]
      · exact stay none
      rcases e : files.seat no with _ | n
      exacts [ok ⟨e, c.2.2.1⟩, view_drawn I e c]
    rw [relay, if_pos ok]
    refine le_of_le_of_eq ?_ (under_law g (.use (.draw _)) _ _ _).symm
    simp only [answer, Chain.step, view_draws I ok.1 ok.2]
    rcases live with _ | ⟨pk, T⟩
    · rw [if_neg (by simp)]; simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none]; exact same _
    simp only [Chain.use, Option.isSome_some, true_and]
    by_cases h : Chain.Draws caps t (files.next no.2) <;> simp only [h, if_true, if_false, and_self, fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none]
    · exact avg_le_avg fun p _ => H _ _ _ ⟨runs, shown, some (pk, T), _, log, rfl, (took I ok.1 ok.2 p).2.symm, hl, nofun, unshown,
        (took (runs := runs) (shown := false) (key := none) (log := log) I ok.1 ok.2 p).1⟩
    · exact same _
  | block no file a =>
    rcases e : files.seat no with _ | n
    · rw [relay, e, answer, (view_off I e).1]; exact stay none
    rw [relay, e, Option.elim]
    refine le_of_le_of_eq ?_ (under_law g (.use (.block n a)) _ _ _).symm
    simp only [answer, Chain.step, view_makes I e, Chain.number, rowOf_seat I e, view_coin I e]
    rcases live with _ | ⟨pk, T⟩
    · obtain rfl := dead rfl; simp only [List.lookup, fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none]; exact same _
    simp only [Chain.use, Moulin.Proof.Lines.Box.use, caps, Option.isSome_some, true_and]
    rcases t.drawn.lookup n with _ | p
    · simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none]; exact same _
    by_cases h : t.blocks.lookup n = none ∧ t.blocks.length < S.C.blocks S.D <;> simp only [h, if_true, if_false, and_self, fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, Params.attempt, residue_eq, lift_eq, dither_eq, noise_eq]
    · exact avg_le_avg fun b _ => avg_le_avg fun d _ => H _ _ _ ⟨runs, shown, some (pk, T), _, log, rfl, by
        dsimp only; rw [(made I e _ _).2]; rfl, hl, nofun, unshown, (made (runs := runs) (shown := false) (key := none) (log := log) I e _ _).1⟩
    · exact same _
  | commit no j m rest pub =>
    have k : (view runs shown.isSome live t log files).key = live := rfl
    rcases e : files.seat no with _ | n
    · rw [relay, e, answer, (view_off I e).2]
      cases (view runs shown.isSome live t log files).key <;> exact stay none
    rw [relay, e, Option.elim]
    refine le_of_le_of_eq ?_ (under_law g (.use (.commit _ j m rest pub)) _ _ _).symm
    have lg : (view runs shown.isSome live t log files).log.length = t.mus.length := len
    have fl : (view runs shown.isSome live t log files).files = files.files := rfl
    simp only [answer, Chain.step, view_attempt I e, k, lg, fl]
    rcases live with _ | ⟨pk, T⟩
    · simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none]; exact same _
    simp only [Chain.use, caps, Nat.unpair_pair]
    rcases t.get n j with _ | ⟨x, gn, gr, a, e', y, _ | _ | _ | _⟩ <;> simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newAttempt, newStage] <;>
      try exact same _
    by_cases h : t.mus.length < S.C.attempts <;> simp only [h, if_true, if_false, fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, pick_eq, fixed_digest (hash_new g), fixed_digest (hash_old g),
      fixed_steer (hash_new g), fixed_steer (hash_old g)]
    · refine avg_le_avg fun mu _ => avg_le_avg fun p _ => H _ _ _ ⟨runs, shown, some (pk, T), _, (m, mu) :: log, rfl, ?_, congrArg _ hl, nofun, unshown, I.put ..⟩
      exact congrArg (fun b => State.mk _ _ _ b _ _ _) (congrArg State.blocks
        (view_setAttempt (runs := runs) (shown := false) (key := none) (log := log) I e j ⟨x, gn, gr, a, e', y, .opened mu _ p⟩))
    · exact same _
  | test no j c =>
    rcases e : files.seat no with _ | n
    · rw [relay, e, answer, (view_off I e).2]; exact stay none
    rw [relay, e, Option.elim]
    refine le_of_le_of_eq ?_ (under_law g (.use (.test n j c)) _ _ _).symm
    simp only [answer, Chain.step, view_attempt I e, Chain.number, rowOf_seat I e]
    rcases live with _ | ⟨pk, T⟩
    · obtain rfl := dead rfl; simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none]; exact same _
    simp only [Chain.use, Moulin.Proof.Lines.Box.use]
    rcases t.get n j with _ | ⟨x, gn, gr, a, e', y, _ | ⟨mu, w, p⟩ | _ | _⟩ <;> simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newAttempt, newStage, tilt_eq] <;>
      try exact same _
    exact H _ _ _ ⟨runs, shown, some (pk, T), _, log, rfl, view_setAttempt I e j ⟨x, gn, gr, a, e', y, .gated mu w p c _⟩, hl, nofun, unshown, I.put ..⟩
  | release no j =>
    rcases e : files.seat no with _ | n
    · rw [relay, e, answer, (view_off I e).2]; exact stay none
    rw [relay, e, Option.elim]
    refine le_of_le_of_eq ?_ (under_law g (.use (.release n j)) _ _ _).symm
    simp only [answer, Chain.step, view_attempt I e, Chain.number, rowOf_seat I e]
    rcases live with _ | ⟨pk, T⟩
    · obtain rfl := dead rfl; simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none]; exact same _
    simp only [Chain.use, Moulin.Proof.Lines.Box.use]
    rcases t.get n j with _ | ⟨x, gn, gr, a, e', y, _ | _ | ⟨mu, w, _ | p, c, v⟩ | _⟩ <;>
      simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newAttempt, newStage, accepts_eq, newPick] <;> try exact same _
    by_cases hc : p.c = c
    · simp only [if_pos hc, Option.map_some, show modq (y.1 + scale c s.1) = modq y.1 + scale c (modq s.1) from modq_shift ..]
      exact H _ _ _ ⟨runs, shown, some (pk, T), _, log, rfl, view_setAttempt I e j ⟨x, gn, gr, a, e', y, .done⟩, hl, nofun, unshown, I.put ..⟩
    · simp only [if_neg hc, Option.map_none]; exact same _
/-- The verdict at a fixed hash. -/
def WinsAt (H : Bytes → Out) (new : Fresh) (o : Output) (σ : State) : Prop := ∃ k ∈ σ.key,
  (∃ f ∈ o.forgery, (okAt H k.1 f.1 f.2 ∧ weight f.2.h ≤ 55) ∧ new.Holds σ.log f.1 (muAt H k.1 f.1)) ∨
    ∃ x ∈ o.guesses, ValidKey k.1.A k.2 x
omit S in
theorem fixed_wins {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {h : Bytes → Prog Z V Out} {H : Bytes → Out}
    (e : ∀ x, fixed g (h x) = .pure (H x)) (new o) (σ : State) : fixed g (wins h new o σ) = .pure (decide (WinsAt H new o σ)) :=
  MoulinTracked.Signer.fixed_wins e new o ⟨[], false, σ.key, [], σ.log, []⟩
theorem enter_last (o : Output) (σ z) (rel : Shows σ z) :
    fixed (pull g) (wins (call <| Oracle.hash ·) .mu o σ.2) true ≤ fixed g (Moulin.Proof.Lines.Box.verdict (oldOutput o) z.2) true := by
  obtain ⟨runs, shown, live, t, log, e, e', hl, dead, unshown, I⟩ := rel
  rw [e']
  exact MoulinTracked.Signer.enter_last g o (σ.1, MoulinTracked.Signer.view runs shown.isSome live t log) z.2 ⟨runs, shown, live, t, log, e, rfl, hl, dead, unshown⟩
theorem enter (A : Adversary) :
    (game S.D S.R S.C .mu).chance A ≤ (Chain.signs (Moulin.Proof.Lines.Chain.one caps)).chance (caller A) := by
  rw [game, Chain.signs, chance_on, chance_on, lazy_rename]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Moulin.Proof.Lines.OneKey.lazy_le_cover Moulin.Proof.Lines.Box.Ora.law fun g => ?_)
  change fixed g _ true ≤ fixed g _ true
  rw [Moulin.Proof.Lines.OneKey.fixed_via' g (pull g) (fun z => by cases z <;> rfl), Moulin.Proof.Lines.OneKey.fixed_play, Moulin.Proof.Lines.OneKey.fixed_play, fixed_pure, avg_pure,
    caller, val_ask, fixed_map, Shared.Games.Lifted.fixed_sample', Shared.Gauss.Core.avg_map, key_eq]
  have : fixed g (Moulin.Proof.Lines.Box.answer (Moulin.Proof.Lines.Chain.one caps) (Chain.step (Moulin.Proof.Lines.Chain.one caps)) (.key .c32) []) =
      Moulin.Proof.Lines.keyLaw.map fun s => (some 0, [⟨.c32, s, [], none, none, ⟨[], [], []⟩⟩]) := by
    simp only [Moulin.Proof.Lines.Box.answer, Moulin.Proof.Lines.Chain.one, List.length_nil, Nat.lt_one_iff, if_true, fixed_map, Shared.Games.Lifted.fixed_sample']; rfl
  refine le_of_le_of_eq ?_ (congrArg (avg · _) this).symm
  rw [Shared.Gauss.Core.avg_map]
  refine avg_le_avg fun s _ => le_of_le_of_eq ?_ (val_serve ..).symm
  exact val_le_rel Shows (enter_last g) (fun x σ l F F' => enter_step g x σ l F F') _ _ _
    ⟨[], none, none, ⟨[], [], []⟩, [], rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, seated_empty⟩

/-! ## The caller keeps the adversary's gains -/
def entry : Layer Unit Call.Reply Output Unit Moulin.Proof.Lines.Box.Call.Reply Moulin.Proof.Lines.Box.Output where
  σ := Seats
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := .ask (.inl (.key .c32)) fun _ => .ret ((), .empty)
  host x u := up (relay x u)
  last o _ := pure (oldOutput o)
theorem entry_run (A : Adversary) : entry.run A = caller A := by
  funext i
  rw [← aside_up (caller A i)]
  refine congrArg (aside _) (congrArg (Prog.ask _) (funext fun _ => ?_))
  change (A ()).serve (fun x u => up (relay x u)) .empty >>= (fun r => pure (oldOutput r.1)) =
    up ((fun y => oldOutput y.1) <$> (A ()).serve relay .empty)
  simp only [up, map_eq_pure_bind, via_bind, via_serve]; rfl
theorem caller_keeps {A : Adversary} {v : Gains} {M : ℕ} (hv : v.Bounds Call.isOracle A) (hs : Sends Call.isOracle A M) :
    (v.under id 0).Bounds Moulin.Proof.Lines.Box.Call.isOra (caller A) ∧ Sends Moulin.Proof.Lines.Box.Call.isOra (caller A) (M + 2) := by
  have pr : entry.Profile Call.isOracle Moulin.Proof.Lines.Box.Call.isOra id := by
    rintro (z | _ | _ | _ | _ | _ | _ | _ | _ | _) s h <;> cases h
    exact ⟨up (back z <$> call (Moulin.Proof.Lines.Box.Call.ora (oldOra z))), rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  have p := Hop.passes _ _ _ _ _ _ _ _ entry _ _ id pr
  have own (c : Moulin.Proof.Lines.Box.Call → Bool) (w : ℕ) (h : ∀ x : Moulin.Proof.Lines.Box.Call, ¬ x.isOra → (c x).toNat ≤ w) :
      entry.Own Call.isOracle (onBelow c) A (w * (M + 2)) := by
    refine (Hop.owns _ _ _ _ _ _ _ _ entry _ _ A M hs).1 (fun _ => True) w ⟨fun _ => ⟨h _ Bool.false_ne_true, fun _ => trivial⟩, ?_, fun _ _ _ => trivial⟩
    rintro (_ | _ | _ | _ | _ | no | no | no | no | no) s o -
    · exact (o rfl).elim
    iterate 4 exact ⟨h _ Bool.false_ne_true, fun _ => trivial⟩
    · simp only [entry, relay]; split_ifs; exacts [⟨h _ Bool.false_ne_true, fun _ => trivial⟩, trivial]
    all_goals simp only [entry, relay]; cases Seats.seat s no; exacts [trivial, ⟨h _ Bool.false_ne_true, fun _ => trivial⟩]
  rw [← entry_run]
  exact ⟨by simpa using p.1 ⟨.empty⟩ A v _ (own _ 0 fun x h => by simp [Bool.eq_false_iff.2 h]) hv,
    by simpa using p.2.1 A _ (own _ 1 fun x _ => Bool.toNat_le _)⟩
end BlockSigner
