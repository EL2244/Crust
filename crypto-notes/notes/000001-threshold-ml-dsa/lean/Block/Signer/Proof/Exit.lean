import Block.Signer.Proof.Enter
/-! # From the last game of the chain to the simulator -/
noncomputable section
namespace BlockSigner
open Common Moulin Classical Function
open IdealSigner (Oracle Run Stage Attempt wide Output ValidKey Fresh Table Code width Instance fixed_digest fixed_verify val_via
  modq_shift okAt muAt fixed_ok fixed_mu pure_le up aside_up Side simLaw real fixed_balls lazy_mul Written write_ne digest_length calls_read
  left random_law rom_pr aside_then lazy_aside pure_true rom_map length_pk Fixed plainH seenH read_at seen_free ok_iff mu_eq fixed_left ok_free
  pkOf Rare rare_of Log Met logs check fixed_check watched mark law_flat)
open MoulinTracked.Signer (newRun newStage newAttempt newPick lines18 Widths oldOra back oldOutput wideWidth_eq key_eq width_eq
  fetch pulled seen read_new read_old core_move core_publish lazy_place)
open Moulin.Proof.Lines.Box (Ora)
open Moulin.Proof.Lines.OneKey (Cells coreHost Upper cellLaw)
open Common.Hop (under fixed_map fixed_bind fixed_pure avg_le_avg lazy_le second comp_on chance_on bind_true val val_ask val_le_rel)
open Chain (reply)
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
attribute [local instance] lines18 widthsOf
variable [S : Setting]

abbrev Held := (Instance × LateSeed) × State × Table
def simHost (x : Call) (u : Held) : Code (x.Reply × Held) := (fun y => (y.1, u.1, y.2)) <$> simulate S.D S.R S.C u.1.1 u.1.2 x u.2
def simStart (k : Mat → PMF (Vec 6 Fq)) : Code (Unit × Held) := do
  let a ← sample (unif (Rho × Mat)); let t ← sample (k a.2); let sd ← sample (given (unif LateSeed) (·.rho = a.1))
  pure ((), ((a, t), sd), State.empty, fun _ => none)
/-- The game against the simulator, with t drawn from k A and the last step l. -/
def sim (k : Mat → PMF (Vec 6 Fq)) (l : Output → Held → Code Bool) : Game Unit Call.Reply Output :=
  Game.on simLaw (simStart k) simHost l
def verdict (o : Output) (u : Held) : Code Bool := wins u.2.2.read .mu o u.2.1

variable (G : (z : Ora ⊕ Bytes) → Cells z)
theorem around_eq (k : Params) (τ : Moulin.Proof.Lines.Box.Attempt) : around k (newAttempt τ) = Shared.Gauss.Numbers.gaussAt
    (Moulin.Proof.Lines.Chain.width k.old.d1) (Moulin.Proof.Lines.Chain.width k.old.d2) (Moulin.Proof.Lines.Chain.centre k.old τ) := rfl
def joined := Law.nest (coreHost caps) (under Moulin.Proof.Lines.Box.Ora.Ans (reply (Chain.simulate caps)))
def Mirrors (a : Seats × Upper × Moulin.Proof.Lines.Chain.State) (u : Held) : Prop := ∃ A ω T s runs shown t₀ t set log,
  let key := shown.map fun _ : Moulin.Proof.Lines.Quotient × Vec 6 Fp => ((⟨Moulin.Proof.Lines.rhoOf ω, A, high T⟩ : PK), T)
  a.2 = ((A, ω, some ⟨.c32, s, runs, shown, key, t₀⟩), ⟨A, T, shown.map fun _ => (.c32, Moulin.Proof.Lines.rhoOf ω), t, set⟩) ∧
  u = ((((Moulin.Proof.Lines.rhoOf ω, A), T), ω), view runs shown.isSome key t log a.1, set) ∧ log.map Prod.snd = t.mus ∧ (shown = none → t = ⟨[], [], []⟩) ∧ Seated a.1 t
theorem joined_ora (z : Oracle) (a v) (h : fixed G (joined (.ora (oldOra z)) a) = .pure (v, a)) (f : Seats) (F) :
    avg (lawWith (fun x a => fixed G (joined x a)) (relay (.oracle z) f) a) F = F ((back z v, f), a) :=
  (law_mapped ..).trans (by rw [h, avg_pure])
theorem joined_move {x : Moulin.Proof.Lines.Box.Step} (h : x ≠ .publish) (h' : ∀ u, x ≠ .use u) (A ω k t) :
    fixed G (joined (.under 0 x) ((A, ω, some k), t)) = (fixed G (Moulin.Proof.Lines.Chain.moves caps (some ω) x k)).map
      fun | some r => (some r.1, (A, ω, some r.2), t) | none => (none, (A, ω, some k), t) := by
  have e := core_move caps h h' A ω k
  rw [joined, Law.nest, e, serve_map, Moulin.Proof.Lines.OneKey.moves_serve, fixed_map, fixed_map, fixed_map, PMF.map_comp, PMF.map_comp]
  congr 1; funext r; cases r <;> rfl
theorem joined_use (u U t) : fixed G (joined (.under 0 (.use u)) (U, t)) =
    (fixed (fun x => G (.inr x)) (reply (Chain.simulate caps) (.use u) t)).map fun r => (r.1, U, r.2) := by
  have e (t) : coreHost caps (.under 0 (.use u)) t = .ask (.inl (.use u)) fun v => .ret (v, t) := rfl
  rw [joined, Law.nest, e, fixed_map, Moulin.Proof.Lines.OneKey.fixed_below_ask, PMF.map_comp]; rfl

theorem exit_step (x : Call) (a u) (F F' : _ → ℝ≥0∞) (rel : Mirrors a u) (H : ∀ r a' u', Mirrors a' u' → F (r, a') ≤ F' (r, u')) :
    avg ((lawWith (fun x a => fixed G (joined x a)) (relay x a.1) a.2).map fun y => (y.1.1, y.1.2, y.2)) F ≤
      avg (fixed (pulled G) (simHost x u)) F' := by
  obtain ⟨files, a⟩ := a
  dsimp only [Mirrors] at rel
  obtain ⟨A, ω, T, s, runs, shown, t₀, t, set, log, rfl, rfl, hl, dead, I⟩ := rel
  have same (r) := H r (files, _) _ ⟨A, ω, T, s, runs, shown, t₀, t, set, log, rfl, rfl, hl, dead, I⟩
  have len : log.length = t.mus.length := by rw [← hl, List.length_map]
  rw [simHost, fixed_map, Shared.Gauss.Core.avg_map, Shared.Gauss.Core.avg_map]
  dsimp only at same ⊢
  cases x with
  | oracle z =>
    rcases z with y | r | ⟨sid, sd⟩
    · have e (t) : coreHost caps (.ora (.h y)) t = .ask (.inl (.f y)) fun v => .ret (v, t) := rfl
      rw [joined_ora G (.hash y) _ (seen G set y) (by
        simp only [oldOra, joined, Law.nest, e, fixed_map, Moulin.Proof.Lines.OneKey.fixed_below_ask, reply, read_old, PMF.pure_map])]
      simp only [simulate, fixed_map, read_new, PMF.pure_map, avg_pure]; exact same _
    · have e (k) : coreHost caps (.ora (.a r)) (A, ω, k) = if r = Moulin.Proof.Lines.rhoOf ω then .ret (A, A, ω, k) else
        .ask (.inr (.a r)) fun o => .ret (o, A, ω, k) := rfl
      rw [joined_ora G (.expandA r) _ (if r = Moulin.Proof.Lines.rhoOf ω then A else G (.inl (.a r))) (by
        simp only [oldOra, joined, Law.nest, e]; split_ifs <;> rfl)]
      simp only [simulate]
      by_cases c : r = Moulin.Proof.Lines.rhoOf ω <;> simp only [c, if_true, if_false] <;>
        (change _ ≤ avg (PMF.pure (_, _)) _; rw [avg_pure]; exact same _)
    · rw [joined_ora G (.weights sid sd) _ (G (.inl (.tie sid sd))) rfl]
      change _ ≤ avg (PMF.pure (_, _)) _; rw [avg_pure]; exact same _
  | mask n sid =>
    refine le_of_eq_of_le (law_mapped ..) ?_
    rw [joined_move G (x := .mask n sid) nofun nofun, Shared.Gauss.Core.avg_map]
    simp only [simulate, Moulin.Proof.Lines.Chain.moves, view_starts, caps]
    by_cases h : runs.lookup n = none ∧ runs.length ≤ S.C.resharings ∧ (n = 0 ∨ (shown.map fun _ => ((⟨Moulin.Proof.Lines.rhoOf ω, A, high T⟩ : PK), T)).isSome) <;>
      simp only [h, if_true, if_false, and_self, fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, wide, wideWidth_eq]
    · refine avg_le_avg fun m _ => H _ _ _ ⟨A, ω, T, s, runs ++ [(n, ⟨sid, m, none, none⟩)], shown, t₀, t, set, log, rfl, ?_, hl, dead, I⟩
      simp only [view, List.map_append]; rfl
    · exact same _
  | seed n =>
    refine le_of_eq_of_le (law_mapped ..) ?_
    rw [joined_move G (x := .seed n) nofun nofun, Shared.Gauss.Core.avg_map]
    simp only [simulate, Moulin.Proof.Lines.Chain.moves, view_run]
    rcases runs.lookup n with _ | ⟨rid, D, _ | w, Xi⟩ <;> simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newRun] <;> try exact same _
    have put (w) := H (some w) (files, _) _ ⟨A, ω, T, s, _, shown, t₀, t, set, log, rfl,
      congrArg (fun σ => ((((Moulin.Proof.Lines.rhoOf ω, A), T), ω), σ, set)) (view_setRun (runs := runs) n ⟨rid, D, some w, Xi⟩), hl, dead, I⟩
    by_cases c : n = 0 <;> simp only [c, if_true, if_false, Option.elim, fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none]
    · exact c ▸ put ω
    · exact avg_le_avg fun w _ => put w
  | sums n =>
    refine le_of_eq_of_le (law_mapped ..) ?_
    rw [joined_move G (x := .sums n) nofun nofun, Shared.Gauss.Core.avg_map]
    simp only [simulate, Moulin.Proof.Lines.Chain.moves, view_run]
    rcases runs.lookup n with _ | ⟨rid, D, _ | w, _ | Xi⟩ <;>
      simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newRun, Option.isSome_some, Option.isSome_none, wide, wideWidth_eq] <;> try exact same _
    exact avg_le_avg fun m _ => H _ _ _ ⟨A, ω, T, s, _, shown, t₀, t, set, log, rfl,
      congrArg (fun σ => ((((Moulin.Proof.Lines.rhoOf ω, A), T), ω), σ, set)) (view_setRun n ⟨rid, D, some w, some m⟩), hl, dead, I⟩
  | publish =>
    have e := core_publish caps A ω
    have pub (key) : (view runs shown.isSome key t log files).published = shown.isSome := rfl
    refine le_of_eq_of_le (law_mapped ..) ?_
    simp only [joined, Law.nest, e, simulate, view_run, pub]
    rcases runs.lookup 0 with _ | ⟨rid, D, _ | w, Xi⟩ <;> rcases shown with _ | sh <;>
      simp only [Option.map_some, Option.map_none, newRun, Option.isSome_some, Option.isSome_none] <;>
      try (change avg (PMF.pure (_, _)) _ ≤ avg (PMF.pure (_, _)) _; rw [avg_pure, avg_pure]; exact same _)
    change avg ((unif Moulin.Proof.Lines.Quotient).bind fun U => .pure (_, _)) _ ≤ avg ((unif Moulin.Proof.Lines.Quotient).bind fun U => .pure (_, _)) _
    simp only [Shared.Gauss.Core.avg_bind', avg_pure]
    exact avg_le_avg fun U _ => H _ _ _ ⟨A, ω, T, s, runs, some _, t₀, t, set, log, rfl, rfl, hl, nofun, I⟩
  | coin no =>
    by_cases ok : files.seat no = none ∧ no.2 ∈ S.D.sets
    swap
    · rw [relay, if_neg ok, simulate, if_neg fun c => ?_]
      · (change avg (PMF.pure (_, _)) _ ≤ avg (PMF.pure (_, _)) _; rw [avg_pure, avg_pure]; exact same _)
      rcases e : files.seat no with _ | n
      exacts [ok ⟨e, c.2.2.1⟩, view_drawn I e c]
    rw [relay, if_pos ok]
    refine le_of_eq_of_le (law_mapped ..) ?_
    rw [joined_use, Shared.Gauss.Core.avg_map]
    simp only [simulate, view_draws I ok.1 ok.2]
    rcases shown with _ | sh
    · rw [if_neg (by simp)]; (change avg (PMF.pure (_, _)) _ ≤ avg (PMF.pure (_, _)) _; rw [avg_pure, avg_pure]; exact same _)
    simp only [reply, Chain.simulate, Option.map_some, Option.isSome_some, true_and]
    by_cases h : Chain.Draws caps t (files.next no.2) <;> simp only [h, if_true, if_false, and_self, fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none]
    · exact avg_le_avg fun p _ => H _ _ _ ⟨A, ω, T, s, runs, some sh, t₀, _, set, log, rfl,
        congrArg (fun σ => ((((Moulin.Proof.Lines.rhoOf ω, A), T), ω), σ, set)) (took I ok.1 ok.2 p).2.symm, hl, nofun,
        (took (runs := runs) (shown := false) (key := none) (log := log) I ok.1 ok.2 p).1⟩
    · exact same _
  | block no file b =>
    rcases e : files.seat no with _ | n
    · rw [relay, e, simulate, (view_off I e).1]; (change avg (PMF.pure (_, _)) _ ≤ avg (PMF.pure (_, _)) _; rw [avg_pure, avg_pure]; exact same _)
    rw [relay, e, Option.elim]
    refine le_of_eq_of_le (law_mapped ..) ?_
    rw [joined_use, Shared.Gauss.Core.avg_map]
    simp only [simulate, view_makes I e, view_coin I e]
    rcases shown with _ | sh
    · obtain rfl := dead rfl; (change avg (PMF.pure (_, _)) _ ≤ avg (PMF.pure (_, _)) _; rw [avg_pure, avg_pure]; exact same _)
    simp only [reply, Chain.simulate, Moulin.Proof.Lines.Chain.simulate, caps, Option.map_some, Option.isSome_some, true_and, Moulin.Proof.Lines.Chain.made]
    rcases t.drawn.lookup n with _ | p
    · (change avg (PMF.pure (_, _)) _ ≤ avg (PMF.pure (_, _)) _; rw [avg_pure, avg_pure]; exact same _)
    by_cases h : t.blocks.lookup n = none ∧ t.blocks.length < S.C.blocks S.D <;> simp only [h, if_true, if_false, and_self, fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none]
    · refine avg_le_avg fun u _ => H _ _ _ ⟨A, ω, T, s, runs, some sh, t₀, _, set, log, rfl, ?_, hl, nofun,
        (made (runs := runs) (shown := false) (key := none) (log := log) I e _ _).1⟩
      have z (n) : modq (0 : Vec n ℤ) = 0 := funext fun _ => Int.cast_zero
      refine congrArg (fun σ => ((((Moulin.Proof.Lines.rhoOf ω, A), T), ω), σ, set)) (Eq.trans ?_ (made I e file _).2.symm)
      simp only [newAttempt, Prod.fst_zero, Prod.snd_zero, z]; rfl
    · exact same _
  | commit no j m rest pub =>
    have k (key) : (view runs shown.isSome key t log files).key = key := rfl
    have lg (key) : (view runs shown.isSome key t log files).log.length = t.mus.length := len
    have fl (key) : (view runs shown.isSome key t log files).files = files.files := rfl
    rcases e : files.seat no with _ | n
    · rw [relay, e, simulate, (view_off I e).2, k]
      rcases shown with _ | sh <;> (change avg (PMF.pure (_, _)) _ ≤ avg (PMF.pure (_, _)) _; rw [avg_pure, avg_pure]; exact same _)
    rw [relay, e, Option.elim]
    refine le_of_eq_of_le (law_mapped ..) ?_
    rw [joined_use, Shared.Gauss.Core.avg_map]
    simp only [simulate, view_attempt I e, k, lg, fl]
    rcases shown with _ | sh
    · (change avg (PMF.pure (_, _)) _ ≤ avg (PMF.pure (_, _)) _; rw [avg_pure, avg_pure]; exact same _)
    simp only [reply, Chain.simulate, caps, Option.map_some, Chain.number, Nat.unpair_pair, rowOf_seat I e, Moulin.Proof.Lines.Chain.State.pk]
    rcases t.get n j with _ | ⟨x, gn, gr, b, e', y, _ | _ | _ | _⟩ <;> simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newStage, newAttempt] <;>
      try exact same _
    have ar := around_eq no.2 ⟨x, gn, gr, b, e', y, .made⟩
    simp only [newAttempt, newStage] at ar
    by_cases h : t.mus.length < S.C.attempts <;> simp only [h, if_true, if_false, fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, fixed_digest (read_new G set),
      fixed_digest (read_old G set), fixed_balls (read_new G set), fixed_balls (read_old G set), ar]
    swap; · exact same _
    refine avg_le_avg fun mu _ => avg_le_avg fun o _ => avg_le_avg fun c _ => avg_le_avg fun Z _ => ?_
    have put (w) := H (some w) (files, _) _ ⟨A, ω, T, s, runs, some sh, t₀, ⟨(t.put n j ⟨x, gn, gr, b, e', Z, .opened mu w
      (Chain.chosen (Encodable.encode (files.files no)) A (Moulin.Proof.Lines.digits w rest pub) (fun j => take 48 (o j)) c)⟩).blocks, mu :: t.mus, t.drawn⟩,
      Chain.written set (Encodable.encode (files.files no)) A mu (Moulin.Proof.Lines.digits w rest pub) o, (m, mu) :: log, rfl, rfl, congrArg _ hl, nofun, I.put ..⟩
    have fit (w) (τ) : { (view runs true (some (⟨Moulin.Proof.Lines.rhoOf ω, A, high T⟩, T)) t log files).setAttempt no j (newAttempt τ) with log := w } =
        view runs true (some (⟨Moulin.Proof.Lines.rhoOf ω, A, high T⟩, T)) ⟨(t.put n j τ).blocks, mu :: t.mus, t.drawn⟩ w files := by
      rw [view_setAttempt I e]; rfl
    have pk (w) : (Chain.chosen (Encodable.encode (files.files no)) A w (fun j => take 48 (o j)) c).map newPick =
        if Repeats S.D (moved S.D S.R (files.files no) A w) then none else
          (firstPassing c).map fun l => ⟨ranked (moved S.D S.R (files.files no) A w) l, take 48 (o l), c l⟩ := by
      simp only [Chain.chosen, refuses_eq, offset_eq]; split_ifs
      · rfl
      · rw [Option.map_map]; rfl
    have wr (w) : Chain.written set (Encodable.encode (files.files no)) A mu w o =
        if Repeats S.D (moved S.D S.R (files.files no) A w) then set else
          Table.write set (point (moved S.D S.R (files.files no) A w) mu) o := by
      simp only [Chain.written, refuses_eq, point_eq]; rfl
    simp only [Option.isSome_some, Option.map_some, ← fit, newAttempt, newStage, pk] at put ⊢
    simp only [show firstPassing c = Moulin.Proof.Lines.first c from rfl] at put ⊢
    rcases hc : Moulin.Proof.Lines.first c with _ | l <;> simp only [hc, Option.elim, fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none] at put ⊢
    · exact avg_le_avg fun w _ => (put w).trans_eq (by rw [wr]; rfl)
    · exact (put _).trans_eq (by rw [wr]; rfl)
  | test no j c =>
    rcases e : files.seat no with _ | n
    · rw [relay, e, simulate, (view_off I e).2]; (change avg (PMF.pure (_, _)) _ ≤ avg (PMF.pure (_, _)) _; rw [avg_pure, avg_pure]; exact same _)
    rw [relay, e, Option.elim]
    refine le_of_eq_of_le (law_mapped ..) ?_
    rw [joined_use, Shared.Gauss.Core.avg_map]
    simp only [simulate, view_attempt I e]
    rcases shown with _ | sh
    · obtain rfl := dead rfl; (change avg (PMF.pure (_, _)) _ ≤ avg (PMF.pure (_, _)) _; rw [avg_pure, avg_pure]; exact same _)
    simp only [reply, Chain.simulate, Moulin.Proof.Lines.Chain.simulate, Option.map_some]
    rcases t.get n j with _ | ⟨x, gn, gr, b, e', y, _ | ⟨mu, w, p⟩ | _ | _⟩ <;> simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newStage, newAttempt] <;>
      try exact same _
    exact avg_le_avg fun v _ => H _ _ _ ⟨A, ω, T, s, runs, some sh, t₀, _, set, log, rfl,
      congrArg (fun σ => ((((Moulin.Proof.Lines.rhoOf ω, A), T), ω), σ, set)) (view_setAttempt I e j ⟨x, gn, gr, b, e', y, .gated mu w p c v⟩), hl, nofun, I.put ..⟩
  | release no j =>
    rcases e : files.seat no with _ | n
    · rw [relay, e, simulate, (view_off I e).2]; (change avg (PMF.pure (_, _)) _ ≤ avg (PMF.pure (_, _)) _; rw [avg_pure, avg_pure]; exact same _)
    rw [relay, e, Option.elim]
    refine le_of_eq_of_le (law_mapped ..) ?_
    rw [joined_use, Shared.Gauss.Core.avg_map]
    simp only [simulate, view_attempt I e]
    rcases shown with _ | sh
    · obtain rfl := dead rfl; (change avg (PMF.pure (_, _)) _ ≤ avg (PMF.pure (_, _)) _; rw [avg_pure, avg_pure]; exact same _)
    simp only [reply, Chain.simulate, Moulin.Proof.Lines.Chain.simulate, Option.map_some, Chain.number, rowOf_seat I e]
    rcases t.get n j with _ | ⟨x, gn, gr, b, e', y, _ | _ | ⟨mu, w, _ | p, c, v⟩ | _⟩ <;>
      simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newStage, newAttempt, newPick, rate_eq] <;> try exact same _
    by_cases hc : p.c = c <;> simp only [hc, if_true, if_false, fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none]
    · exact avg_le_avg fun v _ => H _ _ _ ⟨A, ω, T, s, runs, some sh, t₀, _, set, log, rfl,
        congrArg (fun σ => ((((Moulin.Proof.Lines.rhoOf ω, A), T), ω), σ, set)) (view_setAttempt I e j ⟨x, gn, gr, b, e', y, .done⟩), hl, nofun, I.put ..⟩
    · exact same _
theorem exit_last (o : Output) (a u) (rel : Mirrors a u) :
    fixed (fun x => G (.inr x)) (Moulin.Proof.Lines.Chain.ending (Moulin.Proof.Lines.OneKey.claim (oldOutput o)) a.2.2) true ≤ fixed (pulled G) (verdict o u) true := by
  obtain ⟨A, ω, T, s, runs, shown, t₀, t, set, log, e, rfl, hl, dead, I⟩ := rel
  exact MoulinTracked.Signer.exit_last G o a.2 _ ⟨A, ω, T, s, runs, shown, t₀, t, set, log, e, rfl, hl, dead⟩
theorem exit (A : Adversary) : (Chain.plain caps fun A => Moulin.Proof.Lines.keyLaw.map (image A)).chance
    ((Moulin.Proof.Lines.Chain.toCore caps).run (caller A)) ≤ (1 + 1 / 2 ^ 180) * (sim real verdict).chance A := by
  have left : (Chain.plain caps fun A => Moulin.Proof.Lines.keyLaw.map (image A)).chance ((Moulin.Proof.Lines.Chain.toCore caps).run (caller A)) =
      (lazy cellLaw (.draw (unif Mat) fun M => .draw (Moulin.Proof.Lines.keyLaw.map (image M)) fun T => .draw (unif Moulin.Proof.Lines.Omega) fun ω =>
        Hop.play (pure ((), (M, ω, none), Moulin.Proof.Lines.Chain.State.start M T)) joined
          (fun o t => second (Moulin.Proof.Lines.Chain.ending (Moulin.Proof.Lines.OneKey.claim o) t.2)) (caller A)) (fun _ => none) true).toReal :=
    (comp_on ..).trans (chance_on ..)
  rw [left, sim, chance_on, lazy_place, ← ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 180 by positivity), ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)) ?_
  refine lazy_mul cellLaw _ fun G => ?_
  rw [Moulin.Proof.Lines.OneKey.fixed_via' G (pulled G) (fun z => by rcases z with _ | (_ | _ | _) <;> rfl), Moulin.Proof.Lines.OneKey.fixed_play]
  simp only [fixed, bind_true, Moulin.Proof.Lines.OneKey.fixed_play, fixed_pure, avg_pure, simStart, fixed_bind, Shared.Games.Lifted.fixed_sample',
    Shared.Gauss.Core.avg_bind', Shared.Gauss.Core.avg_prod, real, key_eq]
  rw [Shared.Gauss.Core.avg_comm (unif Rho), ← Shared.Gauss.Core.avg_mul]
  refine avg_le_avg fun M _ => ?_
  rw [Shared.Gauss.Core.avg_comm (unif Rho), ← Shared.Gauss.Core.avg_mul]
  refine avg_le_avg fun T _ => le_trans (avg_le_avg fun ω _ => ?_) (Moulin.Proof.Lines.Seed.mean_le fun rho ω =>
    val (fun x s => fixed (pulled G) (simHost x s)) (fun a s => fixed (pulled G) (verdict a s) true) (A ())
      ((((rho, M), T), ω), State.empty, fun _ => none))
  rw [caller, val_ask]
  change avg (PMF.pure (_, _)) _ ≤ _
  rw [avg_pure, val_serve]
  simp only [Moulin.Proof.Lines.OneKey.fixed_second']
  exact val_le_rel Mirrors (exit_last G) (fun x a u F F' => exit_step G x a u F F') _ _ _
    ⟨M, ω, T, 0, [], none, ⟨[], [], []⟩, ⟨[], [], []⟩, fun _ => none, [], rfl, rfl, rfl, fun _ => rfl, seated_empty⟩
end BlockSigner
