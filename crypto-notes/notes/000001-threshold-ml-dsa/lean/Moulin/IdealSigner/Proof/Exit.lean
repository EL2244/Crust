import Moulin.IdealSigner.Proof.Enter
import Moulin.Proof.Chain.Seed
import Moulin.Proof.Rows.Top
/-! # From the last game of the chain to the simulator -/
noncomputable section
namespace Moulin.IdealSigner
open Common Classical Function
open Moulin.Proof.Box (Ora)
open Moulin.Proof.OneKey (Cells coreHost Upper cellLaw)
open Common.Hop (under fixed_map fixed_bind fixed_pure avg_le_avg lazy_le second comp_on chance_on bind_true val val_ask val_le_rel)
open Moulin.Proof.Rows (reply)
open scoped ENNReal
set_option linter.unusedSimpArgs false

abbrev Held := (Instance × LateSeed) × State × Table
abbrev Side := Two (fun _ : Bytes => Out) Oracle.Answer
def simLaw : (z : Bytes ⊕ Oracle) → PMF (Side z) := laws (fun _ => unif Out) Oracle.law
variable (C : Caps)
def simHost (x : Call) (u : Held) : Code (x.Reply × Held) := (fun y => (y.1, u.1, y.2)) <$> simulate C u.1.1 u.1.2 x u.2
def simStart (k : Mat → PMF (Vec 6 Fq)) : Code (Unit × Held) := do
  let a ← sample (unif (Rho × Mat)); let t ← sample (k a.2); let sd ← sample (given (unif LateSeed) (·.rho = a.1))
  pure ((), ((a, t), sd), State.empty, fun _ => none)
/-- The game against the simulator, with t drawn from k A and the last step l. -/
def sim (k : Mat → PMF (Vec 6 Fq)) (l : Output → Held → Code Bool) : Game Unit Call.Reply Output :=
  Game.on simLaw (simStart k) (simHost C) l
def verdict (o : Output) (u : Held) : Code Bool := wins u.2.2.read .mu o u.2.1
def real (A : Mat) : PMF (Vec 6 Fq) := Stock.key.map (image A)

def place : Bytes ⊕ Oracle → Ora ⊕ Bytes | .inl x => .inr x | .inr z => .inl (oldOra z)
def fetch : (z : Bytes ⊕ Oracle) → Cells (place z) → Side z | .inl _, o => o | .inr z, o => back z o
variable (G : (z : Ora ⊕ Bytes) → Cells z)
def pulled (z : Bytes ⊕ Oracle) : Side z := fetch z (G (place z))
def seen (T : Table) (x : Bytes) : Out := (T x).getD (G (.inr x))
theorem read_new (T : Table) (x) : fixed (pulled G) (T.read x) = .pure (seen G T x) := by
  unfold Table.read seen; cases T x <;> rfl
theorem read_old (T : Table) (x) : fixed (fun x => G (.inr x)) (Proof.Chain.read T x) = .pure (seen G T x) := by
  unfold Proof.Chain.read seen; cases T x <;> rfl
theorem fixed_balls {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {h : Bytes → Prog Z V Out} {H : Bytes → Out}
    (e : ∀ x, fixed g (h x) = .pure (H x)) (x : Fin 16 → Bytes) : fixed g (each 16 fun l => sampleInBall <$> h (x l)) =
    fixed H (each 16 fun l => sampleInBall <$> (call (x l) : Common.P Out)) := by
  rw [← Proof.OneKey.fixed_via' g H e]; simp only [via_each, Hop.via_map, via_call]
theorem around_eq (k : Size) (τ : Proof.Box.Attempt) : (newAttempt τ).around k = Shared.Gauss.Numbers.gaussAt (Proof.Chain.width (cls k).row.d1)
    (Proof.Chain.width (cls k).row.d2) (Proof.Chain.centre (cls k).row τ) := by
  cases k <;> simp only [Attempt.around, width_eq] <;> rfl
def joined := Law.nest (coreHost (caps C)) (under Proof.Box.Ora.Ans (reply (Proof.Chain.simulate (caps C))))
def Mirrors (a : Upper × Proof.Chain.State) (u : Held) : Prop := ∃ A ω T s runs shown t₀ t set log,
  let key := shown.map fun _ : Proof.Quotient × Vec 6 Fp => ((⟨Proof.rhoOf ω, A, high T⟩ : PK), T)
  a = ((A, ω, some ⟨.c32, s, runs, shown, key, t₀⟩), ⟨A, T, shown.map fun _ => (.c32, Proof.rhoOf ω), t, set⟩) ∧
  u = ((((Proof.rhoOf ω, A), T), ω), view runs shown.isSome key t log, set) ∧ log.map Prod.snd = t.mus ∧ (shown = none → t = ⟨[], []⟩)
theorem joined_law (y : Proof.Box.Call) (a F) : avg (lawWith (fun x a => fixed G (joined C x a)) (call y) a) F =
    avg (fixed G (joined C y a)) F := by
  refine (avg_bind ..).trans ?_
  simp only [lawWith, avg_pure]; rfl
theorem ora_law (z : Oracle) (a F v) (h : fixed G (joined C (.ora (oldOra z)) a) = .pure (v, a)) :
    avg (lawWith (fun x a => fixed G (joined C x a)) (relay (.oracle z)) a) F = F (back z v, a) := by
  have : lawWith (fun x a => fixed G (joined C x a)) (relay (.oracle z)) a =
    (fixed G (joined C (.ora (oldOra z)) a)).bind fun r => .pure (back z r.1, r.2) := rfl
  rw [this, h, PMF.pure_bind, avg_pure]
theorem joined_move {x : Proof.Box.Step} (h : x ≠ .publish) (h' : ∀ u, x ≠ .use u) (A ω k t) :
    fixed G (joined C (.under 0 x) ((A, ω, some k), t)) = (fixed G (Proof.Chain.moves (caps C) (some ω) x k)).map
      fun | some r => (some r.1, (A, ω, some r.2), t) | none => (none, (A, ω, some k), t) := by
  have e : coreHost (caps C) (.under 0 x) (A, ω, some k) =
      (fun | some r => (some r.1, A, ω, some r.2) | none => (none, A, ω, some k)) <$> Proof.Chain.moves (caps C) (some ω) x k := by
    cases x with
    | publish => exact (h rfl).elim
    | use u => exact (h' u rfl).elim
    | _ => rfl
  rw [joined, Law.nest, e, serve_map, Proof.OneKey.moves_serve, fixed_map, fixed_map, fixed_map, PMF.map_comp, PMF.map_comp]
  congr 1; funext r; cases r <;> rfl
theorem joined_use (u U t) : fixed G (joined C (.under 0 (.use u)) (U, t)) =
    (fixed (fun x => G (.inr x)) (reply (Proof.Chain.simulate (caps C)) (.use u) t)).map fun r => (r.1, U, r.2) := by
  have e (t) : coreHost (caps C) (.under 0 (.use u)) t = .ask (.inl (.use u)) fun v => .ret (v, t) := rfl
  rw [joined, Law.nest, e, fixed_map, Proof.OneKey.fixed_below_ask, PMF.map_comp]; rfl

theorem exit_step (x : Call) (a u) (F F' : _ → ℝ≥0∞) (rel : Mirrors a u) (H : ∀ r a' u', Mirrors a' u' → F (r, a') ≤ F' (r, u')) :
    avg (lawWith (fun x a => fixed G (joined C x a)) (relay x) a) F ≤ avg (fixed (pulled G) (simHost C x u)) F' := by
  obtain ⟨A, ω, T, s, runs, shown, t₀, t, set, log, rfl, rfl, hl, dead⟩ := rel
  have same (r) := H r _ _ ⟨A, ω, T, s, runs, shown, t₀, t, set, log, rfl, rfl, hl, dead⟩
  have len : log.length = t.mus.length := by rw [← hl, List.length_map]
  rw [simHost, fixed_map, Shared.Gauss.Core.avg_map]
  dsimp only
  cases x with
  | oracle z =>
    rcases z with y | r | ⟨sid, sd⟩
    · have e (t) : coreHost (caps C) (.ora (.h y)) t = .ask (.inl (.f y)) fun v => .ret (v, t) := rfl
      rw [ora_law C G (.hash y) _ _ (seen G set y) (by
        simp only [oldOra, joined, Law.nest, e, fixed_map, Proof.OneKey.fixed_below_ask, reply, read_old, PMF.pure_map])]
      simp only [simulate, fixed_map, read_new, PMF.pure_map, avg_pure]; exact same _
    · have e (k) : coreHost (caps C) (.ora (.a r)) (A, ω, k) = if r = Proof.rhoOf ω then .ret (A, A, ω, k) else
        .ask (.inr (.a r)) fun o => .ret (o, A, ω, k) := rfl
      rw [ora_law C G (.expandA r) _ _ (if r = Proof.rhoOf ω then A else G (.inl (.a r))) (by
        simp only [oldOra, joined, Law.nest, e]; split_ifs <;> rfl)]
      simp only [simulate]
      by_cases c : r = Proof.rhoOf ω <;> simp only [c, if_true, if_false] <;>
        (change _ ≤ avg (PMF.pure (_, _)) _; rw [avg_pure]; exact same _)
    · rw [ora_law C G (.weights sid sd) _ _ (G (.inl (.tie sid sd))) rfl]
      change _ ≤ avg (PMF.pure (_, _)) _; rw [avg_pure]; exact same _
  | mask n sid =>
    rw [relay, joined_law, joined_move C G (x := .mask n sid) nofun nofun, Shared.Gauss.Core.avg_map]
    simp only [simulate, Proof.Chain.moves, view_starts, caps]
    by_cases h : runs.lookup n = none ∧ runs.length ≤ C.resharings ∧ (n = 0 ∨ (shown.map fun _ => ((⟨Proof.rhoOf ω, A, high T⟩ : PK), T)).isSome) <;>
      simp only [h, if_true, if_false, and_self, fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, wide, wideWidth_eq]
    · refine avg_le_avg fun m _ => H _ _ _ ⟨A, ω, T, s, runs ++ [(n, ⟨sid, m, none, none⟩)], shown, t₀, t, set, log, rfl, ?_, hl, dead⟩
      simp only [view, List.map_append]; rfl
    · exact same _
  | seed n =>
    rw [relay, joined_law, joined_move C G (x := .seed n) nofun nofun, Shared.Gauss.Core.avg_map]
    simp only [simulate, Proof.Chain.moves, view_run]
    rcases runs.lookup n with _ | ⟨rid, D, _ | w, Xi⟩ <;> simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newRun] <;> try exact same _
    have put (w) := H (some w) _ _ ⟨A, ω, T, s, _, shown, t₀, t, set, log, rfl,
      congrArg (fun σ => ((((Proof.rhoOf ω, A), T), ω), σ, set)) (view_setRun (runs := runs) n ⟨rid, D, some w, Xi⟩), hl, dead⟩
    by_cases c : n = 0 <;> simp only [c, if_true, if_false, Option.elim, fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none]
    · exact c ▸ put ω
    · exact avg_le_avg fun w _ => put w
  | sums n =>
    rw [relay, joined_law, joined_move C G (x := .sums n) nofun nofun, Shared.Gauss.Core.avg_map]
    simp only [simulate, Proof.Chain.moves, view_run]
    rcases runs.lookup n with _ | ⟨rid, D, _ | w, _ | Xi⟩ <;>
      simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newRun, Option.isSome_some, Option.isSome_none, wide, wideWidth_eq] <;> try exact same _
    exact avg_le_avg fun m _ => H _ _ _ ⟨A, ω, T, s, _, shown, t₀, t, set, log, rfl,
      congrArg (fun σ => ((((Proof.rhoOf ω, A), T), ω), σ, set)) (view_setRun n ⟨rid, D, some w, some m⟩), hl, dead⟩
  | publish =>
    have e (k : Proof.Box.KeyState) : coreHost (caps C) (.under 0 .publish) (A, ω, some k) = match k.runs.lookup 0, k.shown with
      | some { ω := some _, .. }, none => .ask (.inl (.opens k.cls (Proof.rhoOf ω))) fun
        | some T => .draw (unif Proof.Quotient) fun U => .ret (some ((true, true), Proof.Chain.raised T U), A, ω,
            some { k with shown := some (U, Proof.Chain.raised T U), live := some (⟨Proof.rhoOf ω, A, high T⟩, T) })
        | none => .ret (none, A, ω, some k)
      | _, _ => pure (none, A, ω, some k) := rfl
    have pub (key) : (view runs shown.isSome key t log).published = shown.isSome := rfl
    rw [relay, joined_law]
    simp only [joined, Law.nest, e, simulate, view_run, pub]
    rcases runs.lookup 0 with _ | ⟨rid, D, _ | w, Xi⟩ <;> rcases shown with _ | sh <;>
      simp only [Option.map_some, Option.map_none, newRun, Option.isSome_some, Option.isSome_none] <;>
      try (change avg (PMF.pure (_, _)) _ ≤ avg (PMF.pure (_, _)) _; rw [avg_pure, avg_pure]; exact same _)
    change avg ((unif Proof.Quotient).bind fun U => .pure (_, _)) _ ≤ avg ((unif Proof.Quotient).bind fun U => .pure (_, _)) _
    simp only [Shared.Gauss.Core.avg_bind', avg_pure]
    exact avg_le_avg fun U _ => H _ _ _ ⟨A, ω, T, s, runs, some _, t₀, t, set, log, rfl, rfl, hl, nofun⟩
  | block no b =>
    rw [relay, joined_law, joined_use, Shared.Gauss.Core.avg_map]
    simp only [simulate, view_makes]
    rcases shown with _ | sh
    · rw [if_neg (by simp)]; (change avg (PMF.pure (_, _)) _ ≤ avg (PMF.pure (_, _)) _; rw [avg_pure, avg_pure]; exact same _)
    simp only [reply, Proof.Chain.simulate, caps, Option.map_some, Option.isSome_some, true_and, Proof.Chain.made]
    by_cases h : t.blocks.lookup (enc no) = none ∧ t.blocks.length < C.blocks <;> simp only [h, if_true, if_false, and_self, fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, nonce_eq]
    · refine avg_le_avg fun e _ => H _ _ _ ⟨A, ω, T, s, runs, some sh, t₀, _, set, log, rfl, ?_, hl, nofun⟩
      have z (n) : modq (0 : Vec n ℤ) = 0 := funext fun _ => Int.cast_zero
      simp only [view_append, newAttempt, Prod.fst_zero, Prod.snd_zero, z]; rfl
    · exact same _
  | commit no j m rest pub =>
    have k (key) : (view runs shown.isSome key t log).key = key := rfl
    have lg (key) : (view runs shown.isSome key t log).log.length = t.mus.length := len
    rw [relay, joined_law, joined_use, Shared.Gauss.Core.avg_map]
    simp only [simulate, view_attempt, k, lg]
    rcases shown with _ | sh
    · (change avg (PMF.pure (_, _)) _ ≤ avg (PMF.pure (_, _)) _; rw [avg_pure, avg_pure]; exact same _)
    simp only [reply, Proof.Chain.simulate, caps, Option.map_some, Proof.Rows.number, kind_enc, Proof.Chain.State.pk]
    rcases t.get (enc no) j with _ | ⟨x, gn, gr, b, e, y, _ | _ | _ | _⟩ <;> simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newStage, newAttempt] <;>
      try exact same _
    have ar := around_eq no.2 ⟨x, gn, gr, b, e, y, .made⟩
    simp only [newAttempt, newStage] at ar
    by_cases h : t.mus.length < C.attempts <;> simp only [h, if_true, if_false, fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, fixed_digest (read_new G set),
      fixed_digest (read_old G set), fixed_balls (read_new G set), fixed_balls (read_old G set), ar]
    swap; · exact same _
    refine avg_le_avg fun mu _ => avg_le_avg fun o _ => avg_le_avg fun c _ => avg_le_avg fun Z _ => ?_
    have put (w) := H (some w) _ _ ⟨A, ω, T, s, runs, some sh, t₀, ⟨(t.put (enc no) j ⟨x, gn, gr, b, e, Z, .opened mu w
      ((Proof.first c).map fun l => ⟨Proof.least (cls no.2).row A (Proof.digits w rest pub) l, take 48 (o l), c l⟩)⟩).blocks, mu :: t.mus⟩,
      Proof.Chain.Cover.put set (Proof.points (cls no.2).row A mu (Proof.digits w rest pub)) o, (m, mu) :: log, rfl, rfl, congrArg _ hl, nofun⟩
    have fit (w) (τ) : State.mk (view runs true (some (⟨Proof.rhoOf ω, A, high T⟩, T)) t log).runs true (some (⟨Proof.rhoOf ω, A, high T⟩, T))
        ((view runs true (some (⟨Proof.rhoOf ω, A, high T⟩, T)) t log).setAttempt no j (newAttempt τ)).blocks w =
        view runs true (some (⟨Proof.rhoOf ω, A, high T⟩, T)) ⟨(t.put (enc no) j τ).blocks, mu :: t.mus⟩ w := by
      rw [view_setAttempt]; rfl
    simp only [← point_eq (cls no.2), ← ranked_eq (cls no.2), Option.isSome_some, Option.map_some, ← fit, newAttempt, newStage,
      Option.map_map, show firstPassing c = Proof.first c from rfl] at put ⊢
    rcases hc : Proof.first c with _ | l <;> simp only [hc, Option.elim, fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none] at put ⊢
    · exact avg_le_avg fun w _ => put w
    · exact put _
  | test no j c =>
    rw [relay, joined_law, joined_use, Shared.Gauss.Core.avg_map]
    simp only [simulate, view_attempt]
    rcases shown with _ | sh
    · obtain rfl := dead rfl; (change avg (PMF.pure (_, _)) _ ≤ avg (PMF.pure (_, _)) _; rw [avg_pure, avg_pure]; exact same _)
    simp only [reply, Proof.Chain.simulate, Option.map_some]
    rcases t.get (enc no) j with _ | ⟨x, gn, gr, b, e, y, _ | ⟨mu, w, p⟩ | _ | _⟩ <;> simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newStage, newAttempt] <;>
      try exact same _
    exact avg_le_avg fun v _ => H _ _ _ ⟨A, ω, T, s, runs, some sh, t₀, _, set, log, rfl,
      congrArg (fun σ => ((((Proof.rhoOf ω, A), T), ω), σ, set)) (view_setAttempt no j ⟨x, gn, gr, b, e, y, .gated mu w p c v⟩), hl, nofun⟩
  | release no j =>
    rw [relay, joined_law, joined_use, Shared.Gauss.Core.avg_map]
    simp only [simulate, view_attempt]
    rcases shown with _ | sh
    · obtain rfl := dead rfl; (change avg (PMF.pure (_, _)) _ ≤ avg (PMF.pure (_, _)) _; rw [avg_pure, avg_pure]; exact same _)
    simp only [reply, Proof.Chain.simulate, Option.map_some, Proof.Rows.number, kind_enc]
    rcases t.get (enc no) j with _ | ⟨x, gn, gr, b, e, y, _ | _ | ⟨mu, w, _ | p, c, v⟩ | _⟩ <;>
      simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newStage, newAttempt, newPick, rate_eq] <;> try exact same _
    by_cases hc : p.c = c <;> simp only [hc, if_true, if_false, fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none]
    · exact avg_le_avg fun v _ => H _ _ _ ⟨A, ω, T, s, runs, some sh, t₀, _, set, log, rfl,
        congrArg (fun σ => ((((Proof.rhoOf ω, A), T), ω), σ, set)) (view_setAttempt no j ⟨x, gn, gr, b, e, y, .done⟩), hl, nofun⟩
    · exact same _
theorem exit_last (o : Output) (a u) (rel : Mirrors a u) :
    fixed (fun x => G (.inr x)) (Proof.Chain.ending (Proof.OneKey.claim (oldOutput o)) a.2) true ≤ fixed (pulled G) (verdict o u) true := by
  obtain ⟨A, ω, T, s, runs, shown, t₀, t, set, log, rfl, rfl, hl, -⟩ := rel
  rw [verdict, fixed_wins (read_new G set)]
  rcases shown with _ | sh
  · exact (PMF.pure_apply_of_ne false true (by decide)).trans_le zero_le
  have e : fixed (fun x => G (.inr x)) (Proof.Chain.ending (Proof.OneKey.claim (oldOutput o))
      ⟨A, T, some (.c32, Proof.rhoOf ω), t, set⟩) = .pure (decide ((∃ f ∈ (Proof.OneKey.claim (oldOutput o)).1,
        okAt (seen G set) ⟨Proof.rhoOf ω, A, high T⟩ f.1 f.2 ∧ muAt (seen G set) ⟨Proof.rhoOf ω, A, high T⟩ f.1 ∉ t.mus) ∨
        ∃ x ∈ (Proof.OneKey.claim (oldOutput o)).2, Proof.Box.Finds A T x)) := by
    rcases h : (Proof.OneKey.claim (oldOutput o)).1 with _ | f <;>
      simp [Proof.Chain.ending, h, Proof.Box.forges, Proof.Chain.State.pk, fixed_bind, fixed_pure, fixed_verify (read_old G set),
        fixed_digest (read_old G set), fixed_ok, fixed_mu, PMF.pure_map] <;> rfl
  refine le_of_eq_of_le (congrArg (· true) e) (pure_le fun w => le_of_eq ?_)
  rw [decide_eq_true, PMF.pure_apply_self]
  refine ⟨_, rfl, w.imp (fun ⟨f, hf, ok, new⟩ => ?_) fun ⟨x, hx, v⟩ => ?_⟩
  · simp only [Proof.OneKey.claim, oldOutput, Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff] at hf
    obtain ⟨_, ⟨f', ⟨hf, few⟩, rfl⟩, e⟩ := hf
    obtain rfl : f' = f := by simpa using e
    exact ⟨f', hf, ⟨ok, of_decide_eq_true few⟩, fun c => new (hl ▸ c)⟩
  · simp only [Proof.OneKey.claim, oldOutput, List.mem_map, List.mem_filter] at hx
    obtain ⟨_, ⟨⟨y, hy, rfl⟩, -⟩, rfl⟩ := hx
    exact ⟨y, hy, v⟩
instance (z : Ora ⊕ Bytes) : Countable (Cells z) := by rcases z with z | z <;> infer_instance
instance (z : Bytes ⊕ Oracle) : Countable (Side z) := by rcases z with z | (_ | _ | _) <;> infer_instance
theorem lazy_place {β : Type} (p : Code β) : lazy simLaw p (fun _ => none) =
    lazy cellLaw (p.via fun z => fetch z <$> call (place z)) fun _ => none :=
  (Hop.tables.1 _ _ _ _ _ _ _ place fetch p
    (by rintro (_ | _) (_ | _) h; exacts [congrArg _ (Sum.inr.inj h), (nomatch h), (nomatch h), congrArg _ (oldOra_inj (Sum.inl.inj h))])
    fun z => by rcases z with _ | (_ | _ | _) <;> exact PMF.map_id _).symm
theorem lazy_mul {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool} (c : ℝ≥0∞)
    (h : ∀ g, fixed g p true ≤ c * fixed g p' true) : lazy ν p (fun _ => none) true ≤ c * lazy ν p' (fun _ => none) true := by
  have := lazy_le ν p p' (pure false) c 0 fun g => le_add_right (le_add_right (h g))
  rwa [lazy_pure, PMF.pure_apply_of_ne false true (by decide), add_zero, add_zero] at this
theorem exit (A : Adversary) : (Proof.Rows.plain (caps C) fun A => Proof.keyLaw.map (image A)).chance
    ((Proof.Chain.toCore (caps C)).run (caller A)) ≤ (1 + 1 / 2 ^ 180) * (sim C real verdict).chance A := by
  have left : (Proof.Rows.plain (caps C) fun A => Proof.keyLaw.map (image A)).chance ((Proof.Chain.toCore (caps C)).run (caller A)) =
      (lazy cellLaw (.draw (unif Mat) fun M => .draw (Proof.keyLaw.map (image M)) fun T => .draw (unif Proof.Omega) fun ω =>
        Hop.play (pure ((), (M, ω, none), Proof.Chain.State.start M T)) (joined C)
          (fun o t => second (Proof.Chain.ending (Proof.OneKey.claim o) t.2)) (caller A)) (fun _ => none) true).toReal :=
    (comp_on ..).trans (chance_on ..)
  rw [left, sim, chance_on, lazy_place, ← ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 180 by positivity), ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)) ?_
  refine lazy_mul cellLaw _ fun G => ?_
  rw [Proof.OneKey.fixed_via' G (pulled G) (fun z => by rcases z with _ | (_ | _ | _) <;> rfl), Proof.OneKey.fixed_play]
  simp only [fixed, bind_true, Proof.OneKey.fixed_play, fixed_pure, avg_pure, simStart, fixed_bind, Shared.Games.Lifted.fixed_sample',
    Shared.Gauss.Core.avg_bind', Shared.Gauss.Core.avg_prod, real, key_eq]
  rw [Shared.Gauss.Core.avg_comm (unif Rho), ← Shared.Gauss.Core.avg_mul]
  refine avg_le_avg fun M _ => ?_
  rw [Shared.Gauss.Core.avg_comm (unif Rho), ← Shared.Gauss.Core.avg_mul]
  refine avg_le_avg fun T _ => le_trans (avg_le_avg fun ω _ => ?_) (Proof.Seed.mean_le fun rho ω =>
    val (fun x s => fixed (pulled G) (simHost C x s)) (fun a s => fixed (pulled G) (verdict a s) true) (A ())
      ((((rho, M), T), ω), State.empty, fun _ => none))
  rw [caller, val_ask]
  change avg (PMF.pure (_, _)) _ ≤ _
  rw [avg_pure, val_via]
  simp only [Proof.OneKey.fixed_second']
  exact val_le_rel Mirrors (exit_last G) (fun x a u F F' => exit_step C G x a u F F') _ _ _
    ⟨M, ω, T, 0, [], none, ⟨[], []⟩, ⟨[], []⟩, fun _ => none, [], rfl, rfl, rfl, fun _ => rfl⟩
end Moulin.IdealSigner
