import Refine.Yedoma.Proof.Party.Sub
import Refine.Yedoma.Proof.Party.Fixed
/-! # The second invariant of a holder -/
namespace Refine.Yedoma.PartyProof
open Aeneas Aeneas.Std Rust yedoma
open Sign (Script Viewed)
variable [X : Engine] {E : Sight} {h : Holder}

/-- The invariant apart from the run in work. -/
structure Calm (h : Holder) : Prop where
  limits : h.limits.hints.val = 55
  named : (∀ x ∈ h.pool.attempts, x.low.origin.Names h.p) ∧ ∀ x ∈ h.pool.gates, x.item.origin.Names h.p
  work : ∀ w ∈ h.work, ∃ U, Order.Sets h.p U w.order.online
  approved : ∀ y ∈ h.approved, h.p.approval ∧ y.1 = tagOf (y.2.runName h.G.kid h.keys.name)
/-- The attempts that have left ready are those of the request r. -/
def Under (P : Pool) (r : Request) : Prop := ∀ x ∈ P.attempts, x.started → x.name ∈ r.attempts
theorem calm (T : h.Tied) : Calm h := ⟨T.limits, T.named, T.work, T.approved⟩
theorem Calm.sub (C : Calm h) {P : Pool} (s : Sub h.pool P) : Calm { h with pool := P } :=
  ⟨C.limits, ⟨fun x hx => C.named.1 x (s.1 x hx), fun x hx => by obtain ⟨y, hy, e⟩ := s.2 x hx; exact e ▸ C.named.2 y hy⟩, C.work, C.approved⟩
theorem Calm.close (C : Calm h) : h.close.Tied :=
  have D := C.sub (sub_closeRun h.pool)
  ⟨D.limits, D.named, fun x hx st => by simp [closeRun_idle _ x hx] at st, D.work, D.approved, fun _ e => nomatch e⟩
theorem _root_.Refine.Yedoma.Flight.Tied.sub {f : Flight} (F : f.Tied h) {h' : Holder} (s : h'.share = h.share) (k : h'.keys = h.keys)
    (a : ∀ x ∈ h'.pool.attempts, x.started → x ∈ h.pool.attempts) : f.Tied h' := by
  obtain ⟨facts, v, hv, at'⟩ := F.view
  exact ⟨by unfold Holder.G; rw [s, k]; exact F.name, by unfold Holder.p; rw [s]; exact F.script,
    facts, v, by unfold Holder.G; rw [s]; exact hv, fun x hx st => at' x (a x hx st) st⟩
omit X in
theorem facts_at {P : Pool} : ∀ {places facts}, List.mapM P.facts places = some facts → ∀ k ∈ places, ∀ y ∈ P.attempts[k]?,
    ∃ i : ℕ, ((places.filterMap (P.attempts[·]?)).map (·.name))[i]? = some y.name ∧ ∃ z ∈ facts[i]?, Facts.Of z y
  | [], _, _, _, m, _, _ => by cases m
  | j :: l, facts, e, k, m, y, hy => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨z, ez, rest, er, rfl⟩ := e
    simp only [Pool.facts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ez
    obtain ⟨a, ea, _, -, _, -, rfl⟩ := ez
    rw [List.filterMap_cons_some ea]
    rcases List.mem_cons.1 m with rfl | m
    · cases ea.symm.trans hy
      exact ⟨0, rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨i, h1, h2⟩ := facts_at er k m y hy
      exact ⟨i + 1, h1, h2⟩
theorem tied_sub (T : h.Tied) {P : Pool} (s : Sub h.pool P) : Holder.Tied { h with pool := P } :=
  have D := (calm T).sub s
  ⟨D.limits, D.named, fun x hx => T.started x (s.1 x hx), D.work, D.approved, fun f hf => (T.flight f hf).sub rfl rfl fun x hx _ => s.1 x hx⟩
theorem tied_mend (T : h.Tied) : h.mend.Tied := by
  unfold Holder.mend
  split
  · exact (calm T).close
  · exact T
theorem tied_abandon (T : h.Tied) : h.abandon.Tied :=
  have D := tied_sub T (sub_fail h.pool)
  ⟨D.limits, D.named, D.started, nofun, D.approved, fun f hf => have g := D.flight f hf; ⟨g.name, g.script, g.view⟩⟩
theorem Calm.withdraw (C : Calm h) : h.withdraw.Tied := Calm.close (h := { h with approved := none }) ⟨C.limits, C.named, C.work, nofun⟩
/-- A refusal leaves a state that the close mends. -/
def Rests (a : Holder.Move) : Prop := Calm a.2 ∧ (a.1.isOk → a.2.Tied)
theorem rests_err {e} (C : Calm h) : Rests (.error e, h) := ⟨C, fun x => by cases x⟩
theorem rests_of {o} (T : h.Tied) : Rests (o, h) := ⟨calm T, fun _ => T⟩

theorem send_tied {f a} (C : Calm h) (F : f.Tied h) (U : Under h.pool f.request) (e : h.send f = some a) : Rests a := by
  unfold Holder.send at e
  dsimp only at e
  have s1 := sub_spend h.pool (h.pool.places f.request.attempts) f.script.spend
  split at e
  · cases e; exact rests_err (C.sub s1)
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨P, r⟩, gave, ⟨o, r'⟩, -, e⟩ := e
    have s2 : Sub h.pool P := by
      simp only [Holder.give, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at gave
      obtain ⟨g, -, _, -, _, -, _, -, rfl, -⟩ := gave
      refine s1.trans ?_
      split
      · cases g with
        | none => exact .refl _
        | some k => exact sub_spendGate _ k
      · exact .refl _
    have D := C.sub s2
    cases o with
    | error w => cases e; exact rests_err D
    | ok m =>
      cases e
      split
      · exact rests_of D.withdraw
      · refine rests_of ⟨D.limits, D.named, fun x hx st => ⟨_, rfl, U x (s2.1 x hx) st⟩, D.work, D.approved, ?_⟩
        rintro _ ⟨⟩
        have g := F.sub (h' := { h with pool := P }) rfl rfl fun x hx _ => s2.1 x hx
        exact ⟨g.name, g.script, g.view⟩

theorem advance_tied {f g reply} (F : f.Tied h) (e : h.advance f reply = some (.ok g)) : g.Tied h ∧ g.request = f.request := by
  simp only [Holder.advance, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨⟨_ | u, r⟩, -, e⟩ := e
  · cases e
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨_, -, ⟨o, s⟩, next, e⟩ := e
  have same := next_fixture next
  simp only [fixture, Prod.mk.injEq] at same
  obtain ⟨facts, v, hv, at'⟩ := F.view
  have one {P r'} (eo : o = .ok (.send P)) : Flight.Tied h { f with script := s, run := r' } :=
    ⟨F.name, ⟨same.1.trans F.script.1, same.2.1.trans F.script.2.1, same.2.2.1.trans F.script.2.2.1, same.2.2.2.trans F.script.2.2.2⟩,
      facts, _, .next hv (Sign.reduced_replies r) (eo ▸ next), at'⟩
  rcases o with w | (_ | P) | _ | _
  · cases e
  · cases e; exact ⟨one rfl, rfl⟩
  · obtain ⟨⟨_ | u, r'⟩, -, e⟩ := Option.map_eq_some_iff.1 e <;> cases e
    exact ⟨one rfl, rfl⟩
  · cases e
  · cases e

theorem reply_tied {c m a} (G : h.Good E) (T : h.Tied) (e : h.reply c m = some a) : Rests a := by
  unfold Holder.reply at e
  have C := calm T
  split at e
  · cases e; exact rests_err C
  · next f hf =>
    have F := T.flight f hf
    have C0 : Calm { h with flight := none } := ⟨C.limits, C.named, C.work, C.approved⟩
    have U : Under h.pool f.request := fun x hx st => by
      obtain ⟨g, hg, m⟩ := T.started x hx st
      cases (Option.mem_def.1 hg).symm.trans hf
      exact m
    dsimp only at e
    split at e
    · cases e; exact rests_err C0
    split at e
    · next asks =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨_, -, e⟩ := e
      split at e
      · cases e; exact rests_err C0
      split at e
      · cases e; exact rests_err C0
      refine send_tied (h := { h with flight := none, approved := some (f.name, f.request) }) (f := { f with asks := false })
        ⟨C.limits, C.named, C.work, ?_⟩
        ⟨F.name, F.script, F.view⟩ U e
      rintro _ ⟨⟩
      exact ⟨(G.flight f hf).sets.2 asks, F.name⟩
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨_ | g, eg, e⟩ := e
      · cases e; exact rests_err C0
      · obtain ⟨F', same⟩ := advance_tied (h := { h with flight := none }) ⟨F.name, F.script, F.view⟩ eg
        exact send_tied C0 F' (same ▸ U) e

theorem start_tied {c b a} (F : h.Fixed) (C : Calm h) (idle : ∀ x ∈ h.pool.attempts, x.started = false) (e : h.start c b = some a) :
    Rests a := by
  unfold Holder.start at e
  split at e
  · cases e; exact rests_err C
  · next r places locks read =>
    obtain ⟨-, l0, -, -, -, -, -, ll, ea, eg, -⟩ := readStart_ok read
    split at e
    · cases e; exact rests_err C
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_ | f, opened, e⟩ := e
    · cases e; exact rests_err C
    have T : f.Tied { h with pool := h.pool.claim places locks } ∧ f.request = r := by
      unfold Holder.open at opened
      split at opened
      · cases opened
      next facts known =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at opened
      obtain ⟨_ | ⟨s, P⟩, made, opened⟩ := opened
      · cases opened
      obtain ⟨_ | run, -, opened⟩ := Option.map_eq_some_iff.1 opened <;> cases opened
      have same := new_fixture made
      simp only [fixture, Prod.mk.injEq] at same
      refine ⟨⟨rfl, same, facts, _, .new (fixed_facts F).1 C.limits ?_ made, fun x hx st => ?_⟩, rfl⟩
      · rw [eg, List.length_map]
        exact List.length_pos_iff.2 (at_ne_nil l0 ll)
      obtain ⟨k, y, hy, rfl⟩ := Proof.claim_attempts.1 hx
      split at st
      · next m => rw [if_pos m]; exact ea ▸ facts_at known k m y hy
      · simp [idle y (List.mem_of_getElem? hy)] at st
    have D : Calm { h with pool := h.pool.claim places locks } := by
      refine ⟨C.limits, ⟨fun x hx => ?_, fun x hx => ?_⟩, C.work, C.approved⟩
      · obtain ⟨k, y, hy, rfl⟩ := Proof.claim_attempts.1 hx
        have := C.named.1 y (List.mem_of_getElem? hy)
        split <;> exact this
      · obtain ⟨k, y, hy, rfl⟩ := Proof.claim_gates.1 hx
        have := C.named.2 y (List.mem_of_getElem? hy)
        split <;> exact this
    have U : Under (h.pool.claim places locks) f.request := fun x hx st => by
      obtain ⟨k, y, hy, rfl⟩ := Proof.claim_attempts.1 hx
      rw [T.2, ea]
      split at st
      · next m => rw [if_pos m]; exact List.mem_map.2 ⟨y, List.mem_filterMap.2 ⟨k, m, hy⟩, rfl⟩
      · simp [idle y (List.mem_of_getElem? hy)] at st
    dsimp only at e
    split at e
    · cases (given_some.1 e).2
      refine rests_of ⟨D.limits, D.named, fun x hx st => ⟨_, rfl, U x hx st⟩, D.work, D.approved, ?_⟩
      rintro _ ⟨⟩
      exact ⟨T.1.name, T.1.script, T.1.view⟩
    · exact send_tied D ⟨T.1.name, T.1.script, T.1.view⟩ U e

theorem sign_tied {c m a} (G : h.Good E) (T : h.Tied) (e : h.sign c m = some a) : a.2.Tied := by
  obtain ⟨x, ex, rfl⟩ := Option.map_eq_some_iff.1 e
  suffices R : Rests x by
    dsimp only
    split
    · exact R.2 ‹_›
    · exact R.1.close
  split at ex
  · cases ex; exact rests_err (calm T)
  · exact reply_tied G T ex
  · cases ex; exact rests_of (calm T).close
  · exact start_tied (h := h.close) G.fixed (calm (calm T).close) (closeRun_idle _) ex

theorem verdict_tied {reply a} (G : h.Good E) (T : h.Tied) (e : h.verdict reply = some a) : a.2.Tied := by
  unfold Holder.verdict at e
  split at e
  · next b o w =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_ | made, fin, e⟩ := e
    · cases e; exact tied_abandon T
    dsimp only at e
    split at e
    · cases e; exact tied_abandon T
    cases (given_some.1 e).2
    obtain ⟨-, -, b', hb, x, U, c, -, -, -, eo, -⟩ := G.work _ w
    cases hb
    obtain ⟨V, sets⟩ := T.work _ w
    have on : (∀ x, some x ∈ made.attempts → x.origin.online = o.online) ∧ ∀ x ∈ made.gates, x.origin.online = o.online := by
      simp only [Batch.finish, Option.bind_eq_bind, Option.bind_eq_some_iff] at fin
      obtain ⟨⟨_ | g, r⟩, -, fin⟩ := fin
      · cases fin
      obtain ⟨y, ey, fin⟩ := Option.map_eq_some_iff.1 fin
      cases fin
      have eo : b.mind.o = o := eo
      exact eo ▸ made_online ey
    have names {x : Origin} (ex : x.online = o.online) : x.Names h.p := fun f lt => by
      rw [ex, sets.2.2, if_pos ⟨f, lt⟩]
    obtain ⟨pa, pg⟩ := pass_from h.pool o made
    exact ⟨T.limits, ⟨fun x hx => (pa x hx).elim (T.named.1 x) fun y => names (on.1 _ y.2),
      fun x hx => (pg x hx).elim (T.named.2 x) fun y => names (on.2 _ y)⟩,
      fun x hx st => (pa x hx).elim (fun y => T.started x y st) fun y => by simp [y.1] at st, nofun, T.approved,
      fun f hf => (T.flight f hf).sub rfl rfl fun x hx st => (pa x hx).elim id fun y => by simp [y.1] at st⟩
  · cases e
    exact ⟨T.limits, T.named, T.started, nofun, T.approved, fun f hf => (T.flight f hf).sub rfl rfl fun _ hx _ => hx⟩

theorem move_tied {x : Ask} {a} (G : h.Good E) (T : h.Tied) (e : x.move h = some a) : a.2.Tied := by
  cases x with
  | salt fresh dropped =>
    cases e
    unfold Holder.draw
    split
    · exact T
    split
    · exact T
    have D := tied_mend (tied_sub T (sub_dropAll h.pool (bytes dropped.val)))
    dsimp only
    split
    · exact D
    next s k e =>
    have n : k.name = (Holder.mend { h with pool := h.pool.dropAll (bytes dropped.val) }).keys.name := by
      rw [(nextSalt_keeps e).2.2.2.2.1, (Prod.mk.inj (mend_stays _).2.1).1]
    exact ⟨D.limits, D.named, D.started, D.work, n ▸ D.approved, fun f hf => have g := D.flight f hf; ⟨n ▸ g.name, g.script, g.view⟩⟩
  | admits l =>
    cases e
    exact ⟨T.limits, T.named, T.started, T.work, T.approved, fun f hf => have g := T.flight f hf; ⟨g.name, g.script, g.view⟩⟩
  | join b =>
    simp only [Ask.move, Holder.join] at e
    split at e
    · split at e
      · cases e; exact T
      next q o places ad =>
      have T0 : Holder.Tied { h with salt := none } :=
        ⟨T.limits, T.named, T.started, T.work, T.approved, fun f hf => have g := T.flight f hf; ⟨g.name, g.script, g.view⟩⟩
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨_ | ⟨batch, out⟩, -, e⟩ := e
      · cases e; exact T0
      cases (given_some.1 e).2
      have D := tied_mend (tied_sub T0 (sub_lock h.pool places))
      have s := mend_stays { h with salt := none, pool := h.pool.lock places }
      refine ⟨D.limits, D.named, D.started, ?_, D.approved, fun f hf => have g := D.flight f hf; ⟨g.name, g.script, g.view⟩⟩
      rintro _ ⟨⟩
      exact ⟨q.preparers, by unfold Holder.p; dsimp only; rw [s.1]; exact (admit_ok ad).2.2.2.2.1⟩
    · cases e; exact T
  | step b =>
    simp only [Ask.move, Holder.step] at e
    split at e
    · next batch o w =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨⟨out, b'⟩, -, e⟩ := e
      cases e
      dsimp only
      split
      · refine ⟨T.limits, T.named, T.started, ?_, T.approved, fun f hf => have g := T.flight f hf; ⟨g.name, g.script, g.view⟩⟩
        rintro _ ⟨⟩
        exact T.work ⟨some batch, o⟩ w
      · exact tied_abandon T
    · cases e; exact T
  | verdict b => exact verdict_tied G T e
  | sign c m => exact sign_tied G T e
  | abandon => cases e; exact tied_abandon T
  | withdraw => cases e; exact (calm T).withdraw
  | discard => cases e; exact ⟨T.limits, ⟨nofun, nofun⟩, nofun, nofun, nofun, fun _ e => nomatch e⟩

omit X in
theorem card_zero : card 0#u32 = 0 := by simp [card, listed]

omit X in
theorem held (R : PartyReturns) (K : PoolKeeps) (M : Sign.ScriptAsModel) : HeldAsModel := fun E W c h reached => by
  have both : h.Good E ∧ h.Tied := by
    induction reached with
    | new hx fit e e' =>
      refine ⟨(R E W).1 _ _ hx.2.2 fit _ (by rw [e']; rfl), ?_⟩
      unfold Holder.new at e'
      split at e' <;> cases e'
      exact ⟨by simp [rule.Limits.ALL], ⟨nofun, nofun⟩, nofun, nofun, nofun, fun _ e => nomatch e⟩
    | call _ fair e e' ih =>
      obtain ⟨a, ha, G⟩ := ((R E W).2 _ ih.1).2 _ fair
      cases (Option.mem_def.1 ha).symm.trans e'
      exact ⟨G, move_tied ih.1 ih.2 e'⟩
  obtain ⟨G, T⟩ := both
  refine ⟨G, T, fun f hf => ?_, fun τ st i ν b n msg a bytes r places locks me reads fa fg app tok read ap => ?_⟩
  · obtain ⟨facts, v, hv, -⟩ := (T.flight f hf).view
    exact ⟨facts, v, hv, fun r h1 h2 => (M _ _ _ _ v hv r (h1.trans (G.flight f hf).script.2.1.symm) (h2.trans (G.flight f hf).script.2.2.symm)).1⟩
  · obtain ⟨s, -, -, idle, -, free⟩ := ((K h.p).2 h.pool G.pool.1).1
    have valid := (fixed_facts G.fixed).1
    have D := (calm T).close
    have some {x : Origin} (nx : x.Names h.p) (f : h.p.fixed) (lt : h.p.t < h.p.m) : x.online ≠ 0#u32 := fun z => by
      have := nx f lt
      have := valid.sizes
      rw [z, card_zero] at *
      omega
    exact startsAsModel h.p τ st i ν b n _ msg h.G.kid _ a h.approved bytes r places locks valid s idle free reads
      (fun x hx => ⟨fa x hx, some (D.named.1 x hx)⟩) (fun x hx => ⟨fg x hx, some (D.named.2 x hx)⟩) app
      (fun y hy => ⟨(T.approved y hy).1, tok y hy⟩) (me ▸ read) (me ▸ ap)

end Refine.Yedoma.PartyProof
