import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreMoves
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Still
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Approvals.Core (μ₀)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (Plain Heard' Loaded Flows entries)
variable {g : Fix G} {K : Lens G} {o : Origin G} {H : Path G} {i : Party G} {d d' : Dict G} {z z' : GameState G} {u : Shelf G} {used : Used G}
open MoulinMajority.Adaptive.Approvals.Core (RunOk view at_next at_wave)

/-! ## The game after the commit point is the game itself -/
theorem down_bind (p : X α) (f : α → X β) : (down (p >>= f) : Low G β) = down p >>= fun a => down (f a) := Hop.via_bind ..
theorem fixed_down (p : X α) : fixed g (down p) = fixed (ora g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (PMF.bind q) (funext ih)
  | ask x k ih => exact ih _
/-- The hooks with the wide integers w. -/
abbrev hooks (w : Low G Vals) : Hooks G (Low G) := ⟨down, fun _ => w, fun _ _ => pure⟩
theorem low_settle (w : Low G Vals) (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) :
    State.settle (hooks w) c p s = down (State.settle realHooks c p s) := by
  induction p generalizing s with
  | ask x k ih =>
    rw [State.settle, State.settle]; cases s.runs[c]?
    · rfl
    rename_i a
    refine Eq.trans ?_ (down_bind (s.serve a x) fun r => State.settle realHooks c (k r.1) r.2).symm
    exact congrArg (down (s.serve a x) >>= ·) (funext fun r : x.Ans × State G => ih r.1 r.2)
  | send f k => rw [State.settle, State.settle]; cases s.runs[c]? <;> rfl
  | done | fail => rfl
theorem low_answer (w : Low G Vals) (x : OnlineMove G) (s : State G) : State.answer (hooks w) x s = down (State.answer realHooks x s) := by
  cases x with
  | ora z => rfl
  | look => rfl
  | next c r p =>
    rcases ha : s.runs[c]? with _ | a
    · simp only [State.answer, ha]; rfl
    rcases hy : a.take s.tags (fun _ => False) r p with _ | y | y <;> simp only [State.answer, ha, hy]
    exacts [rfl, rfl, low_settle ..]
  | sign c ts m =>
    rcases ha : s.runs[c]? with _ | a
    · simp only [State.answer, ha]; rfl
    rcases hr : a.result with _ | _ | pool <;> simp only [State.answer, ha, hr]
    · rfl
    · rfl
    split_ifs
    all_goals first | exact low_settle .. | rfl
/-- Calls over the game with the numbers of the scheme. -/
def calls (g : Fix G) (p : Calls G α) (σ : Beside G) : PMF (α × Beside G) := fixed g (p.serve codedHost σ)
theorem calls_pure (a : α) (σ : Beside G) : calls g (pure a) σ = .pure (a, σ) := rfl
theorem calls_then {p : Calls G α} {a σ σ'} (f : α → Calls G β) (h : calls g p σ = .pure (a, σ')) : calls g (p >>= f) σ = calls g (f a) σ' := by
  unfold calls at *
  rw [serve_bind', fixed_bind, h, PMF.pure_bind]
theorem calls_map {p : Calls G α} {a σ σ'} (f : α → β) (h : calls g p σ = .pure (a, σ')) : calls g (f <$> p) σ = .pure (f a, σ') := calls_then _ h
theorem rights_deed {x : Step G} {σ σ' y} (h : calls g (x.translate true d) σ = .pure ((y, d'), σ')) : rights g (deed x) (d, σ) = .pure (y, d', σ') := by
  show (calls g (x.translate true d >>= fun r => pure (r.1, r.2)) σ).map _ = _
  rw [calls_then _ h]; exact PMF.pure_map ..
theorem calls_move (x : Move G) (c) : calls g (move x c) (z, u, used) = (fixed g (moveAt (plainHooks G) (coded (fed false (u, used) c)) x
    (z.1.late Task.plan x, z.2))).map fun r => (r.1.1, r.2, u, usedAfter x c used) := by
  show fixed g ((_ <$> _) >>= _) = _
  rw [bind_map_left, fixed_bind]; rfl
theorem low_open (c ts m) (s : State G) : State.open (plainHooks G) c ts m s = down (State.open realHooks c ts m s) := by
  rcases ha : s.runs[c]? with _ | a
  · simp only [State.open, ha]; rfl
  rcases hr : a.result with _ | _ | pool <;> simp only [State.open, ha, hr]
  · rfl
  · rfl
  split_ifs
  · exact (congrArg _ (low_settle (down drawWideMask) ..)).trans (Hop.via_map ..).symm
  · rfl
theorem calls_open {c ts m y l s} (h : fixed (ora g) (State.open realHooks c ts m z.2) = .pure ((y, l), s)) :
    calls g (move (.online (.sign c ts m))) (z, u, used) = .pure (y, (z.1, s), u, used) := by
  rw [calls_move, moveAt, fixed_map, low_open, fixed_down, h, PMF.pure_map, PMF.pure_map]; rfl
theorem calls_online {x : OnlineMove G} {y s} (h : fixed (ora g) (State.answer realHooks x z.2) = .pure (y, s))
    (v : OnBytes.Core.Usual z.1 (.online x) := by trivial) :
    calls g (move (.online x)) (z, u, used) = .pure (y, (z.1, s), u, used) := by
  rw [calls_move, show z.1.late Task.plan (.online x) = z.1 from rfl, OnBytes.Core.at_usual (z := (z.1, z.2)) _ _ v, fixed_map]
  show PMF.map _ (PMF.map _ (fixed g (State.answer (hooks _) x z.2 >>= _))) = _
  rw [fixed_bind, low_answer, fixed_down, h, PMF.pure_bind]
  refine (congrArg _ (PMF.pure_map ..)).trans ((PMF.pure_map ..).trans ?_)
  simp only [usedAfter]; split <;> rfl
theorem calls_lateRuns : calls g lateRuns (z, u, used) = .pure (z.2.runs.length, z, u, used) := (calls_map _ (calls_online rfl)).trans (by simp)
theorem calls_stores : calls g stores (z, u, used) = .pure (z.2.stored.map fun y => (y.1, y.2.1), z, u, used) := calls_map _ (calls_online (x := .look) rfl)
theorem calls_look : calls g (move .look) (z, u, used) = .pure ((z.1.tags, z.1.runs.length), z, u, used) := rfl
theorem rights_ora (x : Ora) : rights g (deed (.ora x)) (d, z, u, used) = .pure (ora g x, d, z, u, used) :=
  rights_deed (calls_map _ (calls_online (x := .ora x) rfl))

/-! ## Steps that store at most once -/
section
variable {or : Oracles} {own : OutputShares}
/-- No step stores before the next message. -/
def Dry : PostCommit G β → Prop | .ask x k => isStore x = false ∧ ∀ y, Dry (k y) | _ => True
/-- One step at most does. -/
def Once : PostCommit G β → Prop | .ask x k => if isStore x then ∀ y, Dry (k y) else ∀ y, Once (k y) | _ => True
theorem eval_asking (x : Ask) (k : x.Ans → PostCommit G β) : Hop.eval or (asking own (.ask x k)) = let y := Hop.eval or (asking own (k (Hop.eval or (answered x))))
    (y.1, match x with | .store key share => some (key, share own) | _ => y.2) := by
  cases x <;> first | exact eval_bind .. | exact eval_map ..
theorem asking_fst (p : PostCommit G β) : (Hop.eval or (asking own p)).1 = Hop.eval or (asked p) := by
  induction p with
  | ask x k ih => rw [eval_asking, eval_asked]; exact ih _
  | _ => rfl
theorem Dry.none {p : PostCommit G β} (h : Dry p) : (Hop.eval or (asking own p)).2 = none := by
  induction p with
  | ask x k ih => rw [eval_asking]; have := ih _ (h.2 (Hop.eval or (answered x))); cases x <;> first | exact this | cases h.1
  | _ => rfl
theorem Dry.once {p : PostCommit G β} (h : Dry p) : Once p := by
  induction p with
  | ask x k ih => rw [Once, if_neg (by simp [h.1])]; exact fun y => ih y (h.2 y)
  | _ => trivial
theorem dry_of {p : PostCommit G β} (h : Lineage.Names (fun _ => False) p) : Dry p := by
  induction p with
  | ask x k ih => exact ⟨by cases x <;> first | rfl | exact (h.1 _ _ rfl).elim, fun y => ih y (h.2 y)⟩
  | _ => trivial
theorem names_asking {P} {p : PostCommit G β} (h : Lineage.Names P p) :
    Lineage.Names P (Hop.eval or (asking own p)).1 ∧ ∀ y ∈ (Hop.eval or (asking own p)).2, P y.1 := by
  induction p with
  | ask x k ih =>
    rw [eval_asking]; have := ih _ (h.2 (Hop.eval or (answered x)))
    refine ⟨this.1, ?_⟩
    cases x <;> first | exact this.2 | exact fun y e => by cases e; exact h.1 _ _ rfl
  | _ => exact ⟨h, nofun⟩
variable {t : Task G} {p : PostCommit G β}
theorem Thrift.dry {b} (h : Thrift b true p) : Dry p := by
  induction p with
  | ask x k ih =>
    by_cases c : isStore x
    · rw [Thrift, if_pos c] at h; cases h.1.2
    · rw [Thrift, if_neg c] at h; exact ⟨by simpa using c, fun y => ih y (h y)⟩
  | _ => trivial
theorem Thrift.once {b} (h : Thrift b false p) : Once p ∧ ((Hop.eval or (asking own p)).2.isSome → b = false) := by
  induction p with
  | ask x k ih =>
    rw [eval_asking]
    cases x with
    | store key share => exact ⟨fun y => (h.2 y).dry, fun _ => h.1.1⟩
    | _ => exact ⟨fun y => (ih y (h y)).1, (ih _ (h _)).2⟩
  | _ => exact ⟨trivial, nofun⟩
theorem Thrift.asked {b c} (h : Thrift b c p) : ∀ m k, (Hop.eval or (asking own p)).1 = .send m k → ∀ r l, Thrift b false (k r l) := by
  induction p generalizing c with
  | ask x k ih =>
    rw [eval_asking]
    by_cases s : isStore x
    · rw [Thrift, if_pos s] at h; exact ih _ (h.2 _)
    · rw [Thrift, if_neg s] at h; exact ih _ (h _)
  | send m k => exact fun _ _ e => by cases e; cases c <;> exact h
  | _ => exact fun _ _ e => by cases e
theorem thrift_bind {γ b} {q : PostCommit G γ} {f : γ → PostCommit G β} (h : Lineage.Names (fun _ => False) q) (h' : ∀ a, Thrift b false (f a)) :
    Thrift b false (q >>= f) := by
  induction q with
  | done a => exact h' a
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih =>
    have : ¬ isStore x := fun s => by cases x <;> first | exact h.1 _ _ rfl | cases s
    show Thrift b false (.ask x fun y => k y >>= f)
    rw [Thrift, if_neg this]; exact fun y => ih y (h.2 y)
theorem thrift_map {γ b} {q : PostCommit G γ} {f : γ → β} (h : Lineage.Names (fun _ => False) q) : Thrift b false (f <$> q) := thrift_bind h fun _ => trivial
theorem thrift_of {b} (h : Lineage.Names (fun _ => False) p) : Thrift b false p := by
  induction p with
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih =>
    have : ¬ isStore x := fun s => by cases x <;> first | exact h.1 _ _ rfl | cases s
    rw [Thrift, if_neg this]; exact fun y => ih y (h.2 y)
  | _ => trivial
theorem names_storing {P : KeyInfo → Prop} {s key share} (h : P key) : Lineage.Names P (Adaptive.storing s key share : PostCommit G _) :=
  ⟨fun _ _ e => (by cases e; exact h), fun _ _ _ => ⟨nofun, fun _ => trivial⟩⟩
open Lineage in
theorem names_keying {rid no of} : Names (fun y => y.runNo = no ∧ y.keyNo = of) (keygenFinish t i rid no of) :=
  names_bind (names_flight _) fun _ => names_bind (names_opened _ _) fun _ => names_bind (names_ask nofun) fun _ =>
    names_bind (names_ask nofun) fun _ => names_bind (names_spread _ _ _ _) fun _ => names_bind (names_require _) fun _ =>
      names_bind (names_require _) fun _ => names_storing ⟨rfl, rfl⟩
open Lineage in
theorem names_handing {key ρ no} : Names (fun y => y.runNo = no ∧ y.keyNo = key.keyNo) (resharing t i key ρ no) :=
  names_bind (names_flight _) fun _ => names_bind (names_listing _ _ _ _) fun _ => names_bind (names_fitted _ _ _) fun _ =>
    names_bind (names_listing _ _ _ _) fun _ => names_bind (names_require _) fun _ => names_bind (names_fitted _ _ _) fun _ =>
      names_bind (names_fitted _ _ _) fun _ => names_bind (names_require _) fun _ => names_storing ⟨rfl, rfl⟩
theorem Thrift.map {γ b c} {f : β → γ} (h : Thrift b c p) : Thrift b c (f <$> p) := by
  induction p generalizing c with
  | send m k ih => cases c <;> exact fun r l => ih r l (h r l)
  | ask x k ih =>
    show Thrift b c (.ask x fun y => f <$> k y)
    by_cases s : isStore x
    · rw [Thrift, if_pos s] at h ⊢; exact ⟨h.1, fun y => ih y (h.2 y)⟩
    · rw [Thrift, if_neg s] at h ⊢; exact fun y => ih y (h y)
  | _ => cases c <;> trivial
theorem thrift_storing {s key share} : Thrift false false (Adaptive.storing s key share : PostCommit G _) := ⟨⟨rfl, rfl⟩, fun _ _ _ _ => trivial⟩
open Lineage in
theorem thrift_keying {rid no of} : Thrift false false (keygenFinish t i rid no of) :=
  thrift_bind (names_flight _) fun _ => thrift_bind (names_opened _ _) fun _ => thrift_bind (names_ask nofun) fun _ =>
    thrift_bind (names_ask nofun) fun _ => thrift_bind (names_spread _ _ _ _) fun _ => thrift_bind (names_require _) fun _ =>
      thrift_bind (names_require _) fun _ => thrift_storing
open Lineage in
theorem thrift_handing {key ρ no} : Thrift false false (resharing t i key ρ no) :=
  thrift_bind (names_flight _) fun _ => thrift_bind (names_listing _ _ _ _) fun _ => thrift_bind (names_fitted _ _ _) fun _ =>
    thrift_bind (names_listing _ _ _ _) fun _ => thrift_bind (names_require _) fun _ => thrift_bind (names_fitted _ _ _) fun _ =>
      thrift_bind (names_fitted _ _ _) fun _ => thrift_bind (names_require _) fun _ => thrift_storing
end
theorem settle_one (or : Oracles) {c : ℕ} {p : PostCommit G (Option ReadyBatch)} (h : Once p) {s : State G} {a : OnlineRun G} (ha : s.runs[c]? = some a) :
    let y := Hop.eval or (asking a.own.2 p); ∃ kept waves reports, kept.join = (Sessions.next a a.own.2 y.1).result.join ∧
      fixed or (State.settle realHooks c p s) = .pure (word a.own.2 y.1, ⟨s.runs.set c { Sessions.next a a.own.2 y.1 with result := kept },
        Sessions.logged a.party a.transcript a.own.2 s.tags y.1, (y.2.map fun x => (a.party, x)).toList ++ s.stored, reports, waves, s.attemptsSpent⟩) := by
  have same : s.runs.set c a = s.runs := by
    obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 ha; exact List.set_getElem_self ..
  induction p generalizing s with
  | ask x k ih =>
    have step {s₁ : State G} (e : fixed or (s.serve a x) = .pure (Hop.eval or (answered x), s₁)) :
        fixed or (State.settle realHooks c (.ask x k) s) = fixed or (State.settle realHooks c (k (Hop.eval or (answered x))) s₁) := by
      rw [State.settle, ha]; exact (fixed_bind ..).trans ((congrArg (PMF.bind · _) e).trans (PMF.pure_bind ..))
    by_cases st : isStore x
    · cases x <;> first | cases st | skip
      rename_i key share
      have dry : Dry (k ()) := h ()
      obtain ⟨kp, w', r', ek, e'⟩ := ih () dry.once (s := { s with stored := (a.party, key, share a.own.2) :: s.stored }) ha same
      rw [dry.none] at e'
      exact ⟨kp, w', r', by rw [eval_asking]; exact ek, by rw [eval_asking, step rfl]; exact e'⟩
    have : ∃ w r, fixed or (s.serve a x) = .pure (Hop.eval or (answered x), { s with sessions := w, reports := r }) := by
      cases x with
      | store key sh => exact (st rfl).elim
      | matrix | weights | report => exact ⟨_, _, rfl⟩
      | spend key A msg =>
        have := fixed_eval or (still_answered (.spend key A msg)).1
        exact ⟨_, _, by rw [State.serve, fixed_map, ← answered, this, PMF.pure_map]⟩
      | offsets r A mu wt =>
        refine ⟨_, _, Eq.trans ?_ ((congrArg (PMF.map (·, s)) (fixed_eval or (still_answered (.offsets r A mu wt)).1)).trans (PMF.pure_map ..))⟩
        rw [State.serve, answered, fixed_map, fixed_map, PMF.map_comp]; rfl
    obtain ⟨w, r, e⟩ := this
    rw [Once, if_neg st] at h
    obtain ⟨kp, w', r', ek, e'⟩ := ih (Hop.eval or (answered x)) (h _) (s := { s with sessions := w, reports := r }) ha same
    refine ⟨kp, w', r', by rw [eval_asking]; exact ek, ?_⟩
    rw [eval_asking, step e, e']
    cases x <;> first | rfl | exact (st rfl).elim
  | send m k =>
    refine ⟨a.result, s.sessions, s.reports, rfl, ?_⟩
    rw [State.settle, ha]
    show PMF.pure _ = PMF.pure _
    simp only [ha, Option.getD_some, Run.send]; rfl
  | done b =>
    refine ⟨b.map some, s.sessions, s.reports, by cases b <;> rfl, congrArg (fun l => PMF.pure (Response.quiet, ({ s with runs := l } : State G))) ?_⟩
    rw [List.modify_eq_set_getElem?, ha]; cases b <;> rfl
  | fail => exact ⟨a.result, s.sessions, s.reports, rfl, congrArg (fun l => PMF.pure (Response.quiet, ({ s with runs := l } : State G))) same.symm⟩
/-- The run goes on with steps that store at most once. y is what asking gives. -/
theorem key_go {or : Oracles} {τ r₁} {s : State G} {c} {a : Phase G} {a' p} (at' : s.runs[c]? = some a') (lt : OnBytes.Core.Late r₁ a a') (one : Once p) :
    let y := Hop.eval or (asking a.own p); let x := OnBytes.Core.sendP τ a y.1
    ∃ s' b, fixed or (State.settle realHooks c p s) = .pure (x.1.1, s') ∧ s'.runs = s.runs.set c b ∧ OnBytes.Core.Late r₁ x.2 b ∧
      s'.stored = (y.2.map fun v => (a.party, v)).toList ++ s.stored ∧ s'.attemptsSpent = s.attemptsSpent ∧
      s'.tags = Sessions.logged a.party (rooted r₁ a.transcript) a.own s.tags y.1 := by
  obtain ⟨kp, wv, rp, ek, e'⟩ := settle_one or one at'
  rw [lt.own] at ek e'
  dsimp only
  generalize Hop.eval or (asking a.own p) = q at *
  refine ⟨_, { Sessions.next a' a.own q.1 with result := kp }, e', rfl, ?_, by rw [lt.seat], rfl, by rw [lt.seat, lt.dg]⟩
  obtain ⟨q, _⟩ := q
  cases q with
  | send m k => exact ⟨lt.seat, lt.dg, lt.own, rfl, rfl, ek.trans lt.kept⟩
  | done b => exact ⟨lt.seat, lt.dg, lt.own, lt.head, lt.wait, ek⟩
  | _ => exact ⟨lt.seat, lt.dg, lt.own, lt.head, lt.wait, ek.trans lt.kept⟩
/-- Honest party o.x.i takes part in the task of o. -/
structure Seated (o : Origin G) : Prop where (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t) (honest : o.x.i ∉ G.corrupt)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
