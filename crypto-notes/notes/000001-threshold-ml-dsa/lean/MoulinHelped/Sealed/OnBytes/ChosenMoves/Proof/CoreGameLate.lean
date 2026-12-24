import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreMoves
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Still
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Approvals.Core (μ₀)
open MoulinHelped.Sealed.OnBytes.Core (Plain Heard' Loaded Flows entries)
variable {g : Fix G} {K : Keys G} {o : Origin G} {H : Path G} {i : Party G} {d d' : Dict G} {z z' : GameState G} {u : Shelf G} {used : Used G}
open MoulinHelped.Approvals (Flew)
open MoulinHelped.Approvals.Core (RunOk isStore view at_next at_wave)

/-! ## The game after the commit point is the game itself -/
theorem down_bind (p : X α) (f : α → X β) : (down (p >>= f) : Low G β) = down p >>= fun a => down (f a) := Hop.via_bind ..
theorem fixed_down (p : X α) : fixed g (down p) = fixed (ora g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (PMF.bind q) (funext ih)
  | ask x k ih => exact ih _
/-- The hooks with the wide integers w. -/
abbrev hooks (w : Low G Vals) : Hooks G (Low G) := ⟨down, fun _ => w, fun _ _ => pure, fun a f x s => down (State.padded a f x s)⟩
theorem down_map (f : α → β) (p : X α) : (down (f <$> p) : Low G β) = f <$> down p := down_bind p _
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
theorem low_fast (w : Low G Vals) (c : ℕ) (v : Vals) (p : PostCommit G Unit) (s : State G) :
    State.fastSettle (hooks w) c v p s = down (State.fastSettle realHooks c v p s) := by
  induction p generalizing s with
  | ask x k ih =>
    rw [State.fastSettle, State.fastSettle]; cases s.runs[c]?
    · rfl
    rename_i a
    refine Eq.trans ?_ (down_bind (s.serve a x) fun r => State.fastSettle realHooks c v (k r.1) r.2).symm
    exact congrArg (down (s.serve a x) >>= ·) (funext fun r : x.Ans × State G => ih r.1 r.2)
  | send f k =>
    rw [State.fastSettle, State.fastSettle]; cases s.runs[c]?
    · rfl
    exact (down_map ..).symm
  | done | fail => rfl
theorem low_peek (w : Low G Vals) (a : OnlineRun G) (s : State G) (y : Vals) (p : PostCommit G Unit) :
    State.peekProbed (hooks w) a s y p = down (State.peekProbed realHooks a s y p) := by
  induction p with
  | ask x k ih =>
    rw [State.peekProbed, State.peekProbed]
    refine Eq.trans ?_ (down_bind (s.serve a x) fun r => State.peekProbed realHooks a s y (k r.1)).symm
    exact congrArg (down (s.serve a x) >>= ·) (funext fun r : x.Ans × State G => ih r.1)
  | send | done | fail => rfl
theorem low_answer (w : Low G Vals) (x : OnlineMove G) (s : State G) : State.answerProbed (hooks w) x s = down (State.answerProbed realHooks x s) := by
  cases x with
  | ora z => rfl
  | look => rfl
  | peek c r =>
    rcases ha : s.runs[c]? with _ | a <;> rcases hk : s.fast.waits.lookup c with _ | k <;> simp only [State.answerProbed, ha, hk]
    exacts [rfl, rfl, rfl, by rw [low_peek, down_map]]
  | fastNext c r v =>
    show State.answer (hooks w) (.fastNext c r v) s = down (State.answer realHooks (.fastNext c r v) s)
    rcases ha : s.runs[c]? with _ | a <;> rcases hk : s.fast.waits.lookup c with _ | k <;> simp only [State.answer, ha, hk]
    exacts [rfl, rfl, rfl, low_fast ..]
  | fastSign c ts m v =>
    show State.answer (hooks w) (.fastSign c ts m v) s = down (State.answer realHooks (.fastSign c ts m v) s)
    rcases ha : s.runs[c]? with _ | a
    · simp only [State.answer, ha]; rfl
    rcases hr : a.result with _ | _ | pool <;> simp only [State.answer, ha, hr]
    · rfl
    · rfl
    split_ifs
    all_goals first | exact low_fast .. | rfl
  | next c r p =>
    show State.answer (hooks w) (.next c r p) s = down (State.answer realHooks (.next c r p) s)
    rcases ha : s.runs[c]? with _ | a
    · simp only [State.answer, ha]; rfl
    rcases hy : a.take s.tags (fun _ => False) r p with _ | y | y <;> simp only [State.answer, ha, hy]
    exacts [rfl, rfl, low_settle ..]
  | sign c ts m =>
    show State.answer (hooks w) (.sign c ts m) s = down (State.answer realHooks (.sign c ts m) s)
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
theorem calls_move (x : Move G) (c) (σ : Beside G) : calls g (move x c) σ = fixed g (codedHost (.inl (x, c)) σ) :=
  congrArg (fixed g) (show codedHost (.inl (x, c)) σ >>= (fun r => pure (r.1, r.2)) = _ from bind_pure _)
theorem calls_probed (x : OnlineMove G) : calls g (move (.online x)) (z, u, used) =
    (fixed (ora g) (State.answerProbed realHooks x z.2)).map fun r => (r.1, (z.1, r.2), u, used) := by
  have e (f : x.Reply × GameState G → x.Reply × Beside G) (w) (μ : Mode G (StateT (State G) (Low G))) (e : μ.online = State.answerProbed (hooks w)) :
      fixed g (f <$> hostLate μ (.online x) z) = (fixed (ora g) (State.answerProbed realHooks x z.2)).map fun r => f (r.1, z.1, r.2) := by
    show fixed g (f <$> (_ <$> (μ.online x z.2 >>= _))) = _
    rw [fixed_map, fixed_map, fixed_bind, e, low_answer, fixed_down, PMF.map_comp, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun _ => PMF.pure_map ..)
  rw [calls_move]
  cases x <;> exact e _ _ _ rfl
theorem probed_eq {x : OnlineMove G} (np : ∀ c r, x ≠ .peek c r) (s : State G) : State.answerProbed realHooks x s = State.answer realHooks x s := by
  cases x <;> first | rfl | exact (np _ _ rfl).elim
theorem calls_online {x : OnlineMove G} {y s} (h : fixed (ora g) (State.answer realHooks x z.2) = .pure (y, s))
    (np : ∀ c r, x ≠ .peek c r := by intro _ _ e; cases e) : calls g (move (.online x)) (z, u, used) = .pure (y, (z.1, s), u, used) := by
  rw [calls_probed, probed_eq np, h, PMF.pure_map]
theorem calls_bind (p : Calls G α) (f : α → Calls G β) (σ) : calls g (p >>= f) σ = (calls g p σ).bind fun r => calls g (f r.1) r.2 := by
  unfold calls; rw [serve_bind', fixed_bind]
theorem rights_calls (x : Step G) (σ) : rights g (deed x) (d, σ) = (calls g (x.translate true d) σ).map fun r => (r.1.1, r.1.2, r.2) := by
  show (calls g (x.translate true d >>= fun r => pure (r.1, r.2)) σ).map _ = _
  rw [show (x.translate true d >>= fun r => pure (r.1, r.2)) = x.translate true d from bind_pure _]
theorem calls_lateRuns : calls g lateRuns (z, u, used) = .pure (z.2.runs.length, z, u, used) := (calls_map _ (calls_online rfl)).trans (by simp)
theorem calls_stores : calls g stores (z, u, used) = .pure (z.2.stored.map fun y => (y.1, y.2.1), z, u, used) := calls_map _ (calls_online (x := .look) rfl)
theorem calls_look : calls g (move .look) (z, u, used) = .pure ((z.1.tags, z.1.runs.length), z, u, used) := rfl
theorem rights_ora (x : Ora) : rights g (deed (.ora x)) (d, z, u, used) = .pure (ora g x, d, z, u, used) :=
  rights_deed (calls_map _ (calls_online (x := .ora x) rfl))

/-! ## Steps that store at most once -/
section
variable {or : Oracles} {own : OutputShares}
/-- No step stores before the next message. -/
def Storeless : PostCommit G β → Prop | .ask x k => isStore x = false ∧ ∀ y, Storeless (k y) | _ => True
/-- One step at most does. -/
def Once : PostCommit G β → Prop | .ask x k => if isStore x then ∀ y, Storeless (k y) else ∀ y, Once (k y) | _ => True
theorem eval_asking (x : Ask) (k : x.Ans → PostCommit G β) : Hop.eval or (asking own (.ask x k)) = let y := Hop.eval or (asking own (k (Hop.eval or (answered x))))
    (y.1, match x with | .store key share => some (key, share own) | _ => y.2) := by
  cases x <;> first | exact eval_bind .. | exact eval_map ..
theorem asking_fst (p : PostCommit G β) : (Hop.eval or (asking own p)).1 = Hop.eval or (asked p) := by
  induction p with
  | ask x k ih => rw [eval_asking, eval_asked]; exact ih _
  | _ => rfl
theorem Storeless.none {p : PostCommit G β} (h : Storeless p) : (Hop.eval or (asking own p)).2 = none := by
  induction p with
  | ask x k ih => rw [eval_asking]; have := ih _ (h.2 (Hop.eval or (answered x))); cases x <;> first | exact this | cases h.1
  | _ => rfl
theorem Storeless.once {p : PostCommit G β} (h : Storeless p) : Once p := by
  induction p with
  | ask x k ih => rw [Once, if_neg (by simp [h.1])]; exact fun y => ih y (h.2 y)
  | _ => trivial
theorem dry_of {p : PostCommit G β} (h : Lineage.Names (fun _ => False) p) : Storeless p := by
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
variable {t : Task G} {fin : β → List (Broadcast G) → Bool → Prop} {past : List (Broadcast G)} {p : PostCommit G β}
theorem good_dry (h : Approvals.Core.Good t i fin p past true) : Storeless p := by
  induction p with
  | ask x k ih => exact ⟨by cases x <;> first | rfl | exact absurd h.1.1 (by simp), fun y => ih y (h.2 y)⟩
  | _ => trivial
theorem good_once (h : Approvals.Core.Good t i fin p past false) :
    Once p ∧ ((Hop.eval or (asking own p)).2.isSome → ¬ isBatch t) := by
  induction p with
  | ask x k ih =>
    rw [eval_asking]
    cases x with
    | store key share => exact ⟨fun y => good_dry (h.2 y), fun _ b => by have := h.1.2.1; cases t <;> first | exact this | cases b⟩
    | _ => exact ⟨fun y => (ih y (h.2 y)).1, (ih _ (h.2 _)).2⟩
  | _ => exact ⟨trivial, nofun⟩
end
theorem settle_one (or : Oracles) {c : ℕ} {p : PostCommit G (Option ReadyBatch)} (h : Once p) {s : State G} {a : OnlineRun G} (ha : s.runs[c]? = some a) :
    let y := Hop.eval or (asking a.own.2 p); ∃ waves reports,
      fixed or (State.settle realHooks c p s) = .pure ((settled a y.1).1, ⟨s.runs.set c (settled a y.1).2,
        Sessions.logged a.party a.transcript a.own.2 s.tags y.1, (y.2.map fun x => (a.party, x)).toList ++ s.stored, reports, waves, s.attemptsSpent, s.fast⟩) := by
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
      have dry : Storeless (k ()) := h ()
      obtain ⟨w', r', e'⟩ := ih () dry.once (s := { s with stored := (a.party, key, share a.own.2) :: s.stored }) ha same
      rw [dry.none] at e'
      exact ⟨w', r', by rw [eval_asking, step rfl]; exact e'⟩
    obtain ⟨w, r, e⟩ := serve_eq or s a x fun key sh e => st (by rw [e]; rfl)
    rw [Once, if_neg st] at h
    obtain ⟨w', r', e'⟩ := ih (Hop.eval or (answered x)) (h _) (s := { s with sessions := w, reports := r }) ha same
    refine ⟨w', r', ?_⟩
    rw [eval_asking, step e, e']
    cases x <;> first | rfl | exact (st rfl).elim
  | send m k =>
    refine ⟨s.sessions, s.reports, ?_⟩
    rw [State.settle, ha]
    show PMF.pure _ = PMF.pure _
    simp only [ha, Option.getD_some, Run.send]; rfl
  | done b =>
    refine ⟨s.sessions, s.reports, ?_⟩
    rw [State.settle, ha, List.modify_eq_set_getElem?, ha]; rfl
  | fail => exact ⟨s.sessions, s.reports, congrArg (fun l => PMF.pure (Response.quiet, ({ s with runs := l } : State G))) same.symm⟩
theorem good_done' {or : Oracles} {own : OutputShares} {t : Task G} {past b₀} {p : PostCommit G (Option ReadyBatch)}
    (h : Approvals.Core.Good t i (Approvals.Core.Fin' t) p past b₀) (n : ¬ isBatch t) (b) : (Hop.eval or (asking own p)).1 ≠ .done (some b) := by
  induction p generalizing b₀ with
  | ask x k ih => rw [eval_asking]; exact ih _ (h.2 _)
  | done x => intro e; cases e; obtain ⟨S, K, e⟩ := h.2 b rfl; exact n (by rw [e]; rfl)
  | _ => exact nofun
/-- A key run goes on with steps that store at most once. y is what asking gives. -/
theorem key_go {or : Oracles} {τ r₁} {s : State G} {c} {a : Phase G} {a' p} (at' : s.runs[c]? = some a') (lt : OnBytes.Core.Late r₁ a a') (ow : a'.own.2 = a.own)
    (one : Once p) (nd : ∀ b, (Hop.eval or (asking a.own p)).1 ≠ .done (some b)) :
    let y := Hop.eval or (asking a.own p); let x := OnBytes.Core.sendP τ a y.1
    ∃ s' b, fixed or (State.settle realHooks c p s) = .pure (x.1.1, s') ∧ s'.runs = s.runs.set c b ∧ OnBytes.Core.Late r₁ x.2 b ∧ b.own.2 = x.2.own ∧
      s'.stored = (y.2.map fun v => (a.party, v)).toList ++ s.stored ∧ s'.attemptsSpent = s.attemptsSpent ∧ s'.fast = s.fast ∧
      s'.tags = Sessions.logged a.party (rooted r₁ a.transcript) a.own s.tags y.1 := by
  obtain ⟨wv, rp, e'⟩ := settle_one or one at'
  rw [ow] at e'
  dsimp only
  generalize Hop.eval or (asking a.own p) = q at *
  obtain ⟨q, v⟩ := q
  have key : (settled a' q).1 = (OnBytes.Core.sendP τ a q).1.1 ∧ OnBytes.Core.Late r₁ (OnBytes.Core.sendP τ a q).2 (settled a' q).2 ∧
      (settled a' q).2.own.2 = (OnBytes.Core.sendP τ a q).2.own := by
    cases q with
    | send m k => exact ⟨by simp only [settled, Sessions.word, ow]; rfl, ⟨lt.seat, lt.dg, lt.own, by simp only [settled, Sessions.next, List.head?_cons, ow]; rfl, rfl, lt.kept⟩, ow⟩
    | done b =>
      cases b
      · exact ⟨by simp [settled, OnlineRun.deposit, OnBytes.Core.sendP, Sessions.word], ⟨lt.seat, lt.dg, lt.own, lt.head, lt.wait, rfl⟩, ow⟩
      · exact (nd _ rfl).elim
    | _ => exact ⟨rfl, ⟨lt.seat, lt.dg, lt.own, lt.head, lt.wait, lt.kept⟩, ow⟩
  exact ⟨_, _, e'.trans (congrArg (fun y => PMF.pure (y, _)) key.1), rfl, key.2.1, key.2.2, by rw [lt.seat], rfl, rfl, by rw [lt.seat, lt.dg]⟩
theorem logged_new {O Q : Type} {R : Q → Type} {i d} {own : O} {old} (p : PartySteps G O Q R β) : ∀ τ ∈ Sessions.logged i d own old p, τ ∈ old ∨ τ.2.1 = d := by
  intro τ m
  cases p <;> simp only [Sessions.logged] at m
  case send => split_ifs at m; exacts [(List.mem_cons.1 m).elim (fun e => .inr (by rw [e])) .inl, .inl m]
  all_goals exact .inl m
/-- A move that leaves the marks of four rounds alone and logs tags on the transcript dd alone. -/
theorem plain_of {dd : Transcript G} (met : z'.2.attemptsSpent = z.2.attemptsSpent) (fa : z'.2.fast = z.2.fast)
    (tg : ∀ τ ∈ z'.2.tags, τ ∈ z.2.tags ∨ τ.2.1 = dd) (sh : Sessions.Shut dd) : Plain z z' :=
  ⟨met, fun _ h => h.elim (fun ⟨τ, m, e⟩ => (tg τ m).imp (fun v => .inl ⟨τ, v, e⟩) fun v => by rw [← e]; exact v ▸ sh) fun v => .inl (.inr (fa ▸ v))⟩
theorem plain_same (e : z'.2 = z.2) : Plain z z' := ⟨by rw [e], fun _ h => .inl (by unfold Sessions.Spoke at *; rwa [e] at h)⟩
/-- Honest party o.x.i takes part in the task of o. -/
structure Seated (o : Origin G) : Prop where (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t) (honest : o.x.i ∉ G.corrupt)
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
