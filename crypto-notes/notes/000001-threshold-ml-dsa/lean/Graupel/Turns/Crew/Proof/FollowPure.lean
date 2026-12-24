import Graupel.Turns.Crew.Proof.FollowPureSteps
/-! # Graupel by turns: one step by turns, in Graupel's game and on the two copies -/
noncomputable section
namespace Graupel.Turns.Crew.Follow
open Classical Finset Function Common Common.Hop
variable {E : Evaluator} {F : Primitives E} {C : Finset Party} {ora : (z : Graupel.Oracle) → z.Ans} {cell : (c : PrfCall) → c.Ans}
  {s : State E} {v : ℕ → Digest} {r : ℕ} {w : Digest} {x : Graupel.Input}

variable (C s v r x) in
def Result (low : Digest) (T G a b : Graupel.Output × State E) (l l' : List (HashInput E)) : Prop :=
  G.2 = lowered T.2 (update v r (match T.1 with | .valueShares _ => low | _ => v r)) ∧
  (∀ w m k, G.1 ≠ .openers w m k) ∧
  (G.1 = .refused → T = (.refused, s) ∧ l = []) ∧
  (G.1 = .dropped → T.1 = .dropped ∧ bare C G.2 = halt (bare C (lowered s v)) r ∧ l = [] ∧ ∀ w, Shows w (T.2.run r)) ∧
  (G.1 ≠ .refused → G.1 ≠ .dropped → T.1 = mend G.1 a.1 b.1 ∧ bare C G.2 = settle b.2 r G.1 ∧
    Shows (viewOf (a.2.run r)) (T.2.run r) ∧ l ⊆ l') ∧
  (∀ r' ≠ r, T.2.run r' = s.run r') ∧
  (∀ o y, x = .openers o → G.1 = .valueShares y → (∃ y', T.1 = .valueShares y') ∧ ∃ t rid w live, T.2.run r = .told t rid w live) ∧
  ∀ u y, x = .values u → G.1 = .responseShares y → ∃ y', T.1 = .responseShares y'
theorem kept_put (x) : (lowered s v).put r (lowRun (v r) x) = lowered (s.put r x) (update v r (v r)) := (lowered_kept x).symm
theorem kept_store (x rid b) : ((lowered s v).put r (lowRun (v r) x)).store rid b =
    lowered ((s.put r x).store rid b) (update v r (v r)) := by rw [lowered_store, lowered_kept]
theorem refused {low a b l'} : Result C s v r x low (.refused, s) (.refused, lowered s v) a b [] l' :=
  ⟨congrArg (lowered s) (update_eq_self r v).symm, nofun, fun _ => ⟨rfl, rfl⟩, nofun, fun h => (h rfl).elim, fun _ _ => rfl, nofun, nofun⟩
theorem dropped {low a b l'} : Result C s v r x low (.dropped, halt s r) (.dropped, halt (lowered s v) r) a b [] l' :=
  ⟨lowered_halt.symm, nofun, nofun, fun _ => ⟨rfl, bare_halt, rfl, fun _ => by rw [show (halt s r).run r = _ from halt_run]; trivial⟩,
    fun _ h => (h rfl).elim, fun _ => halt_ne, nofun, nofun⟩
variable (F C ora cell s v r w x) in
/-- The claim on the four values of one step. -/
def Holds : Prop := let p := s.secrets; let d := lowered s v
  let pa := Graupel.step (dressed (bare C d) r (some w) x) r x; let pb := Graupel.step (dressed (bare C d) r none x) r x
  Result C s v r x (lowView F (v r) x 0) (eval (high F C ora cell (lowView F (v r) x) p) (Graupel.step s r x))
    (eval (told F C ora cell p) (Graupel.step d r x)) (eval (bared F C ora p) pa) (eval (bared F C ora p) pb)
    (listed (high F C ora cell (lowView F (v r) x) p) (v r) (Graupel.step s r x))
    (hashesOf (Hop.asked (bared F C ora p) pb) ++ hashesOf (Hop.asked (bared F C ora p) pa))
theorem holds_refused (h : Graupel.step s r x = pure (.refused, s)) (h' : Graupel.step (lowered s v) r x = pure (.refused, lowered s v)) :
    Holds F C ora cell s v r w x := by
  unfold Holds; dsimp only; rw [h, h']; exact refused
variable {t : Task} {string : Seed} {tid rid view : Digest} {own : Opener} {L : ByParty Digest}

theorem holds_list {c} (h : s.run r = .coinCommitted t string tid own c) : Holds F C ora cell s v r w (.coinCommitments L) := by
  have hd : (lowered s v).run r = .coinCommitted t string tid own c := congrArg (lowRun (v r)) h
  have hb : (bare C (lowered s v)).run r = .coinCommitted t 0 tid 0 c := congrArg bareRun hd
  have e (o) : dressed (bare C (lowered s v)) r o (.coinCommitments L) = bare C (lowered s v) := by simp only [dressed, hb]
  unfold Holds; dsimp only
  rw [e, e, step_list h, step_list hd, step_list hb]
  by_cases ok : On (· ∈ t.signers) L ∧ L s.secrets.id = some c
  swap
  · rw [if_neg ok, if_neg (show ¬ (_ ∧ L (lowered s v).secrets.id = _) from ok)]; exact dropped
  rw [if_pos ok, if_pos (show _ ∧ L (lowered s v).secrets.id = _ from ok), if_pos (show _ ∧ L (bare C (lowered s v)).secrets.id = _ from ok)]
  refine ⟨kept_put (s := s) (.coinOpened t string tid own L), nofun, nofun, nofun, fun _ _ => ⟨rfl, ?_, ?_, List.nil_subset _⟩, fun _ n => run_put_ne n _, nofun, nofun⟩
  · simp only [eval_pure, settle, run_put, put_put, bare_put, bareRun]
  · simp only [eval_pure, run_put, Shows]

theorem holds_toss {o} (me : s.secrets.id ∉ C) (h : s.run r = .coinOpened t string tid own L) :
    Holds F C ora cell s v r w (.coinOpeners o) := by
  have hd : (lowered s v).run r = .coinOpened t string tid own L := congrArg (lowRun (v r)) h
  have hb : (bare C (lowered s v)).run r = .coinOpened t 0 tid own L := congrArg bareRun hd
  have e (u) : dressed (bare C (lowered s v)) r u (.coinOpeners o) = bare C (lowered s v) := by simp only [dressed, hb]
  unfold Holds; dsimp only
  rw [e, e, unlisted viewless_toss, step_toss h, step_toss hd, step_toss hb]
  by_cases ok : On (· ∈ t.signers) o ∧ o s.secrets.id = some own
  swap
  · rw [if_pos ok, if_pos (show ¬ (_ ∧ o (lowered s v).secrets.id = _) from ok)]; exact dropped
  rw [if_neg (not_not.2 ok), if_neg (not_not.2 (show _ ∧ o (lowered s v).secrets.id = _ from ok)),
    if_neg (not_not.2 (show _ ∧ o (bare C (lowered s v)).secrets.id = _ from ok)),
    show (lowered s v).secrets = s.secrets from rfl, show (bare C (lowered s v)).secrets.table = s.secrets.table from rfl,
    public_same (hid' := cell) (public_toss ..) s.secrets s.secrets,
    public_same (hid' := cell) (public_toss ..) (bareSecrets C s.secrets) s.secrets]
  rcases eval (told F C ora cell s.secrets) (toss s.secrets.table t tid L o) with _ | ⟨blocks, id⟩
  · exact dropped
  dsimp only
  by_cases new : (∀ b ∈ blocks, E.passes b) ∧ s.batch id = none
  swap
  · rw [if_neg new, if_neg (show ¬ (_ ∧ (lowered s v).batch id = none) from new)]; exact dropped
  rw [if_pos new, if_pos (show _ ∧ (lowered s v).batch id = none from new),
    if_pos (show _ ∧ (bare C (lowered s v)).batch id = none from ⟨new.1, congrArg (Option.map bareBatch) new.2⟩)]
  simp only [commitW_same me (show lowView F (v r) (.coinOpeners o) id = id from rfl)]
  refine ⟨kept_store (s := s) (.bound id) .., nofun, nofun, nofun,
    fun _ _ => ⟨rfl, ?_, ?_, List.nil_subset _⟩, fun _ n => run_put_ne n _, nofun, nofun⟩
  · have run (y : State E) (z) : ((y.put r (.bound id)).store id z).run r = .bound id := run_put _
    have batch (y : State E) (z) : (y.store id z).batch id = some z := update_self ..
    simp only [settle, run, batch, store_store, bare_store, bare_put, bareRun, bareBatch]
    refine congrArg (fun k => State.store _ id (.committed t k)) (funext fun a => ?_)
    cases blocks[a.val / 7]?
    · rfl
    · simp only [Option.map_some, Option.getD_some, blank, commitW_block]
  · have run (y : State E) (z) : ((y.put r (.bound id)).store id z).run r = .bound id := run_put _
    simp only [run, Shows]

theorem holds_bodies {y} (h : s.run r = .bound rid) : Holds F C ora cell s v r w (.bodies y) := by
  have hd : (lowered s v).run r = .bound rid := congrArg (lowRun (v r)) h
  have hb : (bare C (lowered s v)).run r = .bound rid := congrArg bareRun hd
  by_cases live : ∃ t kept, s.batch rid = some (.committed t kept)
  swap
  · exact holds_refused (step_bodies_no h fun t k e => live ⟨t, k, e⟩) (step_bodies_no hd fun t k e => live ⟨t, k, e⟩)
  obtain ⟨t, kept, batch⟩ := live
  have batch' : (bare C (lowered s v)).batch rid = some (.committed t fun a => (kept a).map fun k => (blank k.1, k.2)) :=
    congrArg (Option.map bareBatch) batch
  have e (u) : dressed (bare C (lowered s v)) r u (.bodies y) = bare C (lowered s v) := by simp only [dressed, hb]
  unfold Holds; dsimp only
  rw [e, e, step_bodies h batch, step_bodies hd batch, step_bodies hb batch', show (lowered s v).secrets = s.secrets from rfl,
    show (bare C (lowered s v)).secrets.id = s.secrets.id from rfl]
  split_ifs with ok no
  · refine ⟨kept_store (s := s) .idle .., nofun, nofun, nofun,
      fun _ _ => ⟨rfl, ?_, ?_, ?_⟩, fun _ n => run_put_ne n _, nofun, nofun⟩
    · have run (y : State E) (z) : ((y.put r .idle).store rid z).run r = .idle := run_put _
      simp only [eval_bind, eval_pure, eval_hash, settle, run, bare_store, bare_put, bareRun, bareBatch, Option.map_map]
      rfl
    · have run (y : State E) (z) : ((y.put r .idle).store rid z).run r = .idle := run_put _
      simp only [eval_bind, eval_pure, run, Shows]
    · rw [listed_bind, listed_pure, listed_hash]
      exact List.cons_subset.2 ⟨List.mem_append_left _ (hashed_first ..), List.nil_subset _⟩
  · refine (no fun a => ⟨(ok a).1, ?_⟩).elim
    have := (ok a).2
    revert this; cases kept a <;> exact id
  · exact dropped
  · exact dropped

theorem holds_openers {μ y kept o} (me : s.secrets.id ∉ C) (h : s.run r = .opened t rid w μ y kept) :
    Holds F C ora cell s v r w (.openers o) := by
  have hd : (lowered s v).run r = .opened t rid (v r) μ y kept := congrArg (lowRun (v r)) h
  have hb : (bare C (lowered s v)).run r = .opened t rid (v r) μ y fun a => (kept a).map blank := congrArg bareRun hd
  let kept' (a : Attempt) := (kept a).map fun k => ({ blank k with opener := (o a s.secrets.id).getD 0 } : Kept E)
  have e (u : Option Digest) : dressed (bare C (lowered s v)) r u (.openers o) =
      (bare C (lowered s v)).put r (.opened t rid (u.getD (v r)) μ y kept') := by
    simp only [dressed, hb, kept', Option.map_map]; rfl
  unfold Holds; dsimp only
  rw [e, e, step_openers h, step_openers hd, step_openers (run_put _), step_openers (run_put _)]
  by_cases alive : s.Alive rid
  swap
  · rw [if_pos alive, if_pos (show ¬ (lowered s v).Alive rid from alive)]; exact refused
  have alive' (z) : ((bare C (lowered s v)).put r z).Alive rid := (bare_alive (C := C) (s := lowered s v)).2 alive
  rw [if_neg (not_not.2 alive), if_neg (not_not.2 (show (lowered s v).Alive rid from alive)), if_neg (not_not.2 (alive' _)),
    if_neg (not_not.2 (alive' _)), show (lowered s v).secrets = s.secrets from rfl]
  by_cases ok : ∀ a, On (fun j => j ∈ t.signers ∧ (kept a).isSome) (o a) ∧ ∀ v ∈ kept a, o a s.secrets.id = some v.opener
  swap
  · rw [if_pos ok, if_pos ok]; exact dropped
  have ok' : ∀ a, On (fun j => j ∈ t.signers ∧ (kept' a).isSome) (o a) ∧ ∀ v ∈ kept' a, o a s.secrets.id = some v.opener := fun a => by
    have := ok a
    simp only [kept', Option.isSome_map]
    refine ⟨this.1, fun k m => ?_⟩
    obtain ⟨k', m', rfl⟩ := Option.map_eq_some_iff.1 m
    rw [this.2 k' m']; rfl
  have sec (z) : ((bare C (lowered s v)).put r z).secrets = bareSecrets C s.secrets := rfl
  rw [if_neg (not_not.2 ok), if_neg (not_not.2 ok), sec, sec, show (bareSecrets C s.secrets).id = s.secrets.id from rfl,
    show (bareSecrets C s.secrets).table = s.secrets.table from rfl, if_neg (not_not.2 ok'), if_neg (not_not.2 ok')]
  let c (a : Attempt) := (kept a).map fun _ => eval (told F C ora cell s.secrets) (pick s.secrets.table.A t rid μ y o a)
  have picked (hid q) (k : ByAttempt (Kept E)) (same : ∀ a, (k a).isSome = (kept a).isSome) :
      eval (told F C ora hid q) (forEach k fun a _ => pick s.secrets.table.A t rid μ y o a) = c := by
    rw [eval_forEach]; funext a
    have := same a
    simp only [c, public_same (hid' := cell) (only_picked (P := Public) (fun _ => trivial) ..) q s.secrets]
    revert this; cases k a <;> cases kept a <;> simp
  have same' (a) : (kept' a).isSome = (kept a).isSome := Option.isSome_map ..
  rw [listed_bind, unlisted (only_forEach fun _ _ _ => only_picked (P := Viewless) (fun _ => trivial) ..), List.append_nil]
  have one (hid q) := picked hid q kept fun _ => rfl
  have two (hid q) := picked hid q kept' same'
  rw [eval_bind, eval_bind, eval_bind, eval_bind]
  simp only [one, two]
  by_cases bad : ∃ a, c a = some none
  · simp only [if_pos bad]; exact dropped
  simp only [if_neg bad, eval_bind, eval_map, eval_hash, eval_forEach, Option.getD_some, Option.getD_none]
  refine ⟨(lowered_put (s := s) (.told t rid _ _) _).symm, nofun, nofun, nofun, fun _ _ => ⟨?_, ?_, ?_, ?_⟩, fun _ n => run_put_ne n _,
    fun _ _ _ _ => ⟨⟨_, rfl⟩, _, _, _, _, run_put _⟩, nofun⟩
  · refine congrArg Graupel.Output.valueShares (funext fun a => ?_)
    simp only [kept']
    cases kept a
    · rfl
    cases (c a).join.join
    · rfl
    exact congrArg some (value_high (low := lowView F (v r) (.openers o)) me _ _ _ _ _ rfl)
  · simp only [settle, run_put, put_put, bare_put, bareRun]
    refine congrArg (fun k => State.put _ r (.told t rid _ k)) (funext fun a => ?_)
    simp only [kept']
    cases kept a
    · rfl
    cases (c a).join.join <;> rfl
  · simp only [run_put, viewOf, Shows]
  · rw [listed_bind, listed_map, unlisted (only_forEach fun _ _ _ => viewless_shareValue ..), listed_hash]
    refine List.cons_subset.2 ⟨List.mem_append_right _ (hashed_later _ ?_), List.cons_subset.2
      ⟨List.mem_append_left _ (hashed_later _ ?_), List.nil_subset _⟩⟩ <;> rw [picked _ _ kept' same', if_neg bad] <;>
      exact hashed_first ..

theorem holds_values {live u} (me : s.secrets.id ∉ C) (h : s.run r = .told t rid w live) : Holds F C ora cell s v r w (.values u) := by
  have hd : (lowered s v).run r = .told t rid (v r) live := congrArg (lowRun (v r)) h
  have hb : (bare C (lowered s v)).run r = .told t rid (v r) fun a => (live a).map fun k => (blank k.1, k.2) := congrArg bareRun hd
  have e (z : Option Digest) : dressed (bare C (lowered s v)) r z (.values u) =
      (bare C (lowered s v)).put r (.told t rid (z.getD (v r)) fun a => (live a).map fun k => (blank k.1, k.2)) := by
    simp only [dressed, hb]
  unfold Holds; dsimp only
  rw [e, e, step_values h, step_values hd, step_values (run_put _), step_values (run_put _)]
  by_cases alive : s.Alive rid
  swap
  · rw [if_pos alive, if_pos (show ¬ (lowered s v).Alive rid from alive)]; exact refused
  have alive' (z) : ((bare C (lowered s v)).put r z).Alive rid := (bare_alive (C := C) (s := lowered s v)).2 alive
  rw [if_neg (not_not.2 alive), if_neg (not_not.2 (show (lowered s v).Alive rid from alive)), if_neg (not_not.2 (alive' _)),
    if_neg (not_not.2 (alive' _)), show (lowered s v).secrets = s.secrets from rfl]
  simp only [Option.isSome_map]
  by_cases ok : On (fun a => (live a).isSome) u
  swap
  · simp only [if_pos ok]; exact dropped
  have sec (z) : ((bare C (lowered s v)).put r z).secrets = bareSecrets C s.secrets := rfl
  simp only [if_neg (not_not.2 ok), sec, eval_bind, eval_map, eval_hash, eval_forEach, Option.getD_some, Option.getD_none]
  refine ⟨kept_put (s := s) .idle, nofun, nofun, nofun, fun _ _ => ⟨?_, ?_, ?_, ?_⟩, fun _ n => run_put_ne n _, nofun,
    fun _ _ _ _ => ⟨_, rfl⟩⟩
  · refine congrArg Graupel.Output.responseShares (funext fun a => ?_)
    beta_reduce
    rcases live a with _ | ⟨k, c⟩
    · rfl
    rcases u a with _ | v'
    · rfl
    have := response_high (F := F) (ora := ora) (cell := cell) (w := F.hash (.values w u)) (low := lowView F (v r) (.values u)) me
      t.signers rid a k (blank k) c v' rfl
    rw [show lowView F (v r) (.values u) (F.hash (.values w u)) = F.hash (.values (v r) u) from rfl] at this
    simp only [Option.bind_some, Option.map_some, Option.getD_some, this]
  · simp only [settle, run_put, put_put, bare_put, bareRun]
  · simp only [run_put, Shows]
  · rw [listed_bind, listed_map, unlisted (only_forEach fun _ _ _ => viewless_shareResponse ..), listed_hash]
    exact List.cons_subset.2 ⟨List.mem_append_right _ (hashed_first ..), List.cons_subset.2
      ⟨List.mem_append_left _ (hashed_first ..), List.nil_subset _⟩⟩

theorem holds (me : s.secrets.id ∉ C) (shows : Shows w (s.run r)) (h : ∀ t, x ≠ .start t) (h' : ∀ S rid I m, x ≠ .sign S rid I m) :
    Holds F C ora cell s v r w x := by
  have hd : (lowered s v).run r = lowRun (v r) (s.run r) := rfl
  cases e : s.run r <;> rw [e] at hd shows <;> cases x <;> first
    | exact (h _ rfl).elim
    | exact (h' _ _ _ _ rfl).elim
    | exact holds_list e
    | exact holds_toss me e
    | exact holds_bodies e
    | (obtain rfl : _ = w := shows; exact holds_openers me e)
    | (obtain rfl : _ = w := shows; exact holds_values me e)
    | exact holds_refused (by simp only [Graupel.step, e]) (by simp only [Graupel.step, hd, lowRun])
theorem pure_step : Pure := fun _ _ _ _ _ _ _ _ _ _ me shows h h' =>
  ⟨noDraw_step _ _ h h', noDraw_step _ _ h h', noDraw_step _ _ h h', noDraw_step _ _ h h', holds me shows h h'⟩
end Graupel.Turns.Crew.Follow
