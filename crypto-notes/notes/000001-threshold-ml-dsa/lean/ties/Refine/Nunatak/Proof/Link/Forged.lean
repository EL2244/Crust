import Refine.Nunatak.Proof.Link.Calls
/-! # The run of the forger is the run against the model -/
noncomputable section
namespace Refine.Nunatak.Code
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

variable {mac : Mac} {c : Corruption} {α β : Type} {M : Names} {n k : ℕ} {N : Notes} {l : Bytes → Bytes} {S : Holder}
  {H : Host} {st : MState} {rho : Rho}
theorem under_map (q : Prog Asks Replies α) (f : α → β) :
    under mac H (f <$> q) st S = (fun r => ((f r.1.1, r.1.2), r.2)) <$> under mac H q st S := by
  unfold under; rw [serve_map, serve_map]
theorem sim_maps {α' β' : Type} {R : α → β → Prop} {R' : α' → β' → Prop} {p q} (h : Sim R (fun _ => False) p q) {f : α → α'}
    {g : β → β'} (i : ∀ a b, R a b → R' (f a) (g b)) : Sim R' (fun _ => False) (f <$> p) (g <$> q) := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.seq fun a b r => .ret (i a b r)
theorem sim_play {x : Run α} {x'} (h : Twin mac c k x x') (p) (r : Rel c M n N l S) : Sim (Match c M (n + k)) (fun _ => False)
    ((play c rho p N x).serve H st) (under mac H (play c rho p { N with link := l } x') st S) := by
  unfold play
  split
  · rw [serve_map, under_map]
    exact sim_maps (h H M n N l S st r) fun a b ⟨l', e, r'⟩ => ⟨l', by rw [e], r'⟩
  · exact .ret ⟨l, rfl, r.more (by omega)⟩
theorem sim_step (m : Step) (r : Rel c M n N l S) : Sim (Match c M (n + (Move.step m).items)) (fun _ => False)
    ((relayStep mac c rho m N).serve H st) (under mac H (relayStep mac c rho m { N with link := l }) st S) := by
  have stay {γ : Type} {j} : Sim (Match c M (n + j)) (fun _ => False) ((pure (none, N) : Below (Said γ × Notes)).serve H st)
      (under mac H (pure (none, { N with link := l })) st S) := .ret ⟨l, rfl, r.more (by omega)⟩
  cases m <;> simp only [relayStep]
  case sign => split; exacts [stay, sim_play (.sign _ _ _ _ _) _ r]
  case signing => split; exacts [stay, sim_play (.signing _ _) _ r]
  case approve =>
    split
    exacts [stay, sim_play (.ite _ (.throw_bind _ _ _) (.approvals _ fun _ _ => rfl)) _ r]
  case cosign p k x =>
    cases (N.approvals p)[k]?
    · exact stay
    · dsimp only; split; exacts [stay, sim_play (.thenForget _ (.cosignFrame _ _ _ _ _ _)) _ r]
  case abandon => exact sim_play (.abandon _) _ r
  case discard => exact sim_play (.discard _ _) _ r
/-- A move whose program only changes the note of p. -/
theorem sim_quiet {x : Run α} {p} {e : Except Abort α} {f : Note → Note} (N₀ : Notes) (r₀ : Rel c M n N₀ l S)
    (run : ∀ l, sem H x { N₀ with link := l } st = pure ((e, Notes.upd { N₀ with link := l } p f), st))
    (hf : ∀ b ∈ (f (N₀.party p)).batches, (Pairs c b.2 ↔ l b.1 = away) ∧ b.1 ∈ M.batches) : Sim (Match c M n) (fun _ => False)
    ((play c rho p N₀ x).serve H st) (under mac H (up (play c rho p { N₀ with link := l } x)) st S) := by
  rw [under_up]
  unfold play
  split
  · rw [serve_map, serve_map, show (x.run.run _).serve H st = _ from run l, show (x.run.run N₀).serve H st = _ from run N₀.link]
    exact .ret ⟨l, rfl, r₀.upd p hf⟩
  · exact .ret ⟨l, rfl, r₀⟩
theorem pairs_honest {ρ : nunatak.Roles} {roles : Roles} (i : IsRoles ρ roles) (h : Pairs c ρ) :
    ¬ (c.At roles 1 ∨ c.At roles 2) := by
  have z (a : c.active = true) : c.role roles = 0 := by
    have : roles 0 = c.party := Fin.ext (i.1.symm.trans (h a))
    unfold Corruption.role; rw [← this, Equiv.symm_apply_apply]
  rintro (⟨a, b⟩ | ⟨a, b⟩) <;> rw [z a] at b <;> cases b
theorem honest_pairs {ρ : nunatak.Roles} {roles : Roles} (i : IsRoles ρ roles) (h : ¬ (c.At roles 1 ∨ c.At roles 2)) : Pairs c ρ := by
  intro a
  have z : c.role roles = 0 := by
    by_contra z
    have : ∀ r : Fin 3, r ≠ 0 → r = 1 ∨ r = 2 := by decide
    exact h ((this _ z).imp (⟨a, ·⟩) (⟨a, ·⟩))
  rw [i.1, ← z]; unfold Corruption.role; rw [Equiv.apply_symm_apply]
/-- The names after a batch. -/
def joined (N : Names) (roles : Roles) (sid : Bytes) (plan : nunatak.engine.Plan) : Names :=
  ⟨N.batches ++ [sid], N.nonces ++ ((List.range plan.fresh.val).map (sid, ·)).map (·, roles),
    N.attempts ++ (List.range plan.attempts.val.length).map (sid, ·), N.plans ++ [(roles, plan)]⟩
theorem prepare_names (N roles sid plan v) : Leaves (·.2 = joined N roles sid plan) (prepare N roles sid plan v) :=
  leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => rfl
/-- The names after a move. -/
def Grown (B : ℕ) (M : Names) (n : ℕ) (r : (α × Notes) × MState) (r' : ((α × Notes) × MState) × Holder) : Prop :=
  ∃ M', M'.batches.length ≤ M.batches.length + B ∧ Match c M' n r r'
theorem rel_batch (r : Rel c M n N l S) {roles sid plan} (run : sid.length = 64 ∧ sid ∉ M.batches) {key key' : Bytes} {S' : Holder}
    (cases : ¬ Pairs c plan.roles ∧ key' = key ∧ key ≠ away ∧ S' = S ∨
      key' = away ∧ ∃ y, key = .ofFn y ∧ S' = { S with keys := (sid, y) :: S.keys })
    (pp : key' = away → Pairs c plan.roles) :
    Rel c (joined M roles sid plan) n { N with names := joined M roles sid plan, link := update N.link sid key }
      (update l sid key') S' := by
  have new := run.2
  have gone : l sid ≠ away := fun e => by
    have := r.keys sid
    rw [if_pos e, r.fresh.1 sid new] at this
    obtain ⟨_, x, -⟩ := this; cases x
  have keep {s} (e : l s = away) : update l sid key' s = away := by rwa [update_of_ne (by rintro rfl; exact gone e)]
  have look {s} (d : s ≠ sid) : S'.keys.lookup s = S.keys.lookup s := by
    rcases cases with ⟨-, -, -, rfl⟩ | ⟨-, y, -, rfl⟩
    exacts [rfl, by simp [List.lookup_cons, beq_false_of_ne d]]
  have same : S'.tagged = S.tagged ∧ S'.won = S.won ∧ S'.tests = S.tests ∧ S'.keys.length ≤ S.keys.length + 1 := by
    rcases cases with ⟨-, -, -, rfl⟩ | ⟨-, y, -, rfl⟩ <;> simp
  have old {s} (m : s ∈ M.batches) : update l sid key' s = l s := update_of_ne (by rintro rfl; exact new m) _ _
  have sub {s} (m : s ∈ M.batches) : s ∈ (joined M roles sid plan).batches := List.mem_append_left _ m
  have ne : sid ≠ [] := fun z => by have := run.1; rw [z] at this; cases this
  refine ⟨rfl, fun s => ?_, same.1 ▸ r.tagged, same.2.1 ▸ r.won,
    fun p b x => ⟨by rw [old (r.held p b x).2]; exact (r.held p b x).1, sub (r.held p b x).2⟩,
    ⟨by simp [joined, r.plans.1], fun s y hy => ?_⟩, ⟨fun s hs => ?_, ?_⟩, same.2.2.1 ▸ r.tests, same.2.1 ▸ r.back,
    fun e he => ⟨fun z => ?_, (r.sealedT e he).2.imp_left sub⟩, by simp [joined, r.long, ne.symm]⟩
  rotate_left 4
  · rw [same.1]
    refine (r.sealedT e he).1 ?_
    rcases (r.sealedT e he).2 with m | m
    · rwa [old m] at z
    · rwa [update_of_ne (by rw [m]; exact ne.symm)] at z
  · by_cases d : s = sid
    · subst d
      simp only [update_self]
      rcases cases with ⟨-, rfl, x, -⟩ | ⟨rfl, y, rfl, rfl⟩
      exacts [by rw [if_neg x], by rw [if_pos rfl]; exact ⟨y, by simp, rfl⟩]
    · simp only [update_of_ne d, look d]; exact r.keys s
  · simp only [joined, Names.batch] at hy
    by_cases m : s ∈ M.batches
    · rw [List.idxOf_append_of_mem m, List.getElem?_append_left (r.plans.1 ▸ List.idxOf_lt_length_iff.2 m)] at hy
      exact ⟨by rw [old m]; exact (r.plans.2 s y hy).1, sub m⟩
    · have lt := (List.getElem?_eq_some_iff.1 hy).1
      have : s ∈ M.batches ++ [sid] := List.idxOf_lt_length_iff.1 (by simpa [r.plans.1] using lt)
      obtain rfl : s = sid := by simpa [m] using this
      rw [List.idxOf_append_of_notMem m, ← r.plans.1] at hy
      obtain rfl : (roles, plan) = y := by simpa using hy
      refine ⟨?_, List.mem_append_right _ (List.mem_singleton_self _)⟩
      rw [update_self]
      refine ⟨fun z => ?_, pp⟩
      rcases cases with ⟨x, -⟩ | ⟨x, -⟩
      exacts [absurd z x, x]
  · simp only [joined, List.mem_append, List.mem_singleton, not_or] at hs
    rw [look hs.2]; exact r.fresh.1 s hs.1
  · have := r.fresh.2; have := same.2.2.2; simp only [joined, List.length_append, List.length_singleton]; omega
theorem sim_move (m : Move) (r : Rel c M n N l S) : Sim (Grown (c := c) m.isBatch.toNat M (n + m.items)) (fun _ => False)
    ((relay mac c rho m N).serve H st) (under mac H (linked mac c rho m { N with link := l }) st S) := by
  have here {γ : Type} {j B p q} (h : Sim (Match (α := γ) c M j) (fun _ => False) p q) :
      Sim (Grown (c := c) B M j) (fun _ => False) p q := h.weaken fun _ _ x => ⟨M, by omega, x⟩
  obtain rfl := r.names
  cases m with
  | step m => exact here (sim_step m r)
  | drop p plan =>
    exact here (sim_quiet (f := fun n => (dropPlan plan { n with working := none }).forget) N r (fun _ => rfl)
      fun b x => r.held p b (by have := (forget_batches _).subset x; exact this))
  | work p y => exact here (sim_quiet (f := ({ · with working := y.map workOf })) N r (fun _ => rfl) (r.held p))
  | keep sid i =>
    refine here ?_
    simp only [linked, relay]
    cases e : N.names.plans[N.names.batch (bytes sid.val)]? with
    | none => exact .ret ⟨l, rfl, r⟩
    | some y =>
      obtain ⟨roles, plan⟩ := y
      dsimp only
      split
      · exact .ret ⟨l, rfl, r⟩
      have r₀ : Rel c N.names n { N with kept := (bytes sid.val, roles (roleOf i)) :: N.kept } l S :=
        ⟨rfl, r.keys, r.tagged, r.won, r.held, r.plans, r.fresh, r.tests, r.back, r.sealedT, r.long⟩
      cases o : keep (bytes sid.val) plan { N.party (roles (roleOf i)) with working := none } with
      | error a =>
        refine sim_quiet (e := .error a) (f := fun n => (dropPlan plan { n with working := none }).forget) _ r₀ (fun l' => ?_)
          fun b x => r.held _ b (by have := (forget_batches _).subset x; exact this)
        rw [sem_thenForget (N' := Notes.upd _ _ fun n => dropPlan plan { n with working := none }) (e := .error a) (st' := st), upd_upd]
        · rfl
        rw [sem_bind_ok _ _ _ (sem_change' ..), sem_bind_ok _ _ _ (sem_me ..), upd_party, o]
        dsimp only
        rw [sem_bind_ok _ _ _ (sem_change' ..), upd_upd]; rfl
      | ok n' =>
        refine sim_quiet (e := .ok ()) (f := fun _ => n'.forget) _ r₀ (fun l' => ?_) fun b x => ?_
        · rw [sem_thenForget (N' := Notes.upd _ _ fun _ => n') (e := .ok ()) (st' := st), upd_upd]
          · rfl
          rw [sem_bind_ok _ _ _ (sem_change' ..), sem_bind_ok _ _ _ (sem_me ..), upd_party, o]
          dsimp only
          rw [sem_change', upd_upd]; rfl
        · have x := (forget_batches _).subset x
          unfold keep at o
          cases w : List.mapM (findNonce { N.party (roles (roleOf i)) with working := none } plan.roles) (plan.old.val.map oldName) with
          | error => rw [w] at o; cases o
          | ok old =>
            rw [w] at o; cases o
            rcases List.mem_append.1 x with x | x
            · exact r.held _ b x
            · obtain rfl := List.mem_singleton.1 x; exact r.plans.2 _ _ e
  | batch roles sid plan v =>
    simp only [linked, relay]
    split
    swap; exact .ret ⟨_, by omega, l, rfl, r⟩
    rename_i run
    have rest (key key' : Bytes) (S' : Holder) (r' : Rel c (joined N.names roles sid plan) n
        { N with names := joined N.names roles sid plan, link := update N.link sid key } (update l sid key') S') :
        Sim (Grown (c := c) 1 N.names n) (fun _ => False)
          ((prepare N.names roles sid plan v >>= fun y => pure (some y.1, { N with names := y.2, link := update N.link sid key })).serve H st)
          (under mac H (up (prepare N.names roles sid plan v) >>= fun y =>
            pure (some y.1, { N with names := y.2, link := update l sid key' })) st S') := by
      rw [serve_seq, under_bind, under_up, bind_map_left]
      refine (Sim.refl (leaves_serve (prepare_names N.names roles sid plan v) H st)).seq fun a b e => ?_
      obtain ⟨rfl, e⟩ := e
      exact .ret ⟨joined N.names roles sid plan, by simp [joined], update l sid key', rfl, by dsimp only at e ⊢; rw [e]; exact r'⟩
    by_cases d : c.At roles 1 ∨ c.At roles 2
    · rw [if_pos d]
      refine .draw _ fun y => rest _ _ S (rel_batch r ⟨run.1, run.2.1⟩ (.inl ⟨fun x => pairs_honest run.2.2.2.2.1 x d, ?_, ?_, rfl⟩) ?_)
      · simp [linkKey, d]
      · intro x; have := congrArg List.length x; simp [linkKey, away] at this
      · intro x; have := congrArg List.length x; simp [away] at this
    · rw [if_neg d]
      refine .draw _ fun y => ?_
      have := rest (linkKey c roles v y) away _ (rel_batch r ⟨run.1, run.2.1⟩ (.inr ⟨rfl, y, by simp [linkKey, d], rfl⟩) fun _ => honest_pairs run.2.2.2.2.1 d)
      have e : (if (S.keys.lookup sid).isSome then S else { S with keys := (sid, y) :: S.keys }) =
          { S with keys := (sid, y) :: S.keys } := by rw [r.fresh.1 sid run.2.1]; rfl
      rw [← e] at this
      exact this

/-- The whole run, with the counts of batches and items that are left. -/
theorem sim_all (A : Prog Move Move.Reply β) (r : Rel c M n N l S) : Sim (fun a b => (a.1.2.forged = true ↔ b.2.won = true) ∧
      ∀ B T, A.Calls Move.isBatch B → Delivers A T → b.2.keys.length ≤ M.batches.length + B ∧ b.2.tests ≤ n + T) (fun _ => False)
    ((A.serve (relay mac c rho) N).serve H st) (under mac H (A.serve (linked mac c rho) { N with link := l }) st S) := by
  induction A generalizing M n N l S st with
  | ret a => exact .ret ⟨⟨r.won, r.back⟩, fun _ _ _ _ => ⟨r.fresh.2.trans (Nat.le_add_right ..), r.tests.trans (Nat.le_add_right ..)⟩⟩
  | draw p k ih => exact .draw p fun x => (ih x r).weaken fun _ _ y => ⟨y.1, fun B T a b => y.2 B T (a x) (b x)⟩
  | ask m k ih =>
    show Sim _ _ ((relay mac c rho m N >>= _).serve H st) (under mac H (linked mac c rho m _ >>= _) st S)
    rw [serve_seq, under_bind]
    refine (sim_move m r).seq fun a b ⟨M', g, l', e, r'⟩ => ?_
    rw [e]
    refine (ih a.1.1 r').weaken fun _ _ y => ⟨y.1, fun B T u v => ?_⟩
    have := y.2 _ _ (u.2 a.1.1) (v.2 a.1.1)
    have := u.1; have := v.1
    omega
theorem Sim.right {R : α → β → Prop} {p q} (h : Sim R (fun _ => False) p q) : Leaves (fun b => ∃ a, R a b) q := by
  induction h with
  | ret r => exact ⟨_, r⟩
  | draw l _ ih => exact ih
  | bad b => exact leaves_mono b fun _ x => x.elim
theorem sim_forger (A : Adversary β) : Sim (fun a S => (a.2.forged = true ↔ S.won = true) ∧ ∀ B T,
      (∀ x, (A.rest x).Calls Move.isBatch B ∧ Delivers (A.rest x) T) → S.keys.length ≤ B ∧ S.tests ≤ T) (fun _ => False)
    (modelRun mac c A) (macGame mac (forger mac c A)) := by
  refine .draw _ fun rho => .draw _ fun s => ?_
  show Sim _ _ (A.first _ >>= _) (Prod.snd <$> (closed (A.first _) >>= _).serve (holder mac) _)
  rw [serve_seq, serve_closed, bind_map_left, map_bind]
  refine (Sim.refl (leaves_true _)).seq fun a b e => ?_
  obtain ⟨rfl, -⟩ := e
  have r : Rel c noNotes.names 0 noNotes noNotes.link ⟨[], [], 0, false⟩ :=
    ⟨rfl, fun _ => by simp [noNotes, away], by simp, by simp [noNotes], by simp [noNotes], ⟨rfl, by simp [noNotes]⟩,
      ⟨fun _ _ => rfl, le_rfl⟩, le_rfl, by simp, by simp [noNotes], by simp [noNotes]⟩
  dsimp only
  rw [serve_seq, map_bind, ← bind_pure_comp]
  exact (sim_all (A.rest a.2) r).seq fun _ _ y => .ret ⟨y.1, fun B T h => by simpa [noNotes] using y.2 B T (h _).1 (h _).2⟩
theorem Sim.flip {R : α → β → Prop} {p q} (h : Sim R (fun _ => False) p q) (np : ∀ q : world.Prog β, ¬ Leaves (fun _ => False) q) :
    Sim (fun b a => R a b) (fun _ => False) q p := by
  induction h with
  | ret r => exact .ret r
  | draw l _ ih => exact .draw l ih
  | bad b => exact absurd b (np _)
theorem never (q : world.Prog β) : ¬ Leaves (fun _ => False) q := by
  induction q with
  | ret a => exact id
  | draw l k ih => intro h; obtain ⟨b, -⟩ := l.support_nonempty; exact ih b (h b)
  | ask e => exact e.elim
theorem forged : Forged := fun mac c β A => by
  refine ⟨le_antisymm ?_ ?_, fun B T h => pr_zero (leaves_mono (sim_forger A).right fun S ⟨_, y⟩ => ?_)⟩
  · have := (sim_forger (mac := mac) (c := c) A).pr_le (E := (·.2.forged = true)) (F := (·.won = true)) fun _ _ y => y.1.1
    rwa [pr_zero (E := fun _ => False) (leaves_mono (leaves_true _) fun _ _ => id), add_zero] at this
  · have := ((sim_forger (mac := mac) (c := c) A).flip never).pr_le (E := (·.won = true)) (F := (·.2.forged = true))
      fun _ _ y => y.1.2
    rwa [pr_zero (E := fun _ => False) (leaves_mono (leaves_true _) fun _ _ => id), add_zero] at this
  · have := y.2 B T h; omega
theorem secureMac (h : Secure) : SecureMac := fun W C mac c pair N L A hp hN hL => by
  have a := h W C mac c pair N L A hp hN hL
  have b := (forged mac c _ A).1
  unfold Bounded
  dsimp only at a ⊢
  exact ⟨by linarith [a.1], by linarith [a.2]⟩

end Refine.Nunatak.Code
