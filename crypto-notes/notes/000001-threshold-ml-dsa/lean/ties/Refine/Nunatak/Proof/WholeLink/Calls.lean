import Refine.Nunatak.Proof.WholeLink.Duo
/-! # The calls of a batch in the two runs -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Call Plan Request Sid B32 PairKey hiddenKey RState RandState Seed RAsk Bad Hook engine)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Sim LinkAsk Holder holder away leaves_bind leaves_true leaves_map leaves_mono)
open nunatak (Abort)
open Refine.Nunatak.Code (Rel Pairs pairs_honest honest_pairs rel_batch)
namespace Play
variable {Y : Play} {α β : Type} {δ δ' δ'' n d k j : ℕ} {B : Books} {u : Engines} {D : Drawn} {l : Bytes → Bytes} {S : Holder}
  {F : Z → Prop} {G : α → Z → Prop} {H : β → Z → Prop} {p : Party}
def Stable (F : Z → Prop) : Prop := ∀ z z', Grows z z' → F z → F z'
theorem Duo.next {x : Act α} {f : α → Act β} (h : Y.Duo δ δ' 0 F x G) (hf : ∀ a, Y.Duo δ' δ'' j (G a) (f a) H) :
    Y.Duo δ δ'' j F (x >>= f) H := Nat.zero_add j ▸ h.bind hf
theorem Duo.pre {x : Act α} {F'} (h : Y.Duo δ δ' k F x G) (f : ∀ z, F' z → F z) : Y.Duo δ δ' k F' x G := h.mono f (fun _ _ => id) le_rfl
theorem Duo.have {x : Act α} {P : Prop} (f : ∀ z, F z → P) (h : P → Y.Duo δ δ' k F x G) : Y.Duo δ δ' k F x G :=
  fun n d B u D l S i p => h (f _ p) n d B u D l S i p
theorem Duo.done (a : α) : Y.Duo 0 0 k F (Pure.pure a) fun _ _ => True := (Duo.pure a).mono (fun _ => id) (fun _ _ _ => trivial) (by omega)
theorem leaves_and {Q : Type} {R : Q → Type} {P P' : α → Prop} {q : Prog Q R α} (a : Leaves P q) (b : Leaves P' q) :
    Leaves (fun x => P x ∧ P' x) q := by
  induction q with
  | ret => exact ⟨a, b⟩
  | draw l k ih => exact fun x => ih x (a x) (b x)
  | ask l k ih => exact fun x => ih x (a x) (b x)
theorem the_some {γ : Type} {P : γ → Prop} {a} (h : the P = some a) : P a := by
  unfold the at h; split at h
  · cases h; exact Exists.choose_spec ‹_›
  · cases h
theorem same (x) (v : Level x) (u : Engines) : Leaves (fun r => Same u.1.1 r.2.1.1) (Y.parties x u) := host_same _ _ _ _ _ _ _ x v _ _
theorem run_asks (x B) : (asks x).run.run B = (fun a => (.ok a, B)) <$> call (R := Answering) (.inr x) := rfl
theorem run_given {γ : Type} {y : Act (Option γ)} {x} {g : Answering x → Option γ}
    (e : ∀ B, y.run.run B = (fun a => (.ok (g a), B)) <$> call (R := Answering) x) (B) :
    (y >>= given).run.run B = (fun a => ((g a).elim (.error none) .ok, B)) <$> call (R := Answering) x := by
  rw [ex_bind, e, bind_map_left, ← bind_pure_comp]
  exact congrArg _ (funext fun a => by cases g a <;> rfl)
theorem Duo.given {γ : Type} {y : Act (Option γ)} {f : γ → Act β} {G : γ → Z → Prop} (h : Y.Duo δ δ' 0 F (y >>= Batch.given) G)
    (hf : ∀ a, Y.Duo δ' δ'' j (G a) (f a) H) : Y.Duo δ δ'' j F (y >>= fun a => Batch.given a >>= f) H := by
  rw [← LawfulMonad.bind_assoc]; exact h.next hf
theorem Duo.level (x : Batch.Ask) (v : Level (.inr x)) (k : ∀ u, shows Y.c (.inr x) u = none) (s : Stable F) :
    Y.Duo 0 0 0 F (asks x) fun _ => F :=
  .call (.inr x) k (f := .ok) (fun u h => leaves_mono (same _ v u) fun _ a => ⟨a.1, a.2, s _ _ a.1 h⟩) (run_asks x)
theorem Duo.opt {γ : Type} (o : Option γ) : Y.Duo 0 0 0 F (Batch.given o) fun _ => F := by
  cases o
  exacts [.throw _, (Duo.pure _).mono (fun _ => id) (fun _ _ h => h.2) le_rfl]
theorem Duo.nameOf (rq) (s : Stable F) : Y.Duo 0 0 0 F (Batch.nameOf rq) fun v z => v = Y.T.1 (.sid rq) ∧ F z :=
  .call (.inl (.inr (.sid rq))) (fun _ => rfl) (f := .ok) (fun u h => leaves_mono
    (leaves_and (same (.inl (.inr (.sid rq))) trivial u) (show Leaves (·.1 = Y.T.1 (.sid rq)) _ from rfl)) fun _ a => ⟨a.1.1, a.1.2, a.2, s _ _ a.1.1 h⟩)
    fun _ => rfl
theorem Duo.holdsOld (plan) : Y.Duo 0 0 0 F (Batch.holdsOld p plan) fun _ => F := .get (fun _ _ => rfl) fun B => by
  cases (plan.old.val.map oldName).mapM (findNonce (B.notes.party p) plan.roles)
  exacts [.throw _, (Duo.pure _).mono (fun _ h => h.1) (fun _ _ h => h.2) le_rfl]
theorem Duo.idle : Y.Duo 0 0 0 F (Batch.idle p) fun _ => F := .get (fun _ _ => rfl) fun B => by
  refine Duo.pre (F := F) ?_ fun _ h => h.1
  have a : Y.Duo 0 0 0 F (Pure.pure ()) fun _ => F := (Duo.pure _).mono (fun _ h => h) (fun _ _ h => h.2) le_rfl
  rcases B.stage p with _ | _ | _ | _ | _
  exacts [a, .throw _, .throw _, a, .throw _]
theorem Duo.leave : Y.Duo δ δ 0 F (Batch.enter p none) fun _ => F := Duo.enter p fun _ _ _ h => by cases h
theorem drop_batches (n : Note) : ((n.working.bind (·.drops)).elim id dropPlan n).batches ⊆ n.batches := by
  cases n.working.bind (·.drops) <;> exact List.Subset.refl _
theorem Duo.quit (e) : Y.Duo 0 δ k F (Batch.quit p e : Act α) G :=
  (Duo.note p drop_batches).next fun _ => Duo.leave.next fun _ => .throw _
theorem Duo.unseen (rq) (s : Stable F) : Y.Duo 0 0 0 F (Batch.unseen p rq) fun v z => v = Y.T.1 (.sid rq) ∧ F z :=
  (Duo.nameOf rq s).next fun _ => .get (fun _ _ => rfl) fun _ => .ite _ (.throw _)
    ((Duo.pure _).mono (fun _ h => h.1) (fun _ _ h => h.1 ▸ h.2) le_rfl)
theorem ora (z s) : Leaves (·.1 = Y.T.1 z) ((Y.toBoard.hook Y.ρ).ora (.inr z) s) := rfl
theorem Duo.begin (plan) : Y.Duo 0 0 0 F (Batch.begin p plan) fun _ _ => True := by
  refine Duo.idle.next fun _ => ?_
  cases e : the fun m => IsPlan plan m ∧ m.Ok with
  | none => exact .throw _
  | some m =>
    refine .ite _ (.throw_bind _ _) ((Duo.holdsOld plan).next fun _ => Duo.given (δ' := 1)
      (G := fun v z => ∃ r ∈ z.runs[z.runs.length - 1]?, r.plan = m ∧ r.own = v) ?_ fun n₁ => Duo.newRun.next fun run =>
        (Duo.enter p fun z h x hx => ?_).next fun _ => .done _)
    · refine .call (.inr (.pass (.start m) rfl)) (fun _ => rfl) (fun u _ => leaves_map (leaves_mono (start_grows _ ..) ?_))
        (run_given (g := id) (run_asks _))
      rintro ⟨_ | v, z, s⟩ h
      exacts [⟨h.1, h.2⟩, ⟨h.1, h.2.1, by obtain ⟨r, a, -, b⟩ := h.2.2; exact ⟨r, by rw [h.2.1]; exact a, b⟩⟩]
    · cases hx
      exact ⟨(the_some e).1, by rw [show run = z.runs.length - 1 by omega]; exact h.2⟩
theorem Duo.join (roles x) : Y.Duo 0 0 0 F (Batch.join p roles x) fun _ _ => True := by
  refine Duo.idle.next fun _ => ?_
  cases e : readBegin x with
  | none => exact .throw _
  | some y =>
    obtain ⟨plan, m, n₁⟩ := y
    refine .ite _ (.throw_bind _ _) ((Duo.holdsOld plan).next fun _ => Duo.given (δ' := 1)
      (G := fun v z => Named z (z.runs.length - 1) plan ⟨m, n₁, v.1⟩ (Y.T.1 (.sid ⟨m, n₁, v.1⟩))) ?_ fun v => Duo.newRun.next fun run =>
        (Duo.enter p fun z h x hx => ?_).next fun _ => .done _)
    · refine .call (.inr (.pass (.join m n₁) rfl)) (fun _ => rfl) (fun u _ => leaves_map (leaves_mono (join_grows _ ora ..) ?_))
        (run_given (g := id) (run_asks _))
      rintro ⟨_ | v, z, s⟩ h
      exacts [⟨h.1, h.2⟩, ⟨h.1, h.2.1, (the_some e).1, h.2.2.1, by rw [h.2.1]; exact h.2.2.2⟩]
    · cases hx
      show Named z run _ _ _
      rw [show run = z.runs.length - 1 by omega]; exact h.2
theorem Duo.ask (tr x) : Y.Duo 0 0 0 F (Batch.ask tr p x) fun _ _ => True := .get (fun _ _ => rfl) fun B => by
  rcases e : B.stage p with _ | ⟨run, plan, m, n₁⟩ | _ | _ | _
  case some.begun =>
    refine Duo.pre (F := fun z => Y.Fits z (.begun run plan m n₁)) ?_ fun _ h => h.2 p _ e
    dsimp only
    refine .ite _ (.quit _) (Duo.leave.next fun _ => Duo.given (δ' := 0)
      (G := fun _ z => Y.Fits z (.asked run plan ⟨m, n₁, toB32 x⟩)) ?_ fun v =>
        (Duo.enter p fun z h x hx => by cases hx; exact h).next fun _ => .done _)
    refine .call (.inr (.pass (.adopt run (toB32 x)) rfl)) (fun _ => rfl)
      (fun u h => leaves_map (leaves_mono (adopt_same _ ora ..) ?_)) (run_given (g := id) (run_asks _))
    obtain ⟨a, r, b, rfl, rfl⟩ := h
    rintro ⟨_ | v, z, s⟩ h
    · exact h.1
    · obtain ⟨r', w⟩ := h.2 rfl r b
      exact ⟨h.1.1, h.1.2, a, w.2.2.2, r', w.1, w.2.1, w.2.2.1⟩
  all_goals exact .quit _
theorem Duo.deal (tr roles x) : Y.Duo 0 0 0 (fun _ => True) (Batch.deal tr p roles x) fun _ _ => True := by
  refine .ite _ (.throw_bind _ _) ?_
  cases readRequest tr (x.take (x.length - 64)) with
  | none => exact .throw _
  | some rq =>
    refine .ite _ (.throw_bind _ _) ((Duo.level _ (by trivial) (fun _ => rfl) fun _ _ _ => id).next fun a => ?_)
    cases a
    exacts [.throw _, .done _]
theorem stable_named {run plan rq sid} : Stable fun z => Named z run plan rq sid := fun _ _ g h => h.grow g
theorem Duo.dealt (x) : Y.Duo 0 0 0 F (Batch.dealt p x) fun _ _ => True := .get (fun _ _ => rfl) fun B => by
  rcases e : B.stage p with _ | _ | ⟨run, plan, rq⟩ | _ | _
  case some.asked =>
    refine Duo.pre (F := fun z => Named z run plan rq (Y.T.1 (.sid rq))) ?_ fun _ h => h.2 p _ e
    refine Duo.leave.next fun _ => (Duo.unseen rq stable_named).next fun sid => .have (fun _ h => h.1) fun w => ?_
    subst w
    refine Duo.pre (F := fun z => Named z run plan rq (Y.T.1 (.sid rq))) ?_ fun _ h => h.2
    rcases framed x with _ | ⟨one, two⟩
    · exact .throw _
    exact (Duo.holdsOld plan).next fun _ => .ite _ (.throw_bind _ _) ((Duo.level _ (by trivial) (fun _ => rfl) stable_named).next fun _ =>
      (Duo.opt _).next fun _ => (Duo.opt _).next fun _ => (Duo.see p _).next fun _ =>
        (Duo.enter p fun z h x hx => by cases hx; exact h).next fun _ => .done _)
  all_goals exact .quit _

/-! ## The finish of a batch -/

theorem roles_of {plan : nunatak.engine.Plan} {m : Plan} (h : IsPlan plan m) : IsRoles plan.roles m.roles := h.roles
theorem pairs_same {r r' : nunatak.Roles} {ρ : Roles} (a : IsRoles r ρ) (b : IsRoles r' ρ) : Pairs Y.c r ↔ Pairs Y.c r' := by
  unfold Pairs; rw [a.1, b.1]
theorem hidden_iff {r : nunatak.Roles} {ρ : Roles} (a : IsRoles r ρ) : hiddenKey Y.c (ρ 0) ↔ Pairs Y.c r := by
  unfold hiddenKey Pairs; rw [a.1]; exact forall_congr' fun _ => Fin.ext_iff
/-- What is left once the batch has its name among the names. -/
def rest (p : Party) (plan : nunatak.engine.Plan) (sid : Sid) (out : Option Bytes) : Act (Option Bytes) := do
  modify fun B => { B with notes := { B.notes with kept := (b64Bytes sid, p) :: B.notes.kept } }
  match keep (b64Bytes sid) plan ((← get).notes.party p) with
  | .ok n => Batch.note p fun _ => n
  | .error e => refuse e
  pure out
theorem rest_sim {run plan rq sid out} (i : Y.Good 0 n d B u D l S) (h : Named u.1.1 run plan rq sid)
    (m : b64Bytes sid ∈ B.notes.names.batches) : Pace (Y.Out 0 n d fun _ _ => True) (Dead n d) (fun b => Off b.1.2)
      (Y.right (lifted ((rest p plan sid out).run.run (relink B l))) u S) (Y.left ((rest p plan sid out).run.run B) u D) := by
  rcases i.one with o | o
  · exact i.stop (.inl o) le_rfl le_rfl _ _
  have i' : Y.Good 0 n d { B with notes := { B.notes with kept := (b64Bytes sid, p) :: B.notes.kept } } u D l S :=
    have r := i.rel
    ⟨⟨rfl, r.keys, r.tagged, r.won, r.held, r.plans, r.fresh, r.tests, r.back, r.sealedT, r.long⟩, i.stages, i.runs, i.one,
      i.origin, i.fresh, i.count⟩
  have run (l) : (rest p plan sid out).run.run (relink B l) = match keep (b64Bytes sid) plan (B.notes.party p) with
      | .ok n' => pure (.ok out, relink { B with notes := (Notes.upd { B.notes with kept := (b64Bytes sid, p) :: B.notes.kept } p fun _ => n') } l)
      | .error e => pure (.error (some e), relink { B with notes := { B.notes with kept := (b64Bytes sid, p) :: B.notes.kept } } l) := by
    show ExceptT.run (match keep (b64Bytes sid) plan (B.notes.party p) with | .ok n => _ | .error e => _ : Act _) _ = _
    cases keep (b64Bytes sid) plan (B.notes.party p) <;> rfl
  rw [run l, show (rest p plan sid out).run.run B = _ from run B.notes.link]
  cases w : keep (b64Bytes sid) plan (B.notes.party p) with
  | error e => exact .ret ⟨l, rfl, i'⟩
  | ok n' =>
    refine .ret ⟨l, rfl, ⟨i'.rel.upd p (f := fun _ => n') fun b x => ?_, i.stages, i.runs, i.one, i.origin, i.fresh, i.count⟩, trivial⟩
    unfold keep at w
    cases v : List.mapM (findNonce (B.notes.party p) plan.roles) (plan.old.val.map oldName) with
    | error => rw [v] at w; cases w
    | ok old =>
      rw [v] at w; cases w
      rcases List.mem_append.1 x with x | x
      · exact i.rel.held p b x
      obtain rfl := List.mem_singleton.1 x
      obtain ⟨y, e⟩ : ∃ y, B.notes.names.plans[B.notes.names.batch (b64Bytes sid)]? = some y :=
        ⟨_, List.getElem?_eq_getElem (i.rel.plans.1 ▸ List.idxOf_lt_length_iff.2 m)⟩
      obtain ⟨a, rq', sd, b, c, f⟩ := i.origin _ y e
      obtain rfl := Y.h.1 c
      obtain rfl : rq' = rq := o _ b _ h.2.1 rfl
      exact ⟨(pairs_same (roles_of h.1) (f ▸ a)).trans (i.rel.plans.2 _ y e).1, m⟩
theorem batch_new {N : Names} {sid s : Bytes} (e : N.plans.length = N.batches.length) (new : sid ∉ N.batches) (roles plan) :
    (joinNames N roles sid plan).plans[(joinNames N roles sid plan).batch s]? =
      if s = sid then some (roles, plan) else N.plans[N.batch s]? := by
  simp only [joinNames, Names.batch]
  by_cases m : s ∈ N.batches
  · rw [if_neg (by rintro rfl; exact new m), List.idxOf_append_of_mem m,
      List.getElem?_append_left (e ▸ List.idxOf_lt_length_iff.2 m)]
  · rw [List.idxOf_append_of_notMem m, List.idxOf_eq_length m, ← e]
    split
    · subst s; simp
    · rw [List.idxOf_cons_ne _ (Ne.symm ‹_›)]; simp
theorem joined_good {run plan rq sid} (i : Y.Good 0 n d B u D l S) (h : Named u.1.1 run plan rq sid)
    (new : b64Bytes sid ∉ B.notes.names.batches) {key key' : B32} {D' S'}
    (cases : ¬ hiddenKey Y.c (rq.plan.roles 0) ∧ key' = key ∧ D' = D ∧ S' = S ∨ hiddenKey Y.c (rq.plan.roles 0) ∧ ∃ y,
      key = toB32 (.ofFn y) ∧ D' = update D (rq.plan.roles 0, sid) (some y) ∧ S' = { S with keys := (b64Bytes sid, y) :: S.keys }) :
    Y.Good 0 n (d + 1) { B with notes := { B.notes with
      names := joinNames B.notes.names rq.plan.roles (b64Bytes sid) plan
      link := update B.notes.link (b64Bytes sid) (b32Bytes key) } } u D' (update l (b64Bytes sid) (b32Bytes key')) S' := by
  have ro := roles_of h.1
  have at' := fun s => batch_new (s := s) i.rel.plans.1 new rq.plan.roles plan
  have hid : ¬ (Y.c.At rq.plan.roles 1 ∨ Y.c.At rq.plan.roles 2) ↔ hiddenKey Y.c (rq.plan.roles 0) :=
    ⟨fun x => (hidden_iff ro).2 (honest_pairs ro x), fun x => pairs_honest ro ((hidden_iff ro).1 x)⟩
  have long (k : B32) : b32Bytes k ≠ away := fun x => by have := congrArg List.length x; simp [b32Bytes, bitBytes, away] at this
  refine ⟨?_, i.stages, i.runs, i.one, fun s y e => ?_, fun y m => ?_, by have := i.count; simp [joinNames]; omega⟩
  · have e : masked Y.c { B.notes with
        names := joinNames B.notes.names rq.plan.roles (b64Bytes sid) plan, link := update l (b64Bytes sid) (b32Bytes key') } =
        update (masked Y.c { B.notes with link := l }) (b64Bytes sid)
          (if hiddenKey Y.c (rq.plan.roles 0) then away else b32Bytes key') := by
      funext s
      simp only [masked, at' s]
      by_cases w : s = b64Bytes sid
      · subst w; simp only [if_true, update_self, Option.mem_def, Option.some.injEq, exists_eq_left', hid]
      · simp only [if_neg w, update_of_ne w, masked]
    have j : joinNames B.notes.names rq.plan.roles (b64Bytes sid) plan = Code.joined B.notes.names rq.plan.roles (b64Bytes sid) plan := by
      simp [joinNames, Code.joined]
    refine e ▸ ?_
    simp only [j]
    refine rel_batch i.rel ⟨Y.h.2.1 sid, new⟩ ?_ fun x => ?_
    · rcases cases with ⟨a, rfl, -, b⟩ | ⟨a, y, b, -, c⟩
      · exact .inl ⟨fun x => a ((hidden_iff ro).2 x), if_neg a, long _, b⟩
      · exact .inr ⟨if_pos a, y, b ▸ b32Bytes_toB32 (by simp), c⟩
    · by_contra w
      rw [if_neg fun a => w ((hidden_iff ro).1 a)] at x
      exact long _ x
  · rw [show _ = _ from at' s] at e
    split at e
    · cases e; exact ⟨ro, rq, sid, h.2.1, ‹_›, rfl⟩
    · exact i.origin s y e
  · simp only [joinNames, List.mem_append, List.mem_singleton, not_or] at m
    rcases cases with ⟨-, -, rfl, -⟩ | ⟨-, k, -, rfl, -⟩
    · exact i.fresh y m.1
    · rw [update_of_ne (by rintro rfl; exact m.2 rfl)]; exact i.fresh y m.1
theorem duo_after (run plan rq sid out) :
    Y.Duo 0 0 1 (fun z => Named z run plan rq sid) (Batch.after p run plan rq sid out) fun _ _ => True := by
  obtain ⟨out, _ | _⟩ := out
  · exact (Duo.enter p (s := some (.running run plan rq sid)) fun z h x hx => by cases hx; exact h).next fun _ => .done _
  intro n d B u D l S i h
  by_cases off : Off u
  · exact i.stop off le_rfl (by omega) _ _
  let x : Batch.Ask := .pass (.onlineKey run) rfl
  let f (B : Books) (a : Option B32) : Above (Except (Option Abort) (Option Bytes) × Books) := a.elim (Pure.pure (.error none, B)) fun key =>
    (rest p plan sid out).run.run { B with notes := { B.notes with
      names := joinNames B.notes.names rq.plan.roles (b64Bytes sid) plan, link := update B.notes.link (b64Bytes sid) (b32Bytes key) } }
  have run' (l) : (Batch.after p run plan rq sid (out, true)).run.run (relink B l) = if b64Bytes sid ∉ B.notes.names.batches then
      call (R := Answering) (.inr x) >>= f (relink B l) else (rest p plan sid out).run.run (relink B l) := by
    show ExceptT.run (if b64Bytes sid ∉ B.notes.names.batches then _ else _ : Act _) _ = _
    split
    · exact congrArg (Prog.ask (Sum.inr x)) (funext fun a : Option B32 => by cases a <;> rfl)
    · rfl
  rw [run' l, show (Batch.after p run plan rq sid (out, true)).run.run B = _ from run' B.notes.link]
  split
  swap
  · exact rest_sim (i.more le_rfl (by omega)) h (not_not.1 ‹_›)
  rename_i new
  obtain ⟨r, e, q, s⟩ := h.2.2
  have sh : shows Y.c (.inr x) u = if hiddenKey Y.c (rq.plan.roles 0) then some (rq.plan.roles 0, sid) else none := by
    simp only [x, shows, show u.1.1.runs[run]? = some r from e, q, s, Option.bind_some]
  have lv := leaves_and (same (Y := Y) (.inr x) trivial u) (Y.toBoard.key_leaves Y.ρ run rfl u)
  have sw : ∃ v, Y.toBoard.shown Y.ρ run u = some v := by
    simp only [Board.shown, show u.1.1.runs[run]? = some r from e, q, s, Option.bind_some, Option.map_some]; exact ⟨_, rfl⟩
  obtain ⟨v, sw⟩ := sw
  have m : b64Bytes sid ∈ (joinNames B.notes.names rq.plan.roles (b64Bytes sid) plan).batches := by simp [joinNames]
  rw [lifted, via_bind, right_bind, left_bind]
  by_cases hid : hiddenKey Y.c (rq.plan.roles 0)
  · rw [if_pos hid] at sh
    have a : Y.left (call (.inr x)) u D = .draw (unif Tag32) fun k => (fun r => ((some (toB32 (.ofFn k)), r.2),
        update D (rq.plan.roles 0, sid) (some k))) <$> Y.parties (.inr x) u := by
      unfold left
      rw [serve_call, keyed, sh]
      simp only [Option.elim, serve_seq, serve_call, keeps, i.fresh (rq.plan.roles 0, sid) new, serve_map, serve_inner, Functor.map_map]
      refine congrArg (Prog.draw _) (funext fun k => ?_)
      simp only [swap, x] at sh ⊢
      rw [sh]
      show _ <$> _ = _
      congr!
    have b : Y.right ((call (R := Answering) (.inr x)).via fun y => call (R := Two Answering LinkAsk.Reply) (.inl y)) u S =
        .draw (unif Tag32) fun k => (·, { S with keys := (b64Bytes sid, k) :: S.keys }) <$> Y.parties (.inr x) u := by
      unfold right
      rw [via_call, serve_call, keeping, if_neg (show ¬ (Bad u.1.1 ∨ u.2) from off), sh]
      simp only [Option.elim, serve_seq, serve_call, holder, i.rel.fresh.1 _ new, Code.serve_closed]
      rfl
    rw [a, b]
    refine .draw _ fun k => ?_
    show Pace _ _ _ (_ <$> _ >>= _) (_ <$> _ >>= _)
    rw [bind_map_left, bind_map_left]
    refine Pace.both lv fun a ⟨g, w⟩ => ?_
    rw [w, sw]
    exact rest_sim (joined_good (i.grow g.1 (g.2 ▸ i.runs)) (h.grow g.1) new (.inr ⟨hid, k, rfl, rfl, rfl⟩)) (h.grow g.1) m
  · rw [if_neg hid] at sh
    rw [Y.left_call sh, ← lifted, Y.right_call sh, bind_map_left, bind_map_left]
    refine Pace.both lv fun a ⟨g, w⟩ => ?_
    rw [w, sw]
    exact rest_sim (joined_good (i.grow g.1 (g.2 ▸ i.runs)) (h.grow g.1) new (.inl ⟨hid, rfl, rfl, rfl⟩)) (h.grow g.1) m
theorem duo_exchange (x) : Y.Duo 0 0 1 F (Batch.exchange p x) fun _ _ => True := by
  have ends {F : Z → Prop} {drop : Note → Note} (hd : ∀ n, (drop n).batches ⊆ n.batches) {body : Act (Option Bytes)}
      (h : Y.Duo 0 0 1 F body fun _ _ => True) : Y.Duo 0 0 1 F (do
        Batch.enter p none
        let r ← tryCatch body fun e => do Batch.note p (Note.forget ∘ drop); throw e
        Batch.note p Note.forget
        Pure.pure r) fun _ _ => True :=
    Duo.leave.next fun _ => (h.tryCatch fun e => (Duo.note p fun n _ x => hd n ((forget_batches _).subset x)).next fun _ => .throw _).bind
      (j := 0) fun _ => (Duo.note p fun n => (forget_batches n).subset).next fun _ => .done _
  refine .get (fun _ _ => rfl) fun B => ?_
  rcases e : B.stage p with _ | _ | _ | ⟨run, plan, rq⟩ | ⟨run, plan, rq, sid⟩
  case some.joined =>
    refine Duo.pre (F := fun z => Named z run plan rq (Y.T.1 (.sid rq))) ?_ fun _ h => h.2 p _ e
    refine ends (fun _ => List.Subset.refl _) ((Duo.unseen rq stable_named).next fun sid => .have (fun _ h => h.1) fun w => ?_)
    subst w
    refine Duo.pre (F := fun z => Named z run plan rq (Y.T.1 (.sid rq))) ((Duo.holdsOld plan).next fun _ => ?_) fun _ h => h.2
    rcases framed x with _ | ⟨two, body⟩
    · exact .throw _
    exact .ite _ (.throw_bind _ _) ((Duo.level _ (by trivial) (fun _ => rfl) stable_named).next fun _ => (Duo.opt _).next fun _ =>
      (Duo.level _ (by trivial) (fun _ => rfl) stable_named).next fun _ => (Duo.opt _).next fun _ => (Duo.see p _).next fun _ =>
        duo_after _ _ _ _ _)
  case some.running =>
    refine Duo.pre (F := fun z => Named z run plan rq sid) ?_ fun _ h => h.2 p _ e
    dsimp only
    exact ends (drop := dropPlan plan) (fun _ => List.Subset.refl _) ((Duo.level _ (by trivial) (fun _ => rfl) stable_named).next fun _ =>
      (Duo.opt _).next fun _ => duo_after _ _ _ _ _)
  all_goals exact .quit _
end Play

end Refine.Nunatak.Whole
