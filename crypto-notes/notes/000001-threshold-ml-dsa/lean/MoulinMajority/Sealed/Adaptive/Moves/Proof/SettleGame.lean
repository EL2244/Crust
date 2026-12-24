import MoulinMajority.Sealed.Adaptive.Moves.Proof.Plan
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.SettleFall
import MoulinMajority.Proof.ByteGa
/-! # The game's steps under a hook for wide integers -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Settle
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac fill_all puts_off puts_at)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
export MoulinMajority.Adaptive.Sealed.OnBytes.Settle (Ends Ends.bind Ends.any Ends.mono Ends.map Ends.and Shows shows_party Speaks speaks_party modeX tabling moved Draws owned rest Exit
  reply_cases Settled lazy_law avg_then mem_of_lookup serve_then lookup_append lookup_more lookup_new mem_bad mem_now ends_falls ends_online
  Aborted ends_abort Below' moved_sid settled_wait pair_cases rows_at fibre)

theorem set_same {A : Type} {l : List A} {c a} (h : l[c]? = some a) : l.set c a = l := by
  obtain ⟨u, rfl⟩ := List.getElem?_eq_some_iff.1 h; exact List.set_getElem_self u
theorem lookup_after {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a} (l' : List (A × B)) (h : (l.lookup a).isSome) : ((l' ++ l).lookup a).isSome := by
  induction l' with
  | nil => exact h
  | cons y l' ih => exact lookup_more y ih
theorem down_bind (p : X α) (f : α → X β) : (down (p >>= f) : Low G β) = down p >>= fun a => down (f a) := Common.via_bind ..
theorem down_map (f : α → β) (p : X α) : (down (f <$> p) : Low G β) = f <$> down p := by
  rw [← bind_pure_comp, down_bind, ← bind_pure_comp]; rfl
abbrev hooksL (w : Low G Vals) : Hooks G (Low G) := ⟨down, fun _ => w, fun _ _ => pure⟩
abbrev hooksX (w : X Vals) : Hooks G X := ⟨id, fun _ => w, fun _ _ => pure⟩
theorem settle_down (w w') (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) :
    State.settle (hooksL w) c p s = down (State.settle (hooksX w') c p s) := by
  induction p generalizing s with
  | ask x k ih =>
    simp only [State.settle]
    cases s.runs[c]? with
    | none => rfl
    | some a => simp only [Option.elim, down_bind]; exact congrArg _ (funext fun y => ih y.1 y.2)
  | send f k _ => simp only [State.settle]; cases s.runs[c]? <;> rfl
  | _ => rfl
theorem settle_any (w w') (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) :
    State.settle (hooksX w) c p s = State.settle (hooksX w') c p s := by
  induction p generalizing s with
  | ask x k ih =>
    simp only [State.settle]
    cases s.runs[c]? with
    | none => rfl
    | some a => simp only [Option.elim]; exact congrArg _ (funext fun y => ih y.1 y.2)
  | send f k _ => simp only [State.settle]
  | _ => rfl

/-! ## The runs after the commit point -/
/-- The party and the wide integers of each run after the commit point. -/
def lates (s : State G) : List (Party G × Vals) := s.runs.map fun a => (a.party, a.own.2 .wideMask)
theorem lates_set {s s' : State G} {c a a'} (h : s.runs[c]? = some a) (e : s'.runs = s.runs.set c a') (p : a'.party = a.party) (o : a'.own = a.own) : lates s' = lates s := by
  rw [lates, e, List.map_set, p, o]
  exact set_same (by rw [List.getElem?_map, h]; rfl)
theorem serve_runs (s : State G) (a x) : Ends (·.2.runs = s.runs) (s.serve a x) := by
  cases x <;> first | exact Ends.map _ ((Ends.any _).mono fun _ _ => rfl) | exact rfl
theorem settle_lates (w) (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) : Ends (fun r => lates r.2 = lates s) (State.settle (hooksX w) c p s) := by
  induction p generalizing s with
  | ask x k ih =>
    simp only [State.settle]
    cases s.runs[c]? with
    | none => exact rfl
    | some a => exact (serve_runs s a x).bind fun y e => (ih y.1 y.2).mono fun _ u => u.trans (by rw [lates, e]; rfl)
  | send f k _ =>
    simp only [State.settle]
    rcases e : s.runs[c]? with _ | a
    · exact rfl
    · show lates _ = _
      simp only [e, Option.getD_some]
      exact lates_set e rfl rfl rfl
  | done b =>
    show lates _ = _
    rcases e : s.runs[c]? with _ | a
    · rw [lates, List.modify_eq_self (by simpa using e)]; rfl
    · exact lates_set (a' := { a with result := b }) e (by show List.modify _ _ _ = _; rw [List.modify_eq_set_getElem?, e]; rfl) rfl rfl
  | fail => exact rfl
/-- Each result of the steps meets Q. -/
def Last (Q : α → Prop) : PreCommit G α → Prop
  | .done a => Q a | .fail => True | .send _ k => ∀ r l, Last Q (k r l) | .ask x _ => x.elim
theorem Last.bind {P : α → Prop} {Q : β → Prop} {p : PreCommit G α} {f : α → PreCommit G β} (h : Last P p) (h' : ∀ a, P a → Last Q (f a)) : Last Q (p >>= f) := by
  induction p with
  | done a => exact h' a h
  | fail => trivial
  | send s k ih => exact fun r l => ih r l (h r l)
  | ask x _ => exact x.elim
theorem Last.any (p : PreCommit G α) : Last (fun _ => True) p := by
  induction p with
  | done a => trivial
  | fail => trivial
  | send s k ih => exact ih
  | ask x _ => exact x.elim
inductive Final {S : Type} (Q : α → Prop) : Program S α → Prop
  | done {a} : Q a → Final Q (.done a) | fail : Final Q .fail | step {c k} : (∀ r, Final Q (k r)) → Final Q (.step c k)
theorem Final.after {S : Type} {Q : β → Prop} (p : Program S α) {f : α → Program S β} (h : ∀ a, Final Q (f a)) : Final Q (p >>= f) := by
  induction p with
  | done a => exact h a
  | fail => exact .fail
  | step c k ih => exact .step ih
theorem last_openings {t : Task G} {i} (P : Plan) {Q : α → Prop} {p : Program Affine α} (h : Final Q p) : ∀ at' seen n x, Last (Q ·.1) (P.openings t i p at' seen n x) := by
  induction h with
  | done h => exact fun _ _ _ _ => h
  | fail => intros; trivial
  | step _ ih => exact fun _ _ _ _ r _ => ih _ ..
theorem last_engine {t : Task G} {i} (P : Plan) (h : ∀ e l, Final (·.shared .wideMask = 0) (P.program e l)) :
    Last (fun κ => ∀ i o, κ.out i o .wideMask = 0) (P.engine t i) := by
  refine (Last.any _).bind fun _ _ => (Last.any _).bind fun _ _ => (last_openings (Q := fun y : Outputs Affine => y.shared .wideMask = 0) _ (h _ _) ..).bind
    fun y e => (Last.any _).bind fun _ _ => (Last.any _).bind fun _ _ i o => funext fun k => ?_
  simp only [e]; rfl
theorem final_keygen (r) (k e : ℕ → Affine) : Final (·.shared .wideMask = 0) (keygenProgram r k e) := by
  unfold keygenProgram
  exact .after _ fun _ => .after _ fun _ => .after _ fun _ => .done rfl
/-- The outputs hold no wide integers. -/
def Clean (t : Task G) (p : PreCommit G (PrepResult G)) : Prop := t matches .keygen _ → Last (fun κ => ∀ i o, κ.out i o .wideMask = 0) p
theorem clean_party (t : Task G) (i) : Clean t (t.plan.party t i) := fun h => by
  obtain ⟨ρ, rfl⟩ : ∃ ρ, t = .keygen ρ := by cases t <;> first | exact ⟨_, rfl⟩ | cases h
  refine (Last.any _).bind fun _ _ => ?_
  rw [if_neg (show ¬ (Task.keygen (G := G) ρ).slots ≠ 0 from not_not.2 rfl)]
  refine (Last.any _).bind fun _ _ => ?_
  rw [if_pos (show (Task.keygen (G := G) ρ).receivers = ∅ from rfl)]
  exact last_engine _ fun e _ => by simp only [Task.plan]; exact final_keygen ..
/-- The game has added nothing to outputs. -/
def Zero (w : World G) : Prop := ∀ y ∈ w.committed, y.2 = 0

variable [Bad]
theorem enter_low (w : Low G Vals) (e : Entry G) (s : State G) : State.enter (hooksL w) e s =
    (if e.transcript.task matches .keygen _ then w else pure 0) >>= fun v => down (State.enter (hooksX (pure v)) e s) := by
  unfold State.enter
  cases e.transcript.task with
  | keygen => simp only [bind_map_left, if_true]; exact congrArg (w >>= ·) (funext fun v => settle_down _ _ ..)
  | batch => exact settle_down _ _ ..
  | reshare => exact settle_down _ _ ..
theorem enter_real (e : Entry G) (s : State G) : State.enter realHooks e s =
    (if e.transcript.task matches .keygen _ then drawWideMask else pure 0) >>= fun v => State.enter (hooksX (pure v)) e s := by
  unfold State.enter
  cases e.transcript.task with
  | keygen => simp only [bind_map_left, if_true]; exact congrArg (drawWideMask >>= ·) (funext fun v => settle_any _ _ ..)
  | batch => exact settle_any _ _ ..
  | reshare => exact settle_any _ _ ..
theorem online_down (w) (x : OnlineMove G) (s : State G) : State.answer (hooksL w) x s = down (State.answer realHooks x s) := by
  cases x with
  | ora z => rfl
  | look => rfl
  | next c r p =>
    simp only [State.answer]
    cases s.runs[c]? with
    | none => rfl
    | some a =>
      dsimp only
      rcases a.take s.tags (fun _ => False) r p with _ | y | y
      exacts [rfl, rfl, settle_down _ _ ..]
  | sign c ts m =>
    simp only [State.answer]
    cases s.runs[c]? with
    | none => rfl
    | some a =>
      dsimp only
      rcases a.result with _ | _ | pool
      · rfl
      · rfl
      dsimp only
      split_ifs
      all_goals first | rfl | exact settle_down _ _ ..
omit [Bad] in
theorem open_down (w c ts m) (s : State G) : State.open (hooksL w) c ts m s = down (State.open realHooks c ts m s) := by
  simp only [State.open]
  cases s.runs[c]? with
  | none => rfl
  | some a =>
    dsimp only
    rcases a.result with _ | _ | pool
    · rfl
    · rfl
    dsimp only
    split_ifs
    · rw [settle_down _ drawWideMask, down_map]; rfl
    · rfl
theorem next_lates (c r p) (s : State G) : Ends (fun y => lates y.2 = lates s) (State.answer realHooks (.next c r p) s) := by
  simp only [State.answer]
  rcases e : s.runs[c]? with _ | a
  · exact rfl
  dsimp only
  rcases a.take s.tags (fun _ => False) r p with _ | y | y
  exacts [rfl, lates_set e rfl rfl rfl, (settle_lates ..).mono fun _ u => u.trans (lates_set e rfl rfl rfl)]
omit [Bad] in
theorem open_lates (c ts m) (s : State G) : Ends (fun y => lates y.2 = lates s ∨ ∃ x ∈ (lates s)[c]?, lates y.2 = lates s ++ [x]) (State.open realHooks c ts m s) := by
  simp only [State.open]
  rcases e : s.runs[c]? with _ | a
  · exact .inl rfl
  dsimp only
  rcases a.result with _ | _ | pool
  · exact .inl rfl
  · exact .inl rfl
  dsimp only
  split_ifs
  swap; · exact .inl rfl
  refine Ends.map _ ((settle_lates ..).mono fun _ u => .inr ⟨_, by rw [lates, List.getElem?_map, e]; rfl, u.trans ?_⟩)
  rw [lates, List.map_append]
  exact congrArg (· ++ _) (lates_set (s' := { s with runs := _ }) e rfl rfl rfl)
abbrev modeV (G : Setup) (v : Vals) : Mode G (StateT (State G) X) := mode (hooksX (pure v)) fun _ _ _ => pure 0
/-- A mode over the low oracles whose parts but the table, the dithers and the wide integers are those of the game. -/
structure Like (w : Low G Vals) (μ : Mode G (StateT (State G) (Low G))) : Prop where
  first : ∀ w a κ s, μ.firstCommit w a κ s = pure (0, s)
  enter : μ.enter = State.enter (hooksL w)
/-- The wide integers that a move reads. -/
def wideAt (u : Used G) (o : Context G) : Low G Vals :=
  (o.filter fun o => o.2.2 ∧ (o.1.i, o.1.s, o.2.1) ∉ u).elim (down drawWideMask) fun o => wideOf <$> peek (.wide o.1.i o.1.s o.2.1)
theorem like_fed (late u o) : Like (wideAt u.2 o) (fed (G := G) late u o) := ⟨fun _ _ _ _ => rfl, rfl⟩
/-- The step passes the commit point of a key generation. -/
def Wides (a : PrepRun G) (k : PreCommit G (PrepResult G)) : Prop := k matches .done _ ∧ a.transcript.sid.isSome ∧ a.transcript.task matches .keygen _
omit [Bad] in
theorem after_keygen (d : Transcript G) : (d.afterCommit.task matches .keygen _) = (d.task matches .keygen _) := by
  obtain ⟨t, l⟩ := d
  unfold Transcript.afterCommit
  split_ifs
  · rfl
  rcases t with _ | ⟨S, key, K, _ | n, w⟩ | _ <;> rfl
variable {μ : Mode G (StateT (State G) (Low G))} {y : Low G Vals}
def entryOf (w : World G) (a : PrepRun G) (κ : PrepResult G) (I : SessionId G) : World G × Entry G :=
  let w : World G := if (w.committed.lookup I).isSome then w else { w with committed := w.committed ++ [(I, 0)] }
  let no := (w.committed.map (·.1)).idxOf I; let o := w.own a
  (w, ⟨a.party, a.transcript.afterCommit, no, (w.committed.take no).countP (·.1.1 matches .keygen _), κ.revealed,
    κ.out a.party o + Pi.single .pad (padOver a.party a.transcript.task.parties o.streams .online) + (w.committed.lookup I).getD 0 a.party⟩)
theorem commit_eq {Q : Type} {R : Q → Type} {μ : Mode G (StateT (State G) (Prog Q R))} (h : ∀ w a κ s, μ.firstCommit w a κ s = pure (0, s))
    (w : World G) (a κ s) {I} (e : a.transcript.sid = some I) : (World.commit w μ a κ).run s =
      μ.enter (entryOf w a κ I).2 s >>= fun x => pure ((x.1, (entryOf w a κ I).1), x.2) := by
  simp only [World.commit, e, Option.elim, entryOf]
  split_ifs
  · rfl
  · simp only [StateT.run, bind, StateT.bind, pure, Functor.map, StateT.map, h]; rfl
theorem settle_low (h : Like y μ) (w : World G) (c a k s) :
    (w.settle μ c a k).run s = (if Wides a k then y else pure 0) >>= fun v => down ((w.settle (modeV G v) c a k).run s) := by
  cases k with
  | done κ =>
    rcases e : a.transcript.sid with _ | I
    · rw [if_neg (by simp [Wides, e])]; simp only [World.settle, World.commit, e]; rfl
    simp only [World.settle]
    rw [commit_eq h.first _ _ _ _ (by exact e), h.enter, enter_low, LawfulMonad.bind_assoc]
    refine congrArg₂ _ (if_congr ?_ rfl rfl) (funext fun v => ?_)
    · show (a.transcript.afterCommit.task matches .keygen _) = true ↔ _
      rw [after_keygen]; simp [Wides, e]
    · rw [commit_eq (fun _ _ _ _ => rfl) _ _ _ _ (by exact e), down_bind]; rfl
  | _ => rw [if_neg fun u => by cases u.1]; rfl
theorem settle_real (w : World G) (c a k s) :
    (w.settle (modeX G) c a k).run s = (if Wides a k then drawWideMask else pure 0) >>= fun v => (w.settle (modeV G v) c a k).run s := by
  cases k with
  | done κ =>
    rcases e : a.transcript.sid with _ | I
    · rw [if_neg (by simp [Wides, e])]; simp only [World.settle, World.commit, e]; rfl
    simp only [World.settle]
    rw [commit_eq (fun _ _ _ _ => rfl) _ _ _ _ (by exact e)]
    refine (congrArg (· >>= _) (enter_real ..)).trans ?_
    rw [LawfulMonad.bind_assoc]
    refine congrArg₂ _ (if_congr ?_ rfl rfl) (funext fun v => ?_)
    · show (a.transcript.afterCommit.task matches .keygen _) = true ↔ _
      rw [after_keygen]; simp [Wides, e]
    · rw [commit_eq (fun _ _ _ _ => rfl) _ _ _ _ (by exact e)]; rfl
  | _ => rw [if_neg fun u => by cases u.1]; rfl
theorem enter_ends (v) (e : Entry G) (s : State G) : Ends (fun r => (∀ b, r.1 = .sent b → ∀ c, b.seeds c = none) ∧
    ∃ x, lates r.2 = lates s ++ [(e.party, x)] ∧ (e.transcript.task matches .keygen _ → x = e.out .wideMask + v)) (State.enter (hooksX (pure v)) e s) := by
  have go (c f k s) (h : ∀ o c, (f.body o).seeds c = none) : Ends (fun r => ∀ b, r.1 = .sent b → ∀ c, b.seeds c = none)
      (State.settle (G := G) (hooksX (pure v)) c (.send f k) s) := by
    simp only [State.settle]
    cases s.runs[c]? with
    | none => exact nofun
    | some a => exact fun b e c => by cases e; exact h ..
  unfold State.enter
  cases e.transcript.task with
  | keygen => exact (go _ _ _ _ fun _ _ => rfl).and ((settle_lates ..).mono fun _ u => ⟨_, u.trans (List.map_append ..), fun _ => by simp⟩)
  | _ => exact (go _ _ _ _ fun _ _ => rfl).and ((settle_lates ..).mono fun _ u => ⟨_, u.trans (List.map_append ..), nofun⟩)
/-- What the step leaves after the commit point: a new run if it passes this point, with the wide integers v in a key generation. -/
def Entered (w : World G) (s : State G) (a : PrepRun G) (k : PreCommit G (PrepResult G)) (v : Vals) (w' : World G) (s' : State G) : Prop :=
  (Zero w → Zero w') ∧ (lates s' = lates s ∧ ¬ Wides a k ∨ ∃ x, lates s' = lates s ++ [(a.party, x)] ∧
    (a.transcript.task matches .keygen _ → Wides a k ∧ (Clean a.transcript.task k → Zero w → x = v)))
theorem settledV (v) (w : World G) (c a k s) : Ends (fun r => Settled w c a k r.1.1 r.1.2 ∧ Entered w s a k v r.1.2 r.2) ((w.settle (modeV G v) c a k).run s) := by
  cases k with
  | send f κ => exact ⟨⟨rfl, _, rfl, rfl, rfl, rfl, .inr ⟨f, κ, _, rfl, rfl, nofun, rfl, rfl⟩⟩, id, .inl ⟨rfl, fun u => by cases u.1⟩⟩
  | done κ =>
    rcases e : a.transcript.sid with _ | I
    · simp only [World.settle, World.commit, e]
      exact ⟨⟨rfl, _, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, nofun, nofun⟩⟩, id, .inl ⟨rfl, by simp [Wides, e]⟩⟩
    simp only [World.settle]
    rw [commit_eq (fun _ _ _ _ => rfl) _ _ _ _ (by exact e)]
    have zero (z : Zero w) : Zero (entryOf { w with runs := w.runs.set c { a with result := κ } } { a with result := κ } κ I).1 := by
      unfold entryOf; dsimp only; split_ifs
      · exact z
      · exact fun y m => (List.mem_append.1 m).elim (z y) fun m => by cases List.mem_singleton.1 m; rfl
    refine (enter_ends v _ s).bind fun x ⟨h, u, e₁, e₂⟩ => ⟨⟨?_, { a with result := κ }, ?_, rfl, rfl, rfl, .inl ⟨rfl, rfl, h, nofun⟩⟩, zero,
      .inr ⟨u, e₁, fun g => ⟨⟨rfl, by simp [e], g⟩, fun cl z => ?_⟩⟩⟩
    · unfold entryOf; dsimp only; split_ifs <;> rfl
    · unfold entryOf; dsimp only; split_ifs <;> rfl
    rw [e₂ ((after_keygen _).trans g)]
    have z := zero z
    generalize hw : entryOf _ _ _ _ = y at z
    have : y.2.out = κ.out a.party (y.1.own { a with result := κ }) + Pi.single .pad (padOver a.party a.transcript.task.parties
      (y.1.own { a with result := κ }).streams .online) + (y.1.committed.lookup I).getD 0 a.party := by rw [← hw]; rfl
    have none : (y.1.committed.lookup I).getD 0 = 0 := by
      rcases q : y.1.committed.lookup I with _ | x
      exacts [rfl, z _ (mem_of_lookup q)]
    have cl : ∀ i o, κ.out i o .wideMask = 0 := cl g
    simp [this, none, cl]
  | _ => exact ⟨⟨rfl, _, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, nofun, nofun⟩⟩, id, .inl ⟨rfl, fun u => by cases u.1⟩⟩
omit [Bad] in
theorem settled_clean {w : World G} {c a κ y w' t} (h : Settled w c a κ y w') (n : a.wait = none) (cl : Clean t κ) :
    ∀ a' ∈ w'.runs[c]?, ∀ κ' ∈ a'.wait, ∀ r l, Clean t (κ' r l) := fun a' m κ' m' r l g => by
  obtain ⟨-, b, h₂, -, -, -, q⟩ := h
  obtain rfl : b = a' := by rw [h₂, Option.mem_def, List.getElem?_set] at m; simp only [if_true] at m; split_ifs at m; exact Option.some.inj m
  obtain ⟨h₆, -⟩ | ⟨f, κ₀, o, rfl, h₆, -⟩ := q
  · rw [h₆, n] at m'; cases m'
  · cases h₆.symm.trans m'; exact cl g r l
omit [Bad] in
theorem wide_law : (unif (Fin 4 → Stream)).map wideOf = (each 1301 fun _ => Moulin.Sampler.wide (13, 0)).map fun v k => ((nth v k : ℤ) : Twin) := by
  rw [← Byte.wide_law]
  refine congrArg (PMF.map · _) (funext fun s => funext fun k => ?_)
  simp only [wideOf, MoulinMajority.wideOf, nth]
  split_ifs <;> simp
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Settle
