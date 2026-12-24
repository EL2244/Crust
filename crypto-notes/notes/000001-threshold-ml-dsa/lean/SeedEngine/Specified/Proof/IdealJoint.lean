import SeedEngine.Specified.Proof.IdealFunc
import SeedEngine.Specified.Proof.IdealSim
/-! Simulator and functionality together read seeds under at most two names in a step. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Common Finset Function Classical Setting
open SeedEngine.Keyed.Proof (entries IsFix Ends.congr Ends.map Ends.map' Ends.seq Ends.pure Ends.calls Ends.mono Ends.bind Ends.via Ends.and Ends.triv)
set_option linter.unusedSectionVars false
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

section Served
variable {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type}

/-- A host may be read through a map of states that commutes with its answers to the calls that the program makes. -/
theorem serve_abs_on (abs : σ → τ) {ok : Q → Prop} {I : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} (e : ∀ x s, ok x → I s → (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s))
    (keep : ∀ x s, ok x → I s → Common.Leaves (fun r => I r.2) (h x s)) {p : Prog Q R α} (hp : p.Calls (fun x => ¬ ok x) 0)
    {s : σ} (hs : I s) : (fun r => (r.1, abs r.2)) <$> p.serve h s = p.serve h' (abs s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, map_bind, bind_map_left, fun b => ih b (hp b) hs]
  | hc x f ih =>
    have hx : ok x := by simpa using hp.1
    simp only [serve_seq, serve_call, map_bind, ← e x s hx hs, bind_map_left]
    exact Ends.congr (keep x s hx hs) fun r hr => ih r.1 ((hp.2 r.1).mono (Nat.zero_sub _).le) hr

/-- An invariant that the answers to these calls keep holds after the program. -/
theorem leaves_serve_on {ok : Q → Prop} {I : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (keep : ∀ x s, ok x → I s → Common.Leaves (fun r => I r.2) (h x s)) {p : Prog Q R α} (hp : p.Calls (fun x => ¬ ok x) 0)
    {s : σ} (hs : I s) : Common.Leaves (fun r => I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw l f ih => exact fun b => ih b (hp b) hs
  | ask x f ih => exact Ends.bind (keep x s (by simpa using hp.1) hs) fun r hr => ih r.1 ((hp.2 r.1).mono (Nat.zero_sub _).le) hr

theorem leaves_serve {P : α → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) {p : Prog Q R α} (hp : Common.Leaves P p) (s : σ) :
    Common.Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw l f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact Ends.seq _ fun r => ih r.1 (hp r.1) r.2
end Served

/-- The run whose round a call moves. -/
def runOf : G.Call → Option (G.H × ℕ)
  | .join i n .. | .reply i n .. | .verdict i n _ => some (i, n)
  | _ => none

/-- The name under which the functionality holds the run of a call. -/
def funcName (f : G.Func) : G.Call → Option G.Dg
  | .peek i n _ => (f.went i n).map Prod.snd
  | c => (runOf c).bind fun y => standName f y.1 y.2

/-- The calls of the functionality that the step for `c` may make. -/
def Allowed (s : G.Sim) (c : G.Call) : G.Both → Prop
  | .inr (.fix _) => False
  | .inl (.start ..) => c.starts
  | .inr (.go ..) => (runOf c).isSome
  | .inr (.show r _) | .inr (.spoil r) => viewName s c = some r
  | .inr (.enter j m ..) | .inr (.judge j m (some _)) => runOf c = some (j, m)
  | .inl (.peek j m _) => ∃ b, c = .peek j m b
  | _ => True

section Calls
variable {s : G.Sim} {c : G.Call}

theorem none_then {Q α β : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} (hp : p.Calls o 0)
    (hf : ∀ a, (f a).Calls o 0) : (p >>= f).Calls o 0 := hp.bind hf

/-- The mark of calls of the adversary that are not allowed. -/
abbrev barred (s : G.Sim) (c : G.Call) : G.Adv → Bool := fun x => ¬ Allowed s c (.inr x)

theorem allowed_call {x : G.Adv} (h : Allowed s c (.inr x)) : (call x : G.Acts _).Calls (barred s c) 0 :=
  .call_zero (by simpa using h) 0

theorem grow_none {Q : Type} {R : Q → Type} {o : Q → Bool} {ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)}
    (ha : ∀ g j i h b, (ask (.link g j i h b)).Calls o 0) (g : G.Dg) (j : G.H)
    {part : ℕ → (ℕ → G.K.Λ) → Prog Q R (G.K.Λ × G.K.Λ)} (hp : ∀ i z, (part i z).Calls o 0) : ∀ n, (grow ask g j part n).Calls o 0
  | 0 => trivial
  | n + 1 => none_then (grow_none ha g j hp n) fun _ => none_then (hp _ _) fun _ => none_then (ha ..) fun _ => trivial

theorem trees_none {Q : Type} {R : Q → Type} {o : Q → Bool} {ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)}
    (ha : ∀ g j i h b, (ask (.link g j i h b)).Calls o 0) (P : G.Program) (g : G.Dg) (m : G.Msg) : ∀ l, (trees ask P g m l).Calls o 0
  | [] => trivial
  | _ :: l => none_then (grow_none ha _ _ (fun _ _ => .pure _ _) _) fun _ => none_then (trees_none ha P g m l) fun _ => trivial

/-- A reply costs one call for the chain, at most one for a coin, and calls for links. -/
theorem advance_two {Q : Type} {R : Q → Type} {o : Q → Bool} {ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)} {k : ℕ}
    (ha : ∀ g j i h b, (ask (.link g j i h b)).Calls o 0) (hb : ∀ z, (ask z).Calls o k) (P : G.Program) (j : G.H) (v : G.View)
    (sent : G.Msg) (e : G.Str) : (advance ask X P j v sent e).Calls o (2 * k) := by
  unfold advance
  dsimp only
  split
  · trivial
  refine .ite trivial (.bind_le (b := k) (hb _) (fun a => ?_) (by omega))
  have t {β : Type} (f : (G.H → ℕ → G.K.Λ) → β) (g m l) : (trees ask P g m l >>= fun z => pure (f z)).Calls o 0 :=
    none_then (trees_none ha ..) fun _ => trivial
  exact .ite (.bind (b := 0) (.map (hb _)) fun _ => .ite (t ..) trivial)
    (.ite (.bind (b := 0) (.map (hb _)) fun _ => .ite (t ..) trivial) (.ite ((t ..).mono k.zero_le) trivial))

/-- Counts for the parts of a step, for a mark that leaves out the calls which these parts make. -/
structure Spares (o : G.Adv → Bool) (rid : G.Dg) (i : G.H) (n : ℕ) : Prop where
  link : ∀ g j i h b, o (.hash (.link g j i h b)) = false
  points : o .points = false
  name : ∀ e, o (.name rid e) = false
  shows : ∀ p, o (.show rid p) = false
  spoil : o (.spoil rid) = false
  enter : ∀ e d, o (.enter i n e d) = false

variable {o : G.Adv → Bool} {i : G.H} {n : ℕ}

theorem follows_none (P : G.Program) {v : G.View} (h : Spares o v.rid i n) (T : G.Track) : (follows P v T).Calls o 0 := by
  unfold follows
  dsimp only
  split
  · refine none_then (.call_zero (h.shows _) 0) fun _ => .sample_bind fun _ => none_then (by trivial) fun _ => ?_
    exact .ite (none_then (.call_zero (h.name _) 0) fun _ => trivial) trivial
  · exact none_then (by trivial) fun _ => .ite (none_then (.call_zero (h.name _) 0) fun _ => trivial) trivial

theorem spoils_none (N : G.Matching) (P : G.Program) (t : G.Table) {rid : G.Dg} (h : Spares o rid i n) (T : G.Track) :
    (spoils N P t rid T).Calls o 0 := by
  unfold spoils
  refine .ite (none_then (.call_zero h.spoil 0) fun a => ?_) trivial
  rcases a with _ | ⟨rest, car, priv⟩
  · trivial
  · dsimp only
    split_ifs
    exacts [.map (.sample _ _), trivial]

theorem sends_none (N : G.Matching) (s : G.Sim) {L : G.Copy} (h : Spares o L.view.rid i n) (T : G.Track) :
    (sends X N s i n L T).Calls o 0 := by
  unfold sends
  dsimp only
  refine .ite (.ite (none_then ?_ fun _ => trivial) trivial)
    (none_then (.call_zero (h.enter ..) 0) fun _ => none_then (.call_zero h.points 0) fun _ => .sample_bind fun _ => trivial)
  unfold sendsRound
  refine none_then (.call_zero h.points 0) fun las => none_then (.call_zero (h.shows _) 0) fun a => .sample_bind fun u =>
    .sample_bind fun u' => none_then (.call_zero (h.enter ..) 0) fun b => ?_
  exact none_then (grow_none (fun _ _ _ _ _ => .call_zero (h.link ..) 0) _ _ (fun _ _ => .ite (.pure _ _) (.sample _ _)) _)
    fun _ => trivial

theorem afterView_none (hj : o (.judge i n none) = false) (s : G.Sim) (L : G.Copy) (T : G.Track) {w : Option G.View}
    (h : ∀ v, w = some v → Spares o v.rid i n) : (afterView X M s i n L T w).Calls o 0 := by
  cases w with
  | none => exact .map (.map (.call_zero hj 0))
  | some v =>
    simp only [afterView]
    exact .ite (none_then (none_then (follows_none _ (h v rfl) _) fun _ => spoils_none _ _ _ (h v rfl) _) fun _ =>
      sends_none (L := { L with view := v }) _ _ (h v rfl) _) (sends_none (L := { L with view := v }) _ _ (h v rfl) _)

theorem join_none (hj : o (.judge i n none) = false) (hg : o (.go i n) = false) (s : G.Sim)
    (h : ∀ L, s.runs i n = .joining L → Spares o L.view.rid i n) (y : G.Mac) : (Setting.simulator X M (.join i n y) s).Calls o 0 := by
  simp only [Setting.simulator]
  split
  · next L hL =>
    split
    exacts [.ite (none_then (.call_zero hg 0) fun _ => sends_none _ _ (h L hL) _) (.map (.map (.call_zero hj 0))), trivial]
  · trivial

theorem reply_two {k : ℕ} (hj : o (.judge i n none) = false) (hb : ∀ z, (o (.hash z)).toNat ≤ k) (s : G.Sim)
    (h : ∀ L, s.runs i n = .live L → Spares o L.view.rid i n) (e : G.Str) : (Setting.simulator X M (.reply i n e) s).Calls o (2 * k) := by
  cases hL : s.runs i n with
  | live L =>
    cases hT : s.tracks L.view.rid with
    | none => simp only [Setting.simulator, hL, hT]; trivial
    | some T =>
      by_cases hl : L.view.len < L.req.prog.last
      · rw [reply_eq hL hT hl]
        exact Ends.calls (b := 0) (advance_leaves ..) (advance_two (fun _ _ _ _ _ => .call_zero ((h L hL).link ..) 0)
          (fun z => (Prog.Calls.call (Adv.hash z)).mono (hb z)) ..) fun w hw => afterView_none hj _ _ _ fun v hv =>
            (hw v hv).1 ▸ h L hL
      · simp only [Setting.simulator, hL, hT, if_neg hl]
        exact .map (.map (.call_zero hj _))
  | _ => simp only [Setting.simulator, hL]; trivial

theorem verdict_none (hj : ∀ a, o (.judge i n a) = false) (hp : o .points = false) (s : G.Sim) (y : G.Ver) :
    (Setting.simulator X M (.verdict i n y) s).Calls o 0 := by
  simp only [Setting.simulator]
  split
  · split
    exacts [none_then (.call_zero hp 0) fun _ => .ite (none_then (.call_zero (hj _) 0) fun _ => trivial)
      (.map (.map (.call_zero (hj _) 0))), trivial]
  · trivial

theorem aside_none (hj : o (.judge i n none) = false) (s : G.Sim) (p : G.Place) (y) : (Setting.simulator X M (.aside i n p y) s).Calls o 0 := by
  simp only [Setting.simulator]
  split
  exacts [.ite trivial (.map (.map (.call_zero hj 0))), trivial]

theorem started_none (s : G.Sim) (x : G.Name) (rid : G.Dg) : (Setting.simulator X M (.started i n x rid) s).Calls o 0 := by
  simp only [Setting.simulator]
  split
  exacts [trivial, fun _ => trivial]

theorem acts_calls {α : Type} {o : G.Both → Bool} {p : G.Acts α} {m : ℕ} (h : p.Calls (fun x => o (.inr x)) m) : (acts p).Calls o m :=
  (Prog.Calls.via (o' := o) (k := 1) (fun c => by rw [one_mul]; exact .call (Sum.inr c)) h).mono (one_mul _).le

theorem front_allowed (hc : ¬ IsFix c) (s : G.Sim) : (front X M c s).Calls (fun x => ¬ Allowed s c x) 0 := by
  have yes {x} (h : Allowed s c x) : decide (¬ Allowed s c x) = false := decide_eq_false (not_not_intro h)
  have one {x} (h : Allowed s c x) : (call x : Prog G.Both (Both.Ans G) _).Calls (fun x => ¬ Allowed s c x) 0 :=
    .call_zero (by exact yes h) 0
  have spares {i n rid} (a : runOf c = some (i, n)) (b : viewName s c = some rid) : Spares (barred s c) rid i n :=
    ⟨fun _ _ _ _ _ => yes trivial, yes trivial, fun _ => yes trivial, fun _ => yes b, yes b, fun _ _ => yes a⟩
  cases c with
  | fix k => exact absurd ⟨k, rfl⟩ hc
  | start i x priv =>
    refine none_then (one (by rfl)) fun a => ?_
    rcases a with _ | ⟨rid, k⟩
    exacts [trivial, .map (acts_calls (started_none ..))]
  | join i n y entry =>
    exact none_then (one (by trivial)) fun _ => acts_calls (join_none (yes (by trivial)) (yes (by rfl)) s
      (fun L e => spares rfl (by simp [viewName, e])) y)
  | reply i n y entry =>
    exact none_then (one (by trivial)) fun _ => acts_calls (reply_two (k := 0) (yes (by trivial))
      (fun z => (congrArg Bool.toNat (yes (x := .inr (.hash z)) trivial)).le) s (fun L e => spares rfl (by simp [viewName, e])) y)
  | aside i n p y => exact acts_calls (aside_none (yes (by trivial)) ..)
  | verdict i n y => exact acts_calls (verdict_none (fun a => yes (by cases a; exacts [trivial, rfl])) (yes (by trivial)) ..)
  | peek i n b => exact .map (one (by exact ⟨b, rfl⟩))
  | _ => exact .map (one (by trivial))
end Calls

/-! ## Locality -/

theorem both_known {c : G.Both} (hc : ∀ k, c ≠ .inr (.fix k)) (f : G.Func) :
    Common.Leaves (fun r => r.2.known = f.known) (both X M c f) := by
  have e := both_local (X := X) (M := M) hc f f.known f.known rfl fun _ _ => rfl
  rw [show both X M c f = _ from e.symm]
  exact Ends.map _ fun _ => rfl

theorem front_known {c : G.Call} (hc : ¬ IsFix c) (s : G.Sim) : Common.Leaves (fun r => r.2.known = s.known) (front X M c s) := by
  have e := front_local (X := X) (M := M) hc s s.known s.known fun _ _ _ => rfl
  rw [show front X M c s = _ from e.symm]
  exact Ends.map _ fun _ => rfl

/-- Only a start puts a party on a new name. -/
theorem both_stand {c : G.Both} (hc : ∀ i x p, c ≠ .inl (.start i x p)) (f : G.Func) (i : G.H) (n : ℕ) :
    Common.Leaves (fun r => ∀ rid, standName r.2 i n = some rid → standName f i n = some rid) (both X M c f) := by
  have moved {j m b} {f' : G.Func} (e : f'.stand = put f.stand j m b)
      (h : ∀ r, (b = .joined r ∨ ∃ k, b = .going r k) → standName f j m = some r) :
      ∀ rid, standName f' i n = some rid → standName f i n = some rid := fun rid a => by
    simp only [standName, e, put_apply] at a
    split_ifs at a with q
    · obtain ⟨rfl, rfl⟩ := q
      cases b <;> cases a
      exacts [h _ (.inl rfl), h _ (.inr ⟨_, rfl⟩)]
    · exact a
  have ended (j m) := moved (j := j) (m := m) (f' := { f with stand := put f.stand j m .over }) rfl
    fun r e => by rcases e with e | ⟨_, e⟩ <;> cases e
  rcases c with c | c
  · cases c with
    | start i x priv => exact absurd rfl (hc i x priv)
    | draw j =>
      simp only [user]
      split_ifs
      exacts [fun _ _ => id, fun _ => id]
    | _ => exact fun _ => id
  · cases c with
    | hash z => exact fun _ _ => id
    | go j m =>
      refine Ends.pure ?_
      dsimp only
      split
      · next rid hs =>
        split
        · split_ifs
          exacts [moved rfl fun r e => by rcases e with e | ⟨_, e⟩ <;> cases e; simp [standName, hs], fun _ => id]
        · exact fun _ => id
      · exact fun _ => id
    | name rid e =>
      refine Ends.pure ?_
      dsimp only
      repeat' split
      all_goals exact fun _ => id
    | spoil rid =>
      refine Ends.pure ?_
      repeat' split
      all_goals exact fun _ => id
    | enter j m e offset =>
      simp only [adversary]
      split
      · next rid r y hs he =>
        split
        · split
          · split_ifs
            exacts [fun _ => moved rfl fun r e => by rcases e with e | ⟨_, e⟩ <;> cases e; simp [standName, hs], fun _ => id]
          · exact fun _ => id
        · exact fun _ => id
      · exact fun _ => id
    | judge j m o =>
      refine Ends.pure ?_
      dsimp only
      split
      · split
        · split
          · split_ifs
            exacts [moved rfl fun r e => (by rcases e with e | ⟨_, e⟩ <;> cases e), ended j m]
          · exact ended j m
        · exact ended j m
      exacts [ended j m, ended j m, fun _ => id]
    | _ => exact fun _ => id

/-- Only the call that lets a party go on changes what it may read out. -/
theorem both_went {c : G.Both} (hc : ∀ i n, c ≠ .inr (.go i n)) (f : G.Func) :
    Common.Leaves (fun r => r.2.went = f.went) (both X M c f) := by
  rcases c with c | c
  · cases c with
    | start i x priv =>
      simp only [user]
      split
      · rfl
      · split_ifs
        · exact Ends.seq _ fun _ => Ends.pure (by split_ifs <;> rfl)
        · rfl
    | draw j =>
      simp only [user]
      split_ifs
      exacts [fun _ => rfl, rfl]
    | _ => rfl
  · cases c with
    | hash z => exact fun _ => rfl
    | go j m => exact absurd rfl (hc j m)
    | enter j m e offset =>
      simp only [adversary]
      repeat' split
      all_goals first | rfl | exact fun _ => rfl
    | name rid e =>
      refine Ends.pure ?_
      dsimp only
      repeat' split
      all_goals rfl
    | spoil rid =>
      refine Ends.pure ?_
      repeat' split
      all_goals rfl
    | judge j m o =>
      refine Ends.pure ?_
      dsimp only
      repeat' split
      all_goals rfl
    | _ => rfl

/-- The state with the tables `T` as known streams. -/
def onTables (s : G.Sim × G.Func) (T : G.Program → G.Table) : G.Sim × G.Func :=
  (retable s.1 (some T), knowing s.2 (some fun P => (T P).src))

/-- The step may read this label: it names no seed, or it holds one of the two names of the run. -/
def Wanted (s : G.Sim × G.Func) (c : G.Call) (u : G.Use) : Prop :=
  ∀ n U, u = .seed n U → viewName s.1 c = some n ∨ funcName s.2 c = some n

/-- **Locality of the ideal code.** -/
theorem joint_local {c : G.Call} (hc : ¬ IsFix c) (s : G.Sim × G.Func) (T T' : G.Program → G.Table)
    (h : ∀ P u, Wanted s c u → entries (T P) u = entries (T' P) u) :
    (fun r => (r.1, onTables r.2 T')) <$> joint X M c (onTables s T) = joint X M c (onTables s T') := by
  have e₁ := front_local (X := X) (M := M) hc s.1 (some T) (some T') fun P u a => h P u fun n U e => .inl (a n U e)
  let I (f : G.Func) : Prop := f.known = some (fun P => (T P).src) ∧ ∀ r, funcName f c = some r → funcName s.2 c = some r
  have nofix {x} (a : Allowed (retable s.1 (some T)) c x) (k) : x ≠ .inr (.fix k) := fun e => by subst e; exact a
  have e₂ := serve_abs_on (fun f => knowing f (some fun P => (T' P).src)) (I := I) (h := both X M) (h' := both X M)
    (fun x f a i => ?_) (fun x f a i => ?_) (front_allowed (X := X) (M := M) hc (retable s.1 (some T)))
    (s := knowing s.2 (some fun P => (T P).src)) ⟨rfl, fun _ => by cases c <;> exact id⟩
  · show (fun r => (r.1, onTables r.2 T')) <$> (fun r => (r.1.1, r.1.2, r.2)) <$>
        (front X M c (retable s.1 (some T))).serve (both X M) (knowing s.2 (some fun P => (T P).src)) =
      (fun r => (r.1.1, r.1.2, r.2)) <$> (front X M c (retable s.1 (some T'))).serve (both X M)
        (knowing (knowing s.2 (some fun P => (T P).src)) (some fun P => (T' P).src))
    rw [← e₁, serve_map, ← e₂]
    simp only [Functor.map_map]
    rfl
  · have e := both_local (X := X) (M := M) (nofix a) f (some fun P => (T P).src) (some fun P => (T' P).src) rfl fun y e => ?_
    · rwa [← i.1] at e
    · refine congrArg (pick (f.hid y.2)) (funext fun U => congrArg (·.1) (h y.1 (.seed y.2 U) fun n U' q => ?_))
      cases q
      have one {rid} (e : recorded f rid = some y) : y.2 = rid := by
        obtain ⟨B, -, rfl⟩ := Option.map_eq_some_iff.1 e
        rfl
      have two {j m} (a : runOf c = some (j, m)) (e : (standName f j m).bind (recorded f) = some y) : funcName s.2 c = some y.2 := by
        obtain ⟨rid, b, e⟩ := Option.bind_eq_some_iff.1 e
        refine i.2 _ ?_
        rw [one e]
        cases c <;> cases a <;> exact b
      unfold readsAt at e
      split at e
      · obtain ⟨b, rfl⟩ := a
        exact .inr (i.2 _ (congrArg (Option.map Prod.snd) e))
      · exact .inl (one e ▸ a)
      · exact .inl (one e ▸ a)
      · exact .inr (two a e)
      · exact .inr (two a e)
      · cases e
  · refine Ends.mono (Ends.and (both_known (nofix a) f) ?_) fun r (b : _ ∧ ∀ n, funcName r.2 c = some n → funcName f c = some n) =>
      ⟨b.1.trans i.1, fun n e => i.2 n (b.2 n e)⟩
    have run {j m} (e : runOf c = some (j, m)) :
        Common.Leaves (fun r => ∀ rid, standName r.2 j m = some rid → standName f j m = some rid) (both X M x f) :=
      both_stand (fun i y p q => by subst q; cases c <;> cases e <;> cases a) f j m
    cases c with
    | join j m y e => exact run rfl
    | reply j m y e => exact run rfl
    | verdict j m y => exact run rfl
    | peek j m b =>
      exact Ends.mono (both_went (fun i n q => by subst q; cases a) f) fun r e n => by simp only [funcName, e]; exact id
    | _ => exact Ends.mono (Ends.triv _) fun _ _ => nofun

end SeedEngine.Specified.Proof
