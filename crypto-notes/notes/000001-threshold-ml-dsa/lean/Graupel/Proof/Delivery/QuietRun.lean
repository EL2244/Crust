import Graupel.Proof.Delivery.QuietBase
import Graupel.Proof.Top.OutHash
import Graupel.Proof.Top.OutUses
open Common.Hop Graupel.Control Graupel.Out Graupel.Proof.Text
/-! # Graupel: the run up to step W2 does not depend on the noise of v, the lock and z

No step before W3 reads the noise of the lock or of z. Step W2 reads the noise of v, which changes the signers' replies and
the values that the coordinator adds up, but no state. -/
noncomputable section
namespace Graupel.Luck.Quiet
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Out Graupel.Control Graupel.Live
open Common (Tab avg avg_pure)
open Common.Hop (play)
open Common (via_self)
open Graupel.Proof.Text (serve_kept serve_then serve_map map_twice map_then then_map then_assoc pure_then)
open scoped ENNReal
variable {E : Evaluator} {α β : Type} {n : ℕ}

/-! ## The parties' code -/
/-- The call reads no coins of a step after the n-th of B1, B4, W2 and W3, counted from 0. -/
def Early (n : ℕ) (x : Call E) : Prop := ∀ t ∈ callSlot x, stageOf t.2.1 ≤ n
theorem only_uses {p : Code E α} {S P} (h : Uses p S P) (l : ∀ t ∈ S, stageOf t.2.1 ≤ n) : Only (Early n) p := by
  induction p generalizing S with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b) l
  | ask x k ih => exact ⟨fun t m => l t (h.1 t m), fun r => ih r (h.2 r) fun t m => l t m.1⟩
theorem only_quiet {p : Code E α} (h : Out.Quiet p) : Only (Early n) p := only_uses h nofun
theorem only_forEach {m : ℕ} {γ : Type} {L : Fin m → Option β} {f : Fin m → β → Code E γ} (h : ∀ a v, Only (Early n) (f a v)) :
    Only (Early n) (forEach L f) := only_each fun a => by cases L a; exacts [trivial, (h a _).map]
theorem only_opening (t : Task) (rid μ A) (x : Bodies) (kept : ByAttempt (Kept E)) (o : Attempt → ByParty Opener) :
    Only (Early n) (forEach kept fun a _ => openAll t.signers (fun j o => oracle (E := E) (.wCommit rid a j o)) (x a).2 (o a) >>= fun
      | none => pure none
      | some streams => some <$> pickChallenge A μ ((x a).1 - ∑ j ∈ t.signers, (streams j).getD 0)) :=
  only_forEach fun _ _ => (only_quiet (quiet_openAll _ (fun _ _ => quiet_oracle _) _ _)).bind fun y => by
    cases y; exacts [trivial, (only_quiet (quiet_pick ..)).map]
theorem only_step (s : State E) (r : ℕ) (x : Input) (one : 1 ≤ n) (two : ∀ o, x = .openers o → 2 ≤ n) (three : ∀ v, x ≠ .values v) :
    Only (Early n) (step s r x) := by
  have hash (y) : Only (Early n) (Graupel.hash (E := E) y) := only_quiet (quiet_hash y)
  have ora (y) : Only (Early n) (oracle (E := E) y) := only_quiet (quiet_oracle y)
  unfold step
  dsimp only
  split
  · split_ifs
    · exact fun _ => (hash _).bind fun _ => Only.bind ⟨fun t m => by cases m; exact Nat.zero_le _, fun _ => trivial⟩
        fun _ => (ora _).bind fun _ => trivial
    · trivial
  · split_ifs <;> trivial
  · split_ifs
    · refine (only_quiet (quiet_openAll _ (fun _ _ => quiet_oracle _) _ _)).bind fun y => ?_
      cases y
      · trivial
      refine (ora _).bind fun _ => Only.bind (only_each fun _ => Only.bind (ora _) fun _ => ora _) fun _ => ?_
      refine (hash _).bind fun _ => Only.bind (only_quiet (quiet_mapM (fun _ => quiet_hash _) _)) fun _ => ?_
      refine (hash _).bind fun _ => ?_
      split_ifs
      · exact (only_forEach fun _ _ => only_uses (S := {t | stageOf t.2.1 ≤ n}) (uses_commitW _ _ _ _ _ _ fun u e => e.le.trans one)
          fun _ => id).bind fun _ => trivial
      · trivial
    · trivial
  · split
    · split_ifs
      exacts [(hash _).map, trivial]
    · trivial
  · split
    · split_ifs
      · exact (only_quiet (quiet_digest ..)).bind fun _ => (hash _).bind fun _ => (only_quiet (quiet_gated ..)).bind fun _ => trivial
      · trivial
    · trivial
  · split_ifs
    · refine (only_opening ..).bind fun _ => ?_
      split_ifs
      · trivial
      · exact (hash _).bind fun _ => (only_forEach fun _ _ => only_uses (S := {t | stageOf t.2.1 ≤ n})
          (uses_shareValue _ _ _ _ _ fun u e => e.le.trans (two _ rfl)) fun _ => id).map
    · trivial
    · trivial
  · exact (three _ rfl).elim
  · trivial
/-- The state after step W2 does not depend on the noise of v. -/
theorem opened_state {A A' : (x : Call E) → x.Ans} (h : ∀ x, Early 1 x → A x = A' x) (s : State E) (r : ℕ) (o) :
    (fixed A (step s r (.openers o))).map Prod.snd = (fixed A' (step s r (.openers o))).map Prod.snd := by
  have bind {γ : Type} {p : Code E γ} {f : γ → Code E (Output × State E)} (u : Only (Early 1) p)
      (v : ∀ a, (fixed A (f a)).map Prod.snd = (fixed A' (f a)).map Prod.snd) :
      (fixed A (p >>= f)).map Prod.snd = (fixed A' (p >>= f)).map Prod.snd := by
    rw [fixed_bind, fixed_bind, PMF.map_bind, PMF.map_bind, u.fixed h, funext v]
  have const {γ : Type} (B : (x : Call E) → x.Ans) (p : Code E γ) (f : γ → Output) (st : State E) :
      (fixed B ((fun y => (f y, st)) <$> p)).map Prod.snd = .pure st := by
    rw [fixed_map, PMF.map_comp]; exact PMF.map_const ..
  unfold step
  dsimp only
  split <;> try rfl
  all_goals try contradiction
  split_ifs <;> try rfl
  refine bind (only_opening ..) fun _ => ?_
  split_ifs
  · rfl
  · exact bind (only_quiet (quiet_hash _)) fun _ => (const ..).trans (const ..).symm

/-! ## The host of the reduction at fixed answers -/
variable (F : Primitives E) (T N : ℕ) (C : Finset Party) (t : Task) (I : Finset Attempt) (msg : Bytes) (a : Attempt)
abbrev Held := (Conf F T N × Unit) × Keys
abbrev Table' := (c : Calls) → c.Ans
def host (x : Move (scheme F T N)) (s : Held F T N) : Prog Calls Calls.Ans (x.Reply × Held F T N) := (toPrf F T N C t a).host x s
/-- The answers that the code of a party gets. -/
def answers (h : Table') (p : Secrets) : (x : Call E) → x.Ans
  | .oracle z => h (.inr z)
  | .hash x => F.hash x
  | .prf j x => if j ∈ C then F.prf (p.keys j) x else h (.inl ((min p.id j, max p.id j), x))
theorem host_step (h : Table') (i r x) (w : Conf F T N) (κ : Keys) :
    fixed h (host F T N C t a (.step i r x) ((w, ()), κ)) = if Allowed F T N w i r x then
      (fixed (answers F C h (w.state i : State E).secrets) (Out.moved (w.state i) r x)).map
        fun y => (some (y.1, notes y.1), (after F T N w i r x y, ()), κ)
    else .pure (none, (w, ()), κ) := by
  unfold host toPrf
  dsimp only
  rw [fixed_map, hosting_step]
  split_ifs
  · erw [serve_kept (r := route F C (fun z => call (R := Calls.Ans) (Sum.inr z)) (fun c => call (R := Calls.Ans) (Sum.inl c))
      (w.state i : State E).secrets) (by rintro (_ | _ | _) <;> rfl)]
    erw [map_twice, fixed_map, PMF.map_comp, fixed_via (g' := answers F C h (w.state i : State E).secrets)]
    · rfl
    rintro (_ | _ | ⟨j, y⟩) <;> try rfl
    simp only [route, keyed, answers]
    split_ifs <;> rfl
  · exact PMF.pure_map ..
/-- The tables agree except on coins of steps after the n-th. -/
def Agree (n : ℕ) (h h' : Table') : Prop :=
  (∀ z, h (.inr z) = h' (.inr z)) ∧ ∀ c x, (∀ t ∈ slot x, stageOf t.2.1 ≤ n) → h (.inl (c, x)) = h' (.inl (c, x))
variable {F T N C t I msg a} {h h' : Table'}
theorem Agree.answers (e : Agree n h h') (p : Secrets) (x : Call E) (u : Early n x) : Quiet.answers F C h p x = Quiet.answers F C h' p x := by
  rcases x with z | x | ⟨j, x⟩
  exacts [e.1 z, rfl, by simp only [Quiet.answers, e.2 _ x u]]
/-- The moves that lead to no step after the n-th. -/
def Before (n : ℕ) : Move (scheme F T N) → Prop
  | .step _ _ x => (∀ o, x = .inr (.openers o) → 2 ≤ n) ∧ ∀ v, x ≠ .inr (.values v)
  | _ => True
theorem host_same (one : 1 ≤ n) (e : Agree n h h') (x : Move (scheme F T N)) (u : Before n x) (s) :
    fixed h (host F T N C t a x s) = fixed h' (host F T N C t a x s) := by
  obtain ⟨⟨w, ⟨⟩⟩, κ⟩ := s
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact congrArg (fun v => PMF.pure (v, (w, ()), κ)) (e.1 z)
  · rw [host_step, host_step, Only.fixed (K := Early n) ?_ (e.answers _)]
    unfold Out.moved
    cases hx : input (w.state i : State E).secrets x with
    | none => trivial
    | some y =>
      have back {m : Input} (no : ∀ t, m ≠ .start t) (no' : ∀ S r J b, m ≠ .sign S r J b) (hm : y = m) : x = .inr m := by
        subst hm
        unfold input at hx
        split at hx
        · cases hx; exact (no _ rfl).elim
        · split_ifs at hx; cases hx; exact (no' _ _ _ _ rfl).elim
        all_goals first | cases hx; done | (cases hx; rfl)
      exact only_step _ _ _ one (fun o m => u.1 o (back (fun _ e => by cases e) (fun _ _ _ _ e => by cases e) m)) fun v m => u.2 v (back (fun _ e => by cases e) (fun _ _ _ _ e => by cases e) m)
  · rfl
  · exact x.elim
theorem serve_same (one : 1 ≤ n) (e : Agree n h h') {p : Player F T N α} (u : Only (Before n) p) (s) :
    fixed h (p.serve (host F T N C t a) s) = fixed h' (p.serve (host F T N C t a) s) := by
  induction p generalizing s with
  | ret b => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (u b) s)
  | ask x k ih =>
    refine (fixed_bind h (host F T N C t a x s) _).trans (Eq.trans ?_ (fixed_bind h' (host F T N C t a x s) _).symm)
    rw [host_same one e x u.1]
    exact congrArg _ (funext fun y => ih y.1 (u.2 _) y.2)
theorem only_round {run x} (u : ∀ j, Before (F := F) (T := T) (N := N) n (.step j run x)) (l : List Party) :
    Only (Before n) (Control.round F T N run x l) := by
  induction l with
  | nil => trivial
  | cons j l ih => exact ⟨u j, fun _ => ih.bind fun _ => trivial⟩
theorem only_asks (p : Prog Oracle Oracle.Ans α) : Only (Before n) (asks F T N p) := by
  unfold asks
  refine only_via (fun z => ?_) p
  exact only_call trivial
theorem before_left {j run c} : Before (F := F) (T := T) (N := N) n (.step j run (.inl c)) :=
  ⟨fun _ e => (Sum.inl_ne_inr e).elim, fun _ e => Sum.inl_ne_inr e⟩
theorem before_right {j run} {m : Input} (h1 : ∀ o, m ≠ .openers o) (h2 : ∀ v, m ≠ .values v) :
    Before (F := F) (T := T) (N := N) n (.step j run (.inr m)) :=
  ⟨fun o e => (h1 o (Sum.inr.inj e)).elim, fun v e => h2 v (Sum.inr.inj e)⟩
theorem only_requested (pk l) : Only (Before n) (requested F T N pk t I msg l) := by
  unfold requested prepare
  refine Only.bind ?_ fun _ => (only_round (fun _ => before_left) _).map
  refine (only_round (fun _ => before_left) _).bind fun _ => ?_
  iterate 3 refine (only_round (fun _ => before_right (fun _ e => by cases e) (fun _ e => by cases e)) _).bind fun _ => ?_
  trivial
theorem only_first (pk) : Only (Before 2) (firstRounds F T N pk t I msg) := by
  unfold firstRounds
  refine (only_requested ..).bind fun _ => ?_
  iterate 3 refine (only_asks _).bind fun _ => ?_
  exact (only_round (fun _ => ⟨fun _ _ => le_rfl, fun _ e => (by cases e)⟩) _).bind fun _ => trivial

/-! ## The last round -/
theorem allowed_after (w : Conf F T N) (i r m y j r' m') :
    Allowed F T N (after F T N w i r (.inr m) y) j r' (.inr m') ↔ Allowed F T N w j r' (.inr m') := by
  have started (v : Log (scheme F T N)) (i r m o l j r' c) : (v.add (.step i r (.inr m) o l)).Started j r' c ↔ v.Started j r' c :=
    ⟨fun ⟨_, _, e⟩ => (List.mem_cons.1 e).elim (fun e => by cases e) fun e => ⟨_, _, e⟩, fun ⟨_, _, e⟩ => ⟨_, _, .tail _ e⟩⟩
  have tries (v : Log (scheme F T N)) (i r m o l) : attempts F T N (v.add (.step i r (.inr m) o l)) = attempts F T N v := by
    simp only [attempts, started]
  have count (v : Log (scheme F T N)) (i r m o l) : blocks F T N (v.add (.step i r (.inr m) o l)) = blocks F T N v := zero_add _
  have bad (v : Log (scheme F T N)) (i r m o l j) : (v.add (.step i r (.inr m) o l)).Corrupt j ↔ v.Corrupt j :=
    ⟨fun e => (List.mem_cons.1 e).elim (fun e => by cases e) id, .tail _⟩
  refine and_congr (bad ..).not (and_congr (and_congr ?_ ?_) ⟨fun _ => nofun, fun _ => nofun⟩)
  · exact iff_of_eq (congrArg (· ≤ 2 ^ 64) ((count ..).trans ((count ..).trans (count ..).symm)))
  · exact iff_of_eq (congrArg (fun s => Set.ncard s ≤ 2 ^ 60) ((tries ..).trans ((tries ..).trans (tries ..).symm)))
theorem round_state {o} (l : List Party) (e : Agree 1 h h') (κ : Keys) {w w' : Conf F T N} (same : w.state = w'.state)
    (ok : ∀ j, Allowed F T N w j 1 (.inr (.openers o)) ↔ Allowed F T N w' j 1 (.inr (.openers o))) :
    (fixed h ((Control.round F T N 1 (.inr (.openers o)) l).serve (host F T N C t a) ((w, ()), κ))).map (fun y => (y.2.1.1.state, y.2.2)) =
    (fixed h' ((Control.round F T N 1 (.inr (.openers o)) l).serve (host F T N C t a) ((w', ()), κ))).map fun y => (y.2.1.1.state, y.2.2) := by
  induction l generalizing h h' w w' with
  | nil =>
    have e (g : Table') (v : Conf F T N) : (fixed g ((Control.round F T N 1 (.inr (.openers o)) []).serve (host F T N C t a)
        ((v, ()), κ))).map (fun y => (y.2.1.1.state, y.2.2)) = .pure (v.state, κ) := PMF.pure_map ..
    rw [e, e, same]
  | cons j l ih =>
    have unroll (g : Table') (v : Conf F T N) : (fixed g ((Control.round F T N 1 (.inr (.openers o)) (j :: l)).serve (host F T N C t a)
        ((v, ()), κ))).map (fun y => (y.2.1.1.state, y.2.2)) = (fixed g (host F T N C t a (.step j 1 (.inr (.openers o))) ((v, ()), κ))).bind
        fun y => (fixed g ((Control.round F T N 1 (.inr (.openers o)) l).serve (host F T N C t a) y.2)).map fun y => (y.2.1.1.state, y.2.2) := by
      refine (congrArg _ (fixed_bind g (host F T N C t a (.step j 1 (.inr (.openers o))) ((v, ()), κ)) _)).trans
        ((PMF.map_bind ..).trans (congrArg _ (funext fun y => ?_)))
      erw [Proof.Text.serve_map, fixed_map, PMF.map_comp]; rfl
    rw [unroll, unroll, host_step, host_step]
    by_cases go : Allowed F T N w j 1 (.inr (.openers o))
    swap
    · erw [if_neg go, if_neg (mt (ok j).2 go), PMF.pure_bind, PMF.pure_bind]; exact ih e same ok
    erw [if_pos go, if_pos ((ok j).1 go), PMF.bind_map, PMF.bind_map, ← same]
    let R (st : State E) := (fixed h' ((Control.round F T N 1 (.inr (.openers o)) l).serve (host F T N C t a)
      ((after F T N w' j 1 (.inr (.openers o)) (.refused, st), ()), κ))).map fun y => (y.2.1.1.state, y.2.2)
    have key := congrArg (·.bind R) (opened_state (e.answers (F := F) (C := C) (w.state j : State E).secrets) (w.state j) 1 o)
    simp only [PMF.bind_map] at key
    refine Eq.trans (congrArg _ (funext fun y => ih e ?_ fun k => ?_)) (key.trans (congrArg _ (funext fun y =>
      ih ⟨fun _ => rfl, fun _ _ _ => rfl⟩ rfl fun k => ?_)))
    · exact congrArg (update · j y.2) same
    · exact (allowed_after ..).trans ((ok k).trans (allowed_after ..).symm)
    · exact (allowed_after ..).trans (allowed_after ..).symm

/-! ## The whole run -/
variable (F T N C t I msg a)
def first : Prog Calls Calls.Ans (Given E × Held F T N) := (toPrf F T N C t a).first ()
/-- The dealer and the honest coordinator up to step W2. -/
def stage : Prog Calls Calls.Ans (Record × Held F T N) :=
  first F T N C t a >>= fun y => (coordinator F T N t I msg y.1).serve (host F T N C t a) y.2
/-- What the run leaves, without the values that the coordinator adds up and without the log. -/
structure Left (E : Evaluator) where
  (rid : Digest) (picks : ByAttempt (Rounded × Fin 8192 × Pick)) (valued : Attempt → Bool) (state : Party → State E) (κ : Keys)
def left (y : Record × Held F T N) : Left E := ⟨y.1.rid, y.1.picks, fun b => (y.1.values b).isSome, y.2.1.1.state, y.2.2⟩
variable {F T N C t I msg a}
theorem first_same (e : Agree n h h') : fixed h (first F T N C t a) = fixed h' (first F T N C t a) := by
  refine Only.fixed (K := fun c : Calls => c.isRight) ?_ ?_
  · refine Only.bind (only_via (fun z => ?_) keyGen) fun _ _ _ => trivial
    exact only_call rfl
  · rintro (c | z) u
    · cases u
    · exact e.1 z
theorem stage_late (e : Agree 2 h h') : fixed h (stage F T N C t I msg a) = fixed h' (stage F T N C t I msg a) := by
  rw [stage, fixed_bind, fixed_bind, first_same e]
  exact congrArg _ (funext fun y => serve_same one_le_two e (only_first _) _)
theorem stage_left (e : Agree 1 h h') :
    (fixed h (stage F T N C t I msg a)).map (left F T N) = (fixed h' (stage F T N C t I msg a)).map (left F T N) := by
  rw [stage, fixed_bind, fixed_bind, first_same e, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  have bind {γ : Type} {p : Player F T N γ} {f : γ → Player F T N Record} (u : Only (Before 1) p) (v : ∀ b s,
      (fixed h ((f b).serve (host F T N C t a) s)).map (left F T N) = (fixed h' ((f b).serve (host F T N C t a) s)).map (left F T N)) (s) :
      (fixed h ((p >>= f).serve (host F T N C t a) s)).map (left F T N) =
        (fixed h' ((p >>= f).serve (host F T N C t a) s)).map (left F T N) := by
    erw [serve_then, fixed_bind, fixed_bind, PMF.map_bind, PMF.map_bind, serve_same le_rfl e u]
    exact congrArg _ (funext fun r => v r.1 r.2)
  unfold coordinator firstRounds
  refine bind (only_requested ..) (fun ⟨⟨rid, x⟩, r⟩ => bind (only_asks _) fun o => bind (only_asks _) fun μ =>
    bind (only_asks _) fun c s => ?_) _
  obtain ⟨⟨w, ⟨⟩⟩, κ⟩ := s
  have key := congrArg (PMF.map fun y : (Party → State E) × Keys => (⟨rid, c, fun b => (c b).isSome, y.1, y.2⟩ : Left E))
    (round_state (F := F) (C := C) (t := t) (a := a) (o := o) t.signers.toList e κ (w := w) rfl fun _ => Iff.rfl)
  have side (g : Table') (f : ByParty Output → ByAttempt (Fin P4)) (same : ∀ r b, (f r b).isSome = (c b).isSome) :
      (fixed g (((fun r => (⟨rid, c, f r⟩ : Record)) <$> Control.round F T N 1 (.inr (.openers o)) t.signers.toList).serve (host F T N C t a)
        ((w, ()), κ))).map (left F T N) = ((fixed g ((Control.round F T N 1 (.inr (.openers o)) t.signers.toList).serve (host F T N C t a)
        ((w, ()), κ))).map fun y => (y.2.1.1.state, y.2.2)).map
        fun y : (Party → State E) × Keys => (⟨rid, c, fun b => (c b).isSome, y.1, y.2⟩ : Left E) := by
    erw [Proof.Text.serve_map, fixed_map, PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun y => congrArg (Left.mk rid c · _ _) (funext (same y.1)))
  exact (side h _ fun _ _ => Option.isSome_map ..).trans (key.trans (side h' _ fun _ _ => Option.isSome_map ..).symm)
theorem chance_eq (last : Record → Held F T N → Prog Calls Calls.Ans Bool) :
    (prf F false).chance (fun _ => ({ toPrf F T N C t a with last := last } : Layer _ _ _ _ _ _).run
      (coordinator F T N t I msg) ()) =
    (lazy Tie.laws (stage F T N C t I msg a >>= fun y => last y.1 y.2) (fun _ => none) true).toReal := by
  rw [prf, chance_on, play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure, stage, then_assoc]
  exact congrArg (fun p : PMF Bool => (p true).toReal) (lazy_side ..)
end Graupel.Luck.Quiet
