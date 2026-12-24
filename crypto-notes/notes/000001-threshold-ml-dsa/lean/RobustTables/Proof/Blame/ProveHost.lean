import RobustTables.Proof.Blame.Tools
import RobustTables.Proof.Luck.Flat

/-! # The calls of the simulator under the record of chains -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Proving
variable (C' : Finset p.Party) (Q : ℕ) (key : Key) (g : Fns Y C) (v : Val Y C)

theorem gives_world (s : X.State) (src side) :
    Gives (byFun g) (trueWorld key s src side) (worldOf key (low g) (keysIn g) s.1 s.2.2 src side) := fun u => by
  rw [trueWorld, (true_extra (.inr ())).seq, lawWith_seq, law_foldlM (F := adding key (low g) s.2.2), PMF.pure_bind,
    law_foldlM (F := fun W d => { W with masks := update W.masks d (latesOf (low g) (.inr d)) }), foldl_masks]
  · have := foldl_adding (key := key) (low g) (keysIn g) s.1 s.2.2 src side src.items []
    refine congrArg (fun W => PMF.pure (W, u)) ?_
    simp only [worldOf, List.not_mem_nil, if_false, List.append_nil, List.mem_reverse] at this ⊢
    erw [this]
    rfl
  · exact fun W d => (gives_fixed (c := routed (lift (masksOf d))) (v := low g (.inl (.inr (.inr d)))) rfl).map _ u
  · rintro W (n | n | n)
    · exact (gives_fixed (c := routed (keysOf n)) (v := low g (.inr (.inr n))) rfl).map _ u
    · exact (gives_fixed (c := routed (lift (lift (look (.kitKeys n))))) (v := low g (.inl (.inl (.inr (.kitKeys n))))) rfl).map _ u
    · exact (gives_fixed (c := routed (lift (lift (look (.coinKeys n))))) (v := low g (.inl (.inl (.inr (.coinKeys n))))) rfl).map _ u
theorem gives_value (u : Sim Y C) (j c) : Gives (byFun g) (valuing C' key u.up (.inr (.prove j c))) (trueVal C' key g u (j, c)) := fun t => by
  have e : Gives (byFun g) (statement (truePorts (Y := Y) (C := C) key u.state).early (truePorts key u.state).late u.state.1 j c)
      (statementOf Y (low g) u.state.1 j c) := gives_fixed (by rcases c with (_ | _) | (_ | _) <;> rfl)
  show lawWith _ (_ >>= _) _ = _
  rw [e.seq]
  exact (gives_world key g u.state _ _).map _ t

/-- The state below signatures and accounts: the record of calls, the holders and the chains. -/
abbrev Below (Y : X.Ledger) (C : Finset p.Party) := Note Y C × X.State × Chains Y C × Unit
/-- The host of the calls of the simulator, with the record of chains. -/
def kept : (z : Y.Inner C) → Below Y C → PMF (Inner.Val z × Below Y C) := under (under (under (byFun g) (recording v)) (playing C' Q key)) Sworn.noting
/-- A call on the record. -/
theorem mem_watch {x u r u'} (w : Gives (byFun g) (valuing C' key u.up x) v) (h : Step C' Q key g x u r u') :
    ∃ y ∈ (lawWith (tower (own (V := Extra.Val)) (kept C' Q key g v)) (feigned' C' x u.up.1) (u.log, u.book, u.note, u.state, u.chains, ())).support,
      r = y.1.1 ∧ u'.up = (y.1.2, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1) ∧ u'.chains = y.2.2.2.2.2.1 := by
  have h : ((r, u'), ()) ∈ (lawWith (byFun g) (watch C' Q key x u) ()).support := by
    rw [law_byFun, PMF.mem_support_map_iff]; exact ⟨_, h, rfl⟩
  rw [watch, w.seq] at h
  obtain ⟨a, ha, h⟩ := mem_lawWith_seq.1 h
  cases mem_lawWith_pure.1 h
  have h₁ := (Luck.mem_under (g := byFun g) (k := recording v) (r := (a.1.1, a.1.2, a.2))).2 ha
  obtain ⟨b, hb, e⟩ := mem_lawWith_map.1 h₁
  have h₂ := (Luck.mem_under (k := playing C' Q key) (r := (b.1.1, b.1.2, b.2))).2 hb
  have h₃ := (Luck.mem_under (k := Sworn.noting) (r := (b.1.1.1, b.1.1.2, b.1.2, b.2))).2 h₂
  have h₄ := (Luck.mem_under (k := logged (Y := Y)) (r := (b.1.1.1.1, b.1.1.1.2, b.1.1.2, b.1.2, b.2))).2 h₃
  have h₅ := (Luck.mem_under (k := feignedActs (own (V := Extra.Val))) (r := (b.1.1.1.1.1, b.1.1.1.1.2, b.1.1.1.2, b.1.1.2, b.1.2, b.2))).2 h₄
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  refine ⟨_, h₅, ?_, ?_, ?_⟩
  · exact (congrArg Prod.fst e₁).symm
  · exact (congrArg Prod.snd e₁).symm
  · exact (congrArg Prod.fst e₂).symm
/-- Code of the game below leaves the chains alone. -/
theorem law_lift {α : Type} (c : X.Whole α) (R : Chains Y C) :
    lawWith (under (byFun g) (recording v)) (lift c) (R, ()) = (fixed (low g) c).map fun a => (a, R, ()) := by
  induction c with
  | ret a => exact (PMF.pure_map (fun a => (a, R, ())) a).symm
  | draw l k ih => simp only [lift, Prog.via, lawWith, fixed, PMF.map_bind] at ih ⊢; exact congrArg l.bind (funext ih)
  | ask z k ih =>
    have e : under (byFun g) (recording v) (.inl z) (R, ()) = .pure (low g z, R, ()) := by
      simp only [under, recording, lawWith_map, lawWith_call, byFun, PMF.pure_map]; rfl
    show lawWith _ (call (R := Oracle.Val) (.inl z) >>= fun r => lift (k r)) _ = _
    rw [lawWith_call_seq, e, PMF.pure_bind]
    exact ih _
/-- The calls on names and steps. -/
def Hashes : Y.Inner C → Prop | .inr (.inl (.name ..)) | .inr (.inl (.step ..)) => True | _ => False
theorem kept_rest {z : Y.Inner C} (h : ¬ Hashes z) (N s R) :
    kept C' Q key g v z (N, s, R, ()) = (Sworn.inner C' Q key g z (N, s, ())).map fun r => (r.1, r.2.1, r.2.2.1, R, ()) := by
  rcases z with (z | x) | z | u
  · simp only [kept, Sworn.inner, under, Sworn.noting, playing, recording, lawWith_map, lawWith_call, byFun, PMF.pure_map]
  · simp only [kept, Sworn.inner, under, Sworn.noting, playing, lawWith_map, lawWith_call, PMF.map_comp]
    erw [law_lift]
    simp only [law_byFun, Pairs.fixed_lift, PMF.map_comp]; rfl
  · cases z with
    | name | step => exact (h trivial).elim
    | _ => simp only [kept, Sworn.inner, under, Sworn.noting, playing, recording, Ledger.extra, own, lawWith_map, lawWith_call, byFun, PMF.pure_map]
  · simp only [kept, Sworn.inner, under, Sworn.noting, playing, recording, Ledger.extra, own, lawWith_map, lawWith_call, byFun, PMF.pure_map]
theorem kept_quiet {α : Type} {c : Prog (Y.Inner C) Inner.Val α} (h : Safely (¬ Hashes ·) (fun _ => True) c) (N s R) :
    lawWith (kept C' Q key g v) c (N, s, R, ()) = (lawWith (Sworn.inner C' Q key g) c (N, s, ())).map fun r => (r.1, r.2.1, r.2.2.1, R, ()) := by
  induction c generalizing N s with
  | ret a => exact (PMF.pure_map (fun r : α × Note Y C × X.State × Unit => (r.1, r.2.1, r.2.2.1, R, ())) (a, N, s, ())).symm
  | draw l k ih => simp only [lawWith, PMF.map_bind]; exact congrArg l.bind (funext fun b => ih b (h b) N s)
  | ask z k ih =>
    rw [lawWith, lawWith, kept_rest C' Q key g v h.1, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 (h.2 _) r.2.1 r.2.2.1)
variable {C' Q key g} in
theorem kept_pure {α : Type} {c : Prog (Y.Inner C) Inner.Val α} (h : Safely (¬ Hashes ·) (fun _ => True) c) {N N' s a} (R)
    (e : lawWith (Sworn.inner C' Q key g) c (N, s, ()) = .pure (a, N', s, ())) : lawWith (kept C' Q key g v) c (N, s, R, ()) = .pure (a, N', s, R, ()) := by
  rw [kept_quiet C' Q key g v h, e, PMF.pure_map]
theorem safe_play (x : X.Move) : Safely (¬ Hashes ·) (fun _ => True) (Ledger.play (Y := Y) (C := C) x) := ⟨id, fun _ => trivial⟩
theorem safe_told (F : X.Front) (j c) : Safely (¬ Hashes ·) (fun _ => True) ((falsePorts (Y := Y) (C := C) F).told j c) := by
  cases c <;> exact safe_play _
theorem safe_world (F : X.Front) (src side) : Safely (¬ Hashes ·) (fun _ => True) ((falsePorts (Y := Y) (C := C) F).world src side) :=
  Safely.bind (P := fun _ => True) ⟨id, fun _ => trivial⟩ fun _ _ =>
    Safely.foldlM (P := fun _ => True) (fun _ _ _ _ => (safe_play _).map fun _ _ => trivial) trivial
theorem safe_statement (F F' : X.Front) (j c) :
    Safely (¬ Hashes ·) (fun _ => True) (statement (Y := Y) (falsePorts (Y := Y) (C := C) F).early (falsePorts F).late F' j c) := by
  rcases c with (_ | _) | _ | _
  exacts [(safe_play _).map fun _ _ => trivial, trivial, (safe_play _).map fun _ _ => trivial, (safe_play _).map fun _ _ => trivial]
/-- The chains after a call on a name, and on a step. -/
def onName (R : Chains Y C) (j : p.Party) (c : X.Fore ⊕ X.Aft) : Chains Y C :=
  (update R.1 (.name (j, c)) (R.1 (.name (j, c)) <|> some (more g (.name j c))), update R.2 (j, c) (R.2 (j, c) <|> some v))
def onStep (R : Chains Y C) (r : ℕ) (d : Y.Dg) (e : (Y.accounting C).Part) : Chains Y C :=
  (update R.1 (.step r d e) (R.1 (.step r d e) <|> some (more g (.step r d e))), R.2)
theorem kept_name (N s R j c) : lawWith (kept C' Q key g v) (own (V := Extra.Val) (.inl (.name j c))) (N, s, R, ()) =
    .pure (more g (.name j c), Sworn.noted (.name j c) (more g (.name j c)) N, s, onName g v R j c, ()) := by
  refine (lawWith_call (kept C' Q key g v) (.inr (.inl (.name j c))) _).trans ?_
  simp only [kept, under, Sworn.noting, playing, recording, Ledger.extra, own, lawWith_map, lawWith_call, byFun, PMF.pure_map]; rfl
theorem kept_step (N s R r d e) : lawWith (kept C' Q key g v) (own (V := Extra.Val) (.inl (.step r d e))) (N, s, R, ()) =
    .pure (more g (.step r d e), N, s, onStep g R r d e, ()) := by
  refine (lawWith_call (kept C' Q key g v) (.inr (.inl (.step r d e))) _).trans ?_
  simp only [kept, under, Sworn.noting, playing, recording, Ledger.extra, own, lawWith_map, lawWith_call, byFun, PMF.pure_map]; rfl

/-! ## The simulated message -/
/-- The table holds values of the functions. -/
def Held (R : Chains Y C) : Prop := ∀ z a, R.1 z = some a → full g z = some a
variable {g}
theorem update_full {R : Chains Y C} (h : Held g R) (z) : update R.1 z (R.1 z <|> full g z) z = full g z := by
  rw [update_self]
  cases e : R.1 z with
  | none => rfl
  | some a => exact (h z a e).symm
theorem update_true {R : Chains Y C} (h : Held g R) (z) (s) : Held g (update R.1 z (R.1 z <|> full g z), s) := fun y a e => by
  by_cases c : y = z
  · subst c; exact (update_full h y).symm.trans e
  · exact h y a ((update_of_ne c ..).symm.trans e)
theorem update_grows {R : Chains Y C} (h : Held g R) (z) : ∀ y a, R.1 y = some a → update R.1 z (R.1 z <|> full g z) y = some a := fun y a e => by
  by_cases c : y = z
  · subst c; exact (update_full h y).trans (h y a e)
  · exact (update_of_ne c ..).trans e
theorem mem_talk {Z σ : Type} {V : Z → Type} {K : (z : Z) → σ → PMF (V z × σ)} {put : Chains Y C → σ}
    {hash : ℕ → Y.Dg → (Y.accounting C).Part → Prog Z V (Y.Dg × (Y.accounting C).Coins)}
    (h : ∀ R r d e, lawWith K (hash r d e) (put R) = .pure (more g (.step r d e), put (onStep g R r d e))) (S : Y.Statement) (x st n d t) (R : Chains Y C)
    (tr : Held g R) (leads : Leads R.1 x st d t) (goes : ¬ Checks.Stops (G := (Y.accounting C).toChecks) S t) :
    ∀ y ∈ (lawWith K (Checks.talk (G := (Y.accounting C).toChecks) S hash (fun t => sample (Accounting.drawn S t)) n d t) (put R)).support,
      ∃ R' d' t', y.2 = put R' ∧ R'.2 = R.2 ∧ Held g R' ∧ Leads R'.1 x st d' t' ∧
        (y.1 = none → Checks.Stops (G := (Y.accounting C).toChecks) S t') ∧
        ∀ m, y.1 = some m → m = t' ∧ ¬ Checks.Stops (G := (Y.accounting C).toChecks) S m ∧ m.length = t.length + n := by
  induction n generalizing d t R with
  | zero =>
    intro y hy
    cases mem_lawWith_pure.1 hy
    exact ⟨R, d, t, rfl, rfl, tr, leads, nofun, fun m e => by cases e; exact ⟨rfl, goes, rfl⟩⟩
  | succ n ih =>
    intro y hy
    rw [Checks.talk, lawWith_sample_seq, PMF.mem_support_bind_iff] at hy
    obtain ⟨e, -, hy⟩ := hy
    rw [lawWith_seq, h, PMF.pure_bind] at hy
    have tr' : Held g (onStep g R (t.length + 1) d e) := update_true tr (.step (t.length + 1) d e) R.2
    have leads' : Leads (onStep g R (t.length + 1) d e).1 x st (more g (.step (t.length + 1) d e)).1 (t ++ [(e, (more g (.step (t.length + 1) d e)).2)]) :=
      .step (leads.mono (update_grows tr (.step (t.length + 1) d e))) (update_full tr (.step (t.length + 1) d e))
    dsimp only at hy
    split_ifs at hy with c
    · cases mem_lawWith_pure.1 hy
      exact ⟨_, _, _, rfl, rfl, tr', leads', fun _ => c, nofun⟩
    · obtain ⟨R', d', t', a₁, a₂, a₃, a₄, a₅, a₆⟩ := ih _ _ _ tr' leads' c y hy
      refine ⟨R', d', t', a₁, a₂, a₃, a₄, a₅, fun m e => ?_⟩
      obtain ⟨b₁, b₂, b₃⟩ := a₆ m e
      exact ⟨b₁, b₂, by rw [b₃, List.length_append, List.length_singleton]; omega⟩
variable (g) in
/-- The message of an honest prover in the simulation. -/
theorem mem_prove {L : Log Y C} {b : Keys Y} {N s} {R : Chains Y C} {j c S hs} (tr : Held g R) (named : R.1 (.name (j, c)) = some (more g (.name j c))) :
    ∀ y ∈ (lawWith (tower (own (V := Extra.Val)) (kept C' Q key g v)) (act (.prove j (more g (.name j c)) S hs)) (L, b, N, s, R, ())).support,
      ∃ R' d' t', y.2 = (proved L j (more g (.name j c)) S hs y.1, b, N, s, R', ()) ∧ R'.2 = R.2 ∧ Held g R' ∧ Leads R'.1 (j, c) (more g (.name j c)) d' t' ∧
        (y.1 = none → Checks.Stops (G := (Y.accounting C).toChecks) S t') ∧
        ∀ m, y.1 = some m → m = t' ∧ ¬ Checks.Stops (G := (Y.accounting C).toChecks) S m ∧ m.length = Checks.depth (G := (Y.accounting C).toChecks) S + 2 := by
  intro y hy
  rw [act, own, lawWith_call] at hy
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  obtain ⟨a, ha, hw⟩ := mem_lawWith_seq.1 hw
  cases mem_lawWith_pure.1 hw
  obtain ⟨R', d', t', a₁, a₂, a₃, a₄, a₅, a₆⟩ := mem_talk (K := under (kept C' Q key g v) (logged (Y := Y))) (put := fun R => (b, N, s, R, ()))
    (fun R r d e => by rw [law_logged, kept_step, PMF.pure_map]) S (j, c) _ _ _ [] R tr (.base named) (fun ⟨_, _, _, h, _⟩ => by simp at h) a ha
  refine ⟨R', d', t', ?_, a₂, a₃, a₄, a₅, fun m e => by simpa using a₆ m e⟩
  show (_, a.2) = _
  rw [a₁]; rfl
end Proving

end RobustTables.Blame
