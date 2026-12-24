import RobustTables.Proof.PassesJoined.Plan
import RobustTables.Proof.Luck.Flat

/-! # The calls of the simulator under the record of chains -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
open RobustTables.Knitting (true_extra)
open RobustTables.Sworn (foldl_masks law_foldlM law_byFun law_logged gives_fixed)
open RobustTables.Knitting (proved)
set_option linter.unusedSectionVars false
namespace Proving
variable (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key) (g : Fns J C) (v : Val J C)

theorem gives_world (B : J.Board) (src runs side) : Gives (byFun g) (holdingOf B src runs side) (falseOf C (low g) (keysIn g) B src runs side) := fun u => by
  rw [holdingOf, (true_extra (.inr ())).seq, lawWith_map,
    law_foldlM (F := fun W d => { W with masks := update W.masks d fun e => if Meets C e then latesOf (low g) (.inr d) e else 0 }), foldl_masks, PMF.pure_map]
  · rfl
  · exact fun W d => (gives_fixed (c := lift (lift (lift (Firm.masksOf d)))) (v := low g (.inl (.inr (.inr d)))) rfl).map _ u
theorem gives_value (u : Sim J C) (j c) : Gives (byFun g) (valuing U u.up (.inr (.prove j c))) (trueVal U g u (j, c)) := fun t => by
  have e : Gives (byFun g) (stating u.front j c) (claimOf (low g) u.front j c) := gives_fixed (by rcases c with ((_ | _) | (_ | _)) | _ <;> rfl)
  show lawWith _ (_ >>= _) _ = _
  rw [e.seq]
  exact (gives_world g u.board _ _ _).map _ t

/-- The state below signatures and accounts: the record of calls, the holders and the chains. -/
abbrev Below (J : X.Knit) (C : Finset p.Party) := Note J C × Low J C × Chains J C × Unit
/-- The host of the calls of the simulator, with the record of chains. -/
def kept : (z : J.Inner C) → Below J C → PMF (Inner.Val z × Below J C) := under (under (under (byFun g) (recording v)) (playing U w Q key)) Knitting.noting
/-- A call on the record. -/
theorem mem_watch {x u r u'} (hv : Gives (byFun g) (valuing U u.up x) v) (h : Step U w Q key g x u r u') :
    ∃ y ∈ (lawWith (tower (own (V := Extra.Val)) (kept U w Q key g v)) (feigned U x u.up.1) (u.log, u.book, u.note, u.low, u.chains, ())).support,
      r = y.1.1 ∧ u'.up = (y.1.2, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1) ∧ u'.chains = y.2.2.2.2.2.1 := by
  have h : ((r, u'), ()) ∈ (lawWith (byFun g) (watch U w Q key x u) ()).support := by
    rw [law_byFun, PMF.mem_support_map_iff]; exact ⟨_, h, rfl⟩
  rw [watch, hv.seq] at h
  obtain ⟨a, ha, h⟩ := mem_lawWith_seq.1 h
  cases mem_lawWith_pure.1 h
  have h₁ := (Luck.mem_under (g := byFun g) (k := recording v) (r := (a.1.1, a.1.2, a.2))).2 ha
  obtain ⟨b, hb, e⟩ := mem_lawWith_map.1 h₁
  have h₂ := (Luck.mem_under (k := playing U w Q key) (r := (b.1.1, b.1.2, b.2))).2 hb
  have h₃ := (Luck.mem_under (k := Knitting.noting) (r := (b.1.1.1, b.1.1.2, b.1.2, b.2))).2 h₂
  have h₄ := (Luck.mem_under (k := logged (Y := J.Y)) (r := (b.1.1.1.1, b.1.1.1.2, b.1.1.2, b.1.2, b.2))).2 h₃
  have h₅ := (Luck.mem_under (k := feignedActs (own (V := Extra.Val))) (r := (b.1.1.1.1.1, b.1.1.1.1.2, b.1.1.1.2, b.1.1.2, b.1.2, b.2))).2 h₄
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  refine ⟨_, h₅, ?_, ?_, ?_⟩
  · exact (congrArg Prod.fst e₁).symm
  · exact (congrArg Prod.snd e₁).symm
  · exact (congrArg Prod.fst e₂).symm
/-- Code of the game below leaves the chains alone. -/
theorem law_lift {α : Type} (c : J.R.Below C (Course.Oracle X) Course.Oracle.Val α) (T : Chains J C) :
    lawWith (under (byFun g) (recording v)) (lift c) (T, ()) = (fixed (mid g) c).map fun a => (a, T, ()) := by
  induction c with
  | ret a => exact (PMF.pure_map (fun a => (a, T, ())) a).symm
  | draw l k ih => simp only [lift, Prog.via, lawWith, fixed, PMF.map_bind] at ih ⊢; exact congrArg l.bind (funext ih)
  | ask z k ih =>
    have e : under (byFun g) (recording v) (.inl z) (T, ()) = .pure (mid g z, T, ()) := by
      simp only [under, recording, lawWith_map, lawWith_call, byFun, PMF.pure_map]; rfl
    show lawWith _ (call (R := Oracle.Val) (.inl z) >>= fun r => lift (k r)) _ = _
    rw [lawWith_call_seq, e, PMF.pure_bind]
    exact ih _
/-- The calls on names and steps. -/
def Hashes : J.Inner C → Prop | .inr (.inl (.name ..)) | .inr (.inl (.step ..)) => True | _ => False
theorem kept_rest {z : J.Inner C} (h : ¬ Hashes z) (N s T) :
    kept U w Q key g v z (N, s, T, ()) = (inner U w Q key g z (N, s, ())).map fun r => (r.1, r.2.1, r.2.2.1, T, ()) := by
  rcases z with x | z | u
  · simp only [kept, inner, under, Knitting.noting, playing, lawWith_map, lawWith_call, PMF.map_comp]
    erw [law_lift]
    simp only [law_byFun, Pairs.fixed_lift, PMF.map_comp]; rfl
  · cases z with
    | name | step => exact (h trivial).elim
    | _ => simp only [kept, inner, under, Knitting.noting, playing, recording, Knit.extra, own, lawWith_map, lawWith_call, byFun, PMF.pure_map]
  · simp only [kept, inner, under, Knitting.noting, playing, recording, Knit.extra, own, lawWith_map, lawWith_call, byFun, PMF.pure_map]
theorem kept_quiet {α : Type} {c : Prog (J.Inner C) Inner.Val α} (h : Safely (¬ Hashes ·) (fun _ => True) c) (N s T) :
    lawWith (kept U w Q key g v) c (N, s, T, ()) = (lawWith (inner U w Q key g) c (N, s, ())).map fun r => (r.1, r.2.1, r.2.2.1, T, ()) := by
  induction c generalizing N s with
  | ret a => exact (PMF.pure_map (fun r : α × Note J C × Low J C × Unit => (r.1, r.2.1, r.2.2.1, T, ())) (a, N, s, ())).symm
  | draw l k ih => simp only [lawWith, PMF.map_bind]; exact congrArg l.bind (funext fun b => ih b (h b) N s)
  | ask z k ih =>
    rw [lawWith, lawWith, kept_rest U w Q key g v h.1, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 (h.2 _) r.2.1 r.2.2.1)
variable {U w Q key g} in
theorem kept_pure {α : Type} {c : Prog (J.Inner C) Inner.Val α} (h : Safely (¬ Hashes ·) (fun _ => True) c) {N N' s a} (T)
    (e : lawWith (inner U w Q key g) c (N, s, ()) = .pure (a, N', s, ())) : lawWith (kept U w Q key g v) c (N, s, T, ()) = .pure (a, N', s, T, ()) := by
  rw [kept_quiet U w Q key g v h, e, PMF.pure_map]
theorem safe_play (x : X.Move ⊕ J.R.Turn C) : Safely (¬ Hashes ·) (fun _ => True) (Knit.play x) := ⟨id, fun _ => trivial⟩
theorem safe_world (B : J.Board) (src runs side) : Safely (¬ Hashes ·) (fun _ => True) ((falsePorts (C := C) B).world src runs side) :=
  Safely.bind (P := fun _ => True) ⟨id, fun _ => trivial⟩ fun _ _ => Safely.map (P := fun _ => True)
    (Safely.foldlM (P := fun _ => True) (fun _ _ _ _ => (safe_play _).map fun _ _ => trivial) trivial) fun _ _ => trivial
theorem safe_stated (B : J.Board) (j c) : Safely (¬ Hashes ·) (fun _ => True) (stated (falsePorts (C := C) B) B j c) := by
  rcases c with c | c
  · refine Safely.bind (P := fun _ => True) (by cases c <;> exact safe_play _) fun _ _ => Safely.ite (fun _ => Safely.map (P := fun _ => True) ?_ fun _ _ => trivial) fun _ => trivial
    rcases c with (_ | _) | _ | _
    exacts [(safe_play _).map fun _ _ => trivial, trivial, (safe_play _).map fun _ _ => trivial, (safe_play _).map fun _ _ => trivial]
  · trivial
/-- The chains after a call on a name, and on a step. -/
def onName (T : Chains J C) (j : p.Party) (c : J.Matter) : Chains J C :=
  (update T.1 (.name (j, c)) (T.1 (.name (j, c)) <|> some (more g (.name j c))), update T.2 (j, c) (T.2 (j, c) <|> some v))
def onStep (T : Chains J C) (r : ℕ) (d : J.Y.Dg) (e : (J.accounting C).Part) : Chains J C :=
  (update T.1 (.step r d e) (T.1 (.step r d e) <|> some (more g (.step r d e))), T.2)
theorem kept_name (N s T j c) : lawWith (kept U w Q key g v) (own (V := Extra.Val) (.inl (.name j c))) (N, s, T, ()) =
    .pure (more g (.name j c), Knitting.noted (.name j c) (more g (.name j c)) N, s, onName g v T j c, ()) := by
  refine (lawWith_call (kept U w Q key g v) (.inr (.inl (.name j c))) _).trans ?_
  simp only [kept, under, Knitting.noting, playing, recording, Knit.extra, own, lawWith_map, lawWith_call, byFun, PMF.pure_map]; rfl
theorem kept_step (N s T r d e) : lawWith (kept U w Q key g v) (own (V := Extra.Val) (.inl (.step r d e))) (N, s, T, ()) =
    .pure (more g (.step r d e), N, s, onStep g T r d e, ()) := by
  refine (lawWith_call (kept U w Q key g v) (.inr (.inl (.step r d e))) _).trans ?_
  simp only [kept, under, Knitting.noting, playing, recording, Knit.extra, own, lawWith_map, lawWith_call, byFun, PMF.pure_map]; rfl

/-! ## The simulated message -/
/-- The table holds values of the functions. -/
def Held (T : Chains J C) : Prop := ∀ z a, T.1 z = some a → full g z = some a
variable {g}
theorem update_full {T : Chains J C} (h : Held g T) (z) : update T.1 z (T.1 z <|> full g z) z = full g z := by
  rw [update_self]
  cases e : T.1 z with
  | none => rfl
  | some a => exact (h z a e).symm
theorem update_true {T : Chains J C} (h : Held g T) (z) (s) : Held g (update T.1 z (T.1 z <|> full g z), s) := fun y a e => by
  by_cases c : y = z
  · subst c; exact (update_full h y).symm.trans e
  · exact h y a ((update_of_ne c ..).symm.trans e)
theorem update_grows {T : Chains J C} (h : Held g T) (z) : ∀ y a, T.1 y = some a → update T.1 z (T.1 z <|> full g z) y = some a := fun y a e => by
  by_cases c : y = z
  · subst c; exact (update_full h y).trans (h y a e)
  · exact (update_of_ne c ..).trans e
theorem mem_talk {Z σ : Type} {V : Z → Type} {K : (z : Z) → σ → PMF (V z × σ)} {put : Chains J C → σ}
    {hash : ℕ → J.Y.Dg → (J.accounting C).Part → Prog Z V (J.Y.Dg × (J.accounting C).Coins)}
    (h : ∀ T r d e, lawWith K (hash r d e) (put T) = .pure (more g (.step r d e), put (onStep g T r d e))) (S : J.toJoint.Statement) (x st n d t) (T : Chains J C)
    (tr : Held g T) (leads : Leads T.1 x st d t) (goes : ¬ Checks.Stops (G := (J.accounting C).toChecks) S t) :
    ∀ y ∈ (lawWith K (Checks.talk (G := (J.accounting C).toChecks) S hash (fun t => sample (Accounting.drawn S t)) n d t) (put T)).support,
      ∃ T' d' t', y.2 = put T' ∧ T'.2 = T.2 ∧ Held g T' ∧ Leads T'.1 x st d' t' ∧
        (y.1 = none → Checks.Stops (G := (J.accounting C).toChecks) S t') ∧
        ∀ m, y.1 = some m → m = t' ∧ ¬ Checks.Stops (G := (J.accounting C).toChecks) S m ∧ m.length = t.length + n := by
  induction n generalizing d t T with
  | zero =>
    intro y hy
    cases mem_lawWith_pure.1 hy
    exact ⟨T, d, t, rfl, rfl, tr, leads, nofun, fun m e => by cases e; exact ⟨rfl, goes, rfl⟩⟩
  | succ n ih =>
    intro y hy
    rw [Checks.talk, lawWith_sample_seq, PMF.mem_support_bind_iff] at hy
    obtain ⟨e, -, hy⟩ := hy
    rw [lawWith_seq, h, PMF.pure_bind] at hy
    have tr' : Held g (onStep g T (t.length + 1) d e) := update_true tr (.step (t.length + 1) d e) T.2
    have leads' : Leads (onStep g T (t.length + 1) d e).1 x st (more g (.step (t.length + 1) d e)).1 (t ++ [(e, (more g (.step (t.length + 1) d e)).2)]) :=
      .step (leads.mono (update_grows tr (.step (t.length + 1) d e))) (update_full tr (.step (t.length + 1) d e))
    dsimp only at hy
    split_ifs at hy with c
    · cases mem_lawWith_pure.1 hy
      exact ⟨_, _, _, rfl, rfl, tr', leads', fun _ => c, nofun⟩
    · obtain ⟨T', d', t', a₁, a₂, a₃, a₄, a₅, a₆⟩ := ih _ _ _ tr' leads' c y hy
      refine ⟨T', d', t', a₁, a₂, a₃, a₄, a₅, fun m e => ?_⟩
      obtain ⟨b₁, b₂, b₃⟩ := a₆ m e
      exact ⟨b₁, b₂, by rw [b₃, List.length_append, List.length_singleton]; omega⟩
variable (g) in
/-- The message of an honest prover in the simulation. -/
theorem mem_prove {L : Log J C} {b : Keys J.Y} {N s} {T : Chains J C} {j c S hs} (tr : Held g T) (named : T.1 (.name (j, c)) = some (more g (.name j c))) :
    ∀ y ∈ (lawWith (tower (own (V := Extra.Val)) (kept U w Q key g v)) (act (.prove j (more g (.name j c)) S hs)) (L, b, N, s, T, ())).support,
      ∃ T' d' t', y.2 = (proved L j (more g (.name j c)) S hs y.1, b, N, s, T', ()) ∧ T'.2 = T.2 ∧ Held g T' ∧ Leads T'.1 (j, c) (more g (.name j c)) d' t' ∧
        (y.1 = none → Checks.Stops (G := (J.accounting C).toChecks) (flat C S) t') ∧
        ∀ m, y.1 = some m → m = t' ∧ ¬ Checks.Stops (G := (J.accounting C).toChecks) (flat C S) m ∧ m.length = Checks.depth (G := (J.accounting C).toChecks) (flat C S) + 2 := by
  intro y hy
  rw [act, own, lawWith_call] at hy
  obtain ⟨w', hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  obtain ⟨a, ha, hw⟩ := mem_lawWith_seq.1 hw
  cases mem_lawWith_pure.1 hw
  obtain ⟨T', d', t', a₁, a₂, a₃, a₄, a₅, a₆⟩ := mem_talk (K := under (kept U w Q key g v) (logged (Y := J.Y))) (put := fun T => (b, N, s, T, ()))
    (fun T r d e => by rw [law_logged, kept_step, PMF.pure_map]) (flat C S) (j, c) _ _ _ [] T tr (.base named) (fun ⟨_, _, _, h, _⟩ => by simp at h) a ha
  refine ⟨T', d', t', ?_, a₂, a₃, a₄, a₅, fun m e => by simpa using a₆ m e⟩
  show (_, a.2) = _
  rw [a₁]; rfl
end Proving

end RobustTables.Passes.Onward
