import KeyMoves.Proof.LeadFrames
import KeyMoves.Proof.RowsRare
import KeyMoves.Proof.Ends
import KeyMoves.Statement.Progress

/-! # Rounds after a course: the chance of a failure, and acts that spare the good places -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
open scoped ENNReal
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t : Pos T → Val T} {st : State T} {tr : List (State T)} {X Y α β : Type}
  {K : Com T} {G : Finset ℕ} {q : ℕ}

theorem keyed_calm (x : Act T) (z) : keyed (calm D C K G) x z = if ∃ j ∈ G, x.stops = some (K.owner j) then pure (none, z) else keyed (real D C) x z := by
  cases x
  case erase | lose | dropSetup => simp only [keyed_eq, calm, Act.stops, Option.some.injEq]; split <;> rfl
  all_goals exact (if_neg (by simp [Act.stops])).symm
/-- Acts that spare the good places extend the course, and keep what each such step keeps. -/
theorem calm_keeps {P : State T → Prop} (keep : ∀ k s tr x s', Trace D C k (s :: tr) → Did D C k s x s' → (∀ j ∈ G, Spares (K.owner j) none x) → P s → P s')
    {B : Environment T X} {b} (h : TraceOn D C k t (st :: tr)) (hP : P st) (e : Leads (On t) (B.serve (keyed (calm D C K G)) (st, k)) b) :
    (∃ tr', st :: tr <:+ b.2.1 :: tr' ∧ TraceOn D C b.2.2 t (b.2.1 :: tr')) ∧ P b.2.1 := by
  refine leads_serve (P := fun z : State T × (ℕ → T.V) => (∃ tr', st :: tr <:+ z.1 :: tr' ∧ TraceOn D C z.2 t (z.1 :: tr')) ∧ P z.1) ?_
    ⟨⟨tr, List.suffix_rfl, h⟩, hP⟩ e
  rintro x ⟨s, k⟩ r ⟨⟨tr', a, h⟩, hP⟩ e
  rw [keyed_calm] at e
  split at e
  · cases e; exact ⟨⟨tr', a, h⟩, hP⟩
  rename_i free
  rcases leads_keyed e with ⟨rfl, -⟩ | ⟨o, -, -, ag, e⟩
  · exact ⟨⟨tr', a, h⟩, hP⟩
  have h' := h.rekey ag
  replace e := (plain_step ..).leads_on.1 e
  exact ⟨⟨s :: tr', a.trans (List.suffix_cons _ _), .step h' e⟩,
    keep _ _ _ _ _ h'.trace (.of_val e) (fun j hj => ⟨fun c => free ⟨j, hj, c⟩, nofun⟩) hP⟩
theorem calm_serve (hH : Injective D.H) {B : Environment T X} {b} (h : TraceOn D C k t (st :: tr))
    (e : Leads (On t) (B.serve (keyed (calm D C K G)) (st, k)) b) :
    (∃ tr', st :: tr <:+ b.2.1 :: tr' ∧ TraceOn D C b.2.2 t (b.2.1 :: tr')) ∧ ∀ j ∈ G, Kept (K.owner j) none st b.2.1 :=
  calm_keeps (P := fun s => ∀ j ∈ G, Kept (K.owner j) none st s) (fun _ _ _ _ _ h d a b j hj => (b j hj).trans (d.kept hH h (a j hj))) h (fun _ _ => .refl) e
/-- An attempt of an act that hands in no key extends the course. -/
theorem TraceOn.attempt (h : TraceOn D C k t (st :: tr)) (x : Act T) {s} (e : Leads (On t) (attempt st (KeyMoves.step D C k x st)) s) :
    TraceOn D C k t (s :: st :: tr) ∧ ((val t (KeyMoves.step D C k x st) = none ∧ s = st) ∨ ∃ o, val t (KeyMoves.step D C k x st) = some (o, s)) := by
  rw [KeyMoves.attempt, leads_map] at e
  obtain ⟨r, e, rfl⟩ := e
  replace e := (plain_step ..).leads_on.1 e
  rcases r with _ | ⟨o, s⟩
  · exact ⟨.stay h, .inl ⟨e, rfl⟩⟩
  · exact ⟨.step h e, .inr ⟨o, e⟩⟩

/-- The table agrees with the entries that were drawn. -/
def Extends (t : Pos T → Val T) (S : Pos T → Option (Val T)) : Prop := ∀ z v, S z = some v → t z = v
theorem Extends.drawn {S : Pos T → Option (Val T)} {i : DecidableEq (Pos T)} {z v} (h : Extends t (@update _ _ i S z (some v))) (e : S z = none) :
    Extends t S ∧ t z = v :=
  ⟨fun y w a => h y w ((update_of_ne (by rintro rfl; cases e.symm.trans a) ..).trans a), h z v (update_self ..)⟩
/-- An event after a program that each path ties to an event of the program is no more likely. -/
theorem lazy_then {p : Tab T α} {f : α → Tab T β} {W : β → Prop} {B : α → Prop} {S : Pos T → Option (Val T)}
    (h : ∀ t a b, Extends t S → Leads (On t) p a → Leads (On t) (f a) b → W b → B a) :
    mean (lazy (fun _ => unif (Val T)) (p.bind f) S) (fun b => ind (W b)) ≤ mean (lazy (fun _ => unif (Val T)) p S) fun a => ind (B a) := by
  have none (p : Tab T β) (S : Pos T → Option (Val T)) (h : ∀ t b, Extends t S → Leads (On t) p b → ¬ W b) :
      mean (lazy (fun _ => unif (Val T)) p S) (fun b => ind (W b)) = 0 := by
    induction p generalizing S with
    | ret b => simp [lazy, ind, h (fun z => (S z).getD 0) b (fun z v e => by simp [e]) rfl]
    | draw l g ih => simp only [lazy, mean_bind, fun y => ih y S fun t b e a => h t b e ⟨y, a⟩, mean_const]
    | ask z g ih =>
      rw [lazy]
      cases e : S z with
      | some v => exact ih v S fun t b c a => h t b c ⟨v, c z v e, a⟩
      | none =>
        simp only [mean_bind]
        refine Eq.trans (congrArg _ (funext fun v => ih v _ fun t b c a => ?_)) (mean_const ..)
        exact h t b (c.drawn e).1 ⟨v, (c.drawn e).2, a⟩
  induction p generalizing S with
  | ret a =>
    by_cases c : B a
    · simpa [lazy, ind, c] using mean_le_one _ fun b => ind_le_one (W b)
    · exact (none _ S fun t b e l w => c (h t a b e rfl l w)).le.trans zero_le
  | draw l g ih => simp only [Prog.bind, lazy, mean_bind]; exact mean_mono _ fun y _ => ih y fun t a b e l => h t a b e ⟨y, l⟩
  | ask z g ih =>
    simp only [Prog.bind]
    rw [lazy, lazy]
    cases e : S z with
    | some v => exact ih v fun t a b c l => h t a b c ⟨v, c z v e, l⟩
    | none => simp only [mean_bind]; exact mean_mono _ fun v _ => ih v fun t a b c l => h t a b (c.drawn e).1 ⟨v, (c.drawn e).2, l⟩

theorem thenRounds_le (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {A : Environment T X} (hA : Law.Calls Act.opensCoin A q) (pick : X → Com T × Finset ℕ × Y)
    (B : X → Environment T X) (rounds : List (Com T × Finset ℕ × Y → X → State T → Tab T (State T)))
    (g : (Com T × Finset ℕ × Y) × State T × State T × (ℕ → T.V) → Tab T β) (W : β → Prop)
    (h : ∀ t x st k tr z b, TraceOn D C k t (st :: tr) → RunsTrue D (st :: tr) → Leads (On t) (rounds.foldlM (fun z round => do
      (B z.1).serve (keyed (calm D C (pick x).1 (pick x).2.1)) (← round (pick x) z.1 z.2.1, z.2.2)) (x, st, k)) z → Leads (On t) (g (pick x, st, z.2)) b → ¬ W b) :
    chance (onTable (thenRounds D C A pick B rounds >>= g)) W ≤ q * 128 ^ 2 * e₁ := by
  let f (r : X × State T × (ℕ → T.V)) : Tab T β := rounds.foldlM (fun z round => do
    (B z.1).serve (keyed (calm D C (pick r.1).1 (pick r.1).2.1)) (← round (pick r.1) z.1 z.2.1, z.2.2)) r >>= fun z => g (pick r.1, r.2.1, z.2)
  obtain ⟨A', nd, calls, le⟩ := fix_draws_then (keyed (real D C)) ({}, 0) f W A
  have same : thenRounds D C A pick B rounds >>= g = A.serve (keyed (real D C)) ({}, 0) >>= f := by simp only [thenRounds, bind_assoc, pure_bind, f]
  rw [onTable, same]
  refine le.trans ?_
  have hG : NoDraw (course D C A') := serve_noDraw real_keyed_hosts nd _ _
  obtain ⟨I, hI⟩ := exists_cover hG
  refine le_trans ?_ (runs_rare hD hC nd (calls _ _ hA) hI)
  rw [← lazy_eager hG hI, serve_noting A' _ [], bind_map_left, chance_eq_mean, chance_eq_mean]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => ind_le_one _)) (lazy_then fun t a b _ e e' w good => ?_)
  obtain ⟨xs, -, keys, -, all⟩ := course_val ((leads_on hG).1 e)
  obtain ⟨z, e', e''⟩ := (leads_bind ..).1 e'
  have := states_on D C (keysAfter D C t xs) t xs
  rw [← all, ← keys] at this
  exact h t a.1 _ _ _ z b this good e' e'' w

end KeyMoves
