import SeedEngine.Keyed.Proof.LaidFill
import SeedEngine.Keyed.Proof.Streams
import SeedEngine.Proof.PagesCalls
/-! The run with keys, pages and own lists: from keys to streams, and the run on fixed streams. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
open SeedEngine.Proof.Pages (engine_calls advance_calls send_calls)
variable {G : Setting} [G.Chosen] {X : G.Profile} {K : G.Keying} {S : Finset G.Sets} {α : Type} {fill : G.Fill} {Y : G.Paging}

/-! ## From keys to streams -/

theorem openedFilled_cases (F : K.Fn) (c : KCall K) (s : G.Real × Option K.Named) :
    openedFilled X S F fill c s = opened X S F c s ∨ ∃ i n e e' y, c = .run (.reply i n e y) ∧
      openedFilled X S F fill (.run (.reply i n e y)) s = opened X S F (.run (.reply i n e' y)) s := by
  rcases c with c | k | ⟨a, x⟩
  · cases c <;> first | exact .inl rfl | exact .inr ⟨_, _, _, _, _, rfl, rfl⟩
  all_goals exact .inl rfl

omit [G.Chosen] in
theorem pages_answer {β : Type} (g : K.Streams) (p : K.Solving β) :
    (p.via (throughPages Y)).via (answering g) = (p.via (answering g)).via Y.expand := by
  rw [via_via, via_via]
  congr 1
  funext c
  rcases c with z | l
  · simp only [throughPages, answering, via_via, via_call]
    exact via_self _
  · rfl

theorem exposedLaid_congr (F : K.Fn) {g g' : K.Streams} (e : ∀ l, K.keyOf l ∈ hiddenKeys S → g l = g' l) (A : K.Reader Y α) :
    (exposedLaid X S F fill A).via (answering g) = (exposedLaid X S F fill A).via (answering g') := by
  simp only [exposedLaid, via_map, via_serve]
  congr 2
  funext c s
  rcases c with c | r
  · simp only [openedLaid, pages_answer]
    rcases openedFilled_cases (X := X) (S := S) (fill := fill) F c s with k | ⟨i, n, a, a', y, rfl, k⟩ <;> rw [k, opened_congr F e]
  · rfl

theorem laid_mixed (F : K.Fn) (T : Finset G.KeyName) (A : K.Reader Y α) :
    laid X S F fill T A = Y.oracle.law (mixed F K.keyOf T (exposedLaid X S F fill A)) := by
  rw [(mixed_eager F K.keyOf T (exposedLaid X S F fill A)).env_law]
  simp only [Env.law_sample_seq, laid]
  refine congr (congrArg PMF.bind (unif_irrel _ _ _ _)) (funext fun k => congrArg _ (funext fun r => ?_))
  refine congrArg (fun g => Y.oracle.law ((exposedLaid X S F fill A).via (answering g))) (funext fun l => ?_)
  split_ifs <;> rfl

theorem laid_all (F : K.Fn) (A : K.Reader Y α) : laid X S F fill (hiddenKeys S) A =
    (unif K.Streams).bind fun g => Y.oracle.law ((exposedLaid X S F fill A).via (answering g)) := by
  have e (k : K.Keys) (r : K.Streams) : (exposedLaid X S F fill A).via
      (answering fun l => if K.keyOf l ∈ hiddenKeys S then r l else F (k (K.keyOf l)) l) =
        (exposedLaid X S F fill A).via (answering r) := exposedLaid_congr F (fun l h => if_pos h) A
  simp only [laid, e, PMF.bind_const]

theorem laid_terms (F : K.Fn) {T : Finset G.KeyName} (hT : T ⊆ hiddenKeys S) (A : K.Reader Y Prop) :
    (laid X S F fill T A True).toReal - (laid X S F fill (hiddenKeys S) A True).toReal = termsLaid X S F fill T A := by
  rw [laid_mixed, laid_mixed]
  refine (eachKey _ _ _ _ _ _ Y.oracle F K.keyOf T (hiddenKeys S) (exposedLaid X S F fill A) hT).trans ?_
  exact sum_congr (by ext; simp only [mem_sdiff]) fun _ _ => rfl

/-! ## The run on fixed streams as code on calls of the engine -/

/-- The tables that a call names for the keys k. -/
def namedBy (S : Finset G.Sets) (F : K.Fn) (g : K.Streams) (k : K.Named) (P : G.Program) : G.Table :=
  Answers.table fun u => K.read P u (if u.key ∈ hiddenKeys S then g (.inl u) else k.at F (.inl u))

variable (X fill) in
/-- The parties in query form, answered from the tables that were named, or from t₀. -/
def tabled (t₀ : G.Program → G.Table) : (c : G.Call) → G.Real × Option (G.Program → G.Table) →
    Prog G.Hash (Hash.Ans G) (Call.Ans G c × G.Real × Option (G.Program → G.Table))
  | .fix k, s => pure ((), { s.1 with known := some fun _ => s.1.hid }, some (s.2.getD k))
  | .reply i n e y, s => (fun o => (o.1, o.2, s.2)) <$>
      (asks X (.reply i n (s.1.completed fill i n e) y) s.1).via (give fun P => entries (s.2.getD t₀ P))
  | c, s => (fun o => (o.1, o.2, s.2)) <$> (asks X c s.1).via (give fun P => entries (s.2.getD t₀ P))

theorem tabled_step (F : K.Fn) (g : K.Streams) (c : KCall K) (s : G.Real × Option K.Named) :
    (fun r => (r.1, r.2.1, r.2.2.map (namedBy S F g))) <$> (openedFilled X S F fill c s).via (answering g) =
      (dress S F g c).serve (tabled X fill (namedBy S F g (Classical.arbitrary _))) (s.1, s.2.map (namedBy S F g)) := by
  have r (k : K.Named) : (fun c => (route S F k c).via (answering g)) = give fun P => entries (namedBy S F g k P) := by
    funext c
    rcases c with z | ⟨j, P, u⟩
    · rfl
    · simp only [route, give, namedBy, entries_table, via_map]
      split_ifs <;> rfl
  obtain ⟨s, ko⟩ := s
  have e : (ko.map (namedBy S F g)).getD (namedBy S F g (Classical.arbitrary _)) = namedBy S F g (ko.getD (Classical.arbitrary _)) := by
    cases ko <;> rfl
  rcases c with c | k | ⟨a, x⟩
  · cases c with
    | fix t => rfl
    | _ => simp only [openedFilled, opened, dress, serve_call, tabled, via_map, via_via, r, e, Functor.map_map]
  · cases ko <;> rfl
  · simp only [openedFilled, opened, dress]
    split_ifs <;> rfl

theorem asks_first (t : G.Program → G.Answers) (c : G.Call) (s : G.Real) :
    ((asks X c s).via (give t)).Calls Hash.expands c.active.toNat := by
  let o : G.Ask → Bool := Sum.elim Hash.expands fun _ => false
  have only {β : Type} {p : Prog G.Hash (Hash.Ans G) β} {n : ℕ} (h : p.Calls Hash.expands n) : (hashOnly p).Calls o n :=
    calls_via_one (fun z => .call (Sum.inl z)) h
  have rd (j P p) : (reading (G := G) j P p).Calls o 0 := reading_zero fun _ _ _ => rfl
  refine calls_via_one (o := o) (fun c => by rcases c with z | y; exacts [.call z, trivial]) ?_
  have onto (u : G.Table) := only (engine_calls X c (s.on u))
  have here := only (engine_calls X c s)
  cases c with
  | start i x priv =>
    simp only [asks]
    refine Prog.Calls.bind (b := 0) here fun o => ?_
    split
    · exact Prog.Calls.bind (a := 0) (b := 0) (rd ..) fun _ => trivial
    · trivial
  | reply i n e entry =>
    simp only [asks]
    split
    · refine .ite (.bind (b := 0) (only (advance_calls (fun _ => .call _) ..)) fun a => ?_) trivial
      cases a
      exacts [trivial, .bind (a := 0) (b := 0) (rd ..) fun _ => .bind (a := 0) (b := 0) (only (send_calls ..)) fun _ => trivial]
    · trivial
  | join i n y entry =>
    simp only [asks]
    split
    exacts [((rd ..).bind onto).mono (by simp), trivial]
  | verdict i n y =>
    simp only [asks]
    split
    exacts [((rd ..).bind onto).mono (by simp), trivial]
  | peek i n late =>
    simp only [asks]
    split
    exacts [((rd ..).bind onto).mono (by simp), trivial]
  | _ => simp only [asks]; exact here

theorem tabled_calls (t₀ : G.Program → G.Table) (c : G.Call) (s) : (tabled X fill t₀ c s).Calls Hash.expands c.active.toNat := by
  cases c with
  | fix k => trivial
  | reply i n e y => exact .map (asks_first _ (.reply ..) _)
  | _ => exact .map (asks_first ..)

theorem tabled_hash (t₀ : G.Program → G.Table) (z : G.Hash) (s) : tabled X fill t₀ (.hash z) s = (·, s) <$> call z := rfl

theorem plain_tabled (F : K.Fn) (g : K.Streams) (B : K.Holder α) :
    runOn X S F g (desked X fill B) = (direct (PMF.pure (.first (Classical.arbitrary _), none))
      (tabled X fill (namedBy S F g (Classical.arbitrary _)))).law (B.via (dress S F g)) := by
  have key := serve_abs (fun s : G.Real × Option K.Named => (s.1, s.2.map (namedBy S F g)))
    (h := fun c s => (openedFilled X S F fill c s).via (answering g))
    (h' := fun c s => (dress S F g c).serve (tabled X fill (namedBy S F g (Classical.arbitrary _))) s)
    (tabled_step F g) B (.first (Classical.arbitrary _), none)
  rw [runOn, ← filled_eq, via_map, via_serve, direct, PMF.pure_bind]
  refine Eq.trans ?_ (Env.law_serve ..)
  rw [serve_via]
  have key' := congrArg (Prod.fst <$> ·) key
  simp only [Functor.map_map] at key'
  exact congrArg _ key'

theorem paged_tabled (F : K.Fn) (g : K.Streams) (A : K.Reader Y α) :
    Y.oracle.law ((exposedLaid X S F fill A).via (answering g)) = (Y.world (PMF.pure (.first (Classical.arbitrary _), none))
      (tabled X fill (namedBy S F g (Classical.arbitrary _)))).law (A.via (dressPaged S F g)) := by
  have key := serve_abs (fun s : G.Real × Option K.Named => (s.1, s.2.map (namedBy S F g)))
    (h := fun c s => (openedLaid X S F fill c s).via (answering g))
    (h' := fun c s => (dressPaged S F g c).serve (Y.host (tabled X fill (namedBy S F g (Classical.arbitrary _)))) s)
    (fun c s => by
      rcases c with c | r
      · simp only [openedLaid, dressPaged, pages_answer, serve_via, serve_call, Paging.host]
        rw [← via_serve, ← tabled_step, via_map]
      · rfl) A (.first (Classical.arbitrary _), none)
  rw [exposedLaid, via_map, via_serve, Paging.world, PMF.pure_bind]
  refine Eq.trans ?_ (Env.law_serve ..)
  rw [serve_via]
  have key' := congrArg (Prod.fst <$> ·) key
  simp only [Functor.map_map] at key'
  exact congrArg _ key'

end SeedEngine.Keyed.Proof
