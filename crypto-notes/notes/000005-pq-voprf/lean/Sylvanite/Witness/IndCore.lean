import Sylvanite.Witness.IndHolder
import Sylvanite.Witness.IndClaims
import Sylvanite.Witness.ClientGames
/-!
Broken OPRFs are far from `Ind.core`, whatever simulates their clients: a request that shows its input, a request that shows how
the key was loaded (the clients agree on the key and do not blind alike) and a verdict that depends on the input. Outputs
that carry a mark of the response are far from the exact core, for every simulator whose values are those of a function.
-/
open ENNReal
namespace Sylvanite.Ind.Broken
open Final Final.Model Final.Scheme Holder.Runs
variable {Q : Type} {R : Q → Type} {M : Model Q R} {α : Type}

abbrev ask (q : Cli (List Bytes)) : Env M Unit (q.Ans Unit) := call (RG := Cli.Ans Unit) q

/-- Two programs that the scheme tells apart and the core does not. -/
theorem apart {S : Scheme Q R Unit} {lim} {P : Bool → Env M Unit Bool} {ideal : Bool → ℝ≥0∞} {ε}
    (real : ∀ b, S.withClients lim (P b) = PMF.pure b) (same : ideal false = ideal true)
    (h : ∀ b, gap (S.withClients lim (P b) true) (ideal b) ≤ ε) : 1 ≤ 2 * ε := by
  have a := h false; have b := h true
  rw [real] at a b
  rw [same] at a
  simp only [gap, sup_le_iff, PMF.pure_apply] at a b
  simp at a b
  calc (1 : ℝ≥0∞) ≤ ε + ideal true := b.1
    _ ≤ ε + ε := by gcongr
    _ = 2 * ε := (two_mul ε).symm

/-! ### The request shows the input -/

noncomputable def shows (Q : Type) (R : Q → Type) : Scheme Q R Unit :=
  { toy Q R false with blind := fun _ _ xs => pure ((), some (xs.flatten, some xs)) }

def bit (b : Bool) : Bytes := [if b then 1 else 0]

def look (b : Bool) : Env M Unit Bool := do
  let _ ← ask (.load (.full [] (some [])))
  (decide <| ·.2 = some [1]) <$> ask (.start 0 [] [bit b])

theorem shows_real (lim b) : (shows Q R).withClients lim (look (M := M) b) = PMF.pure b := by
  cases b <;> simp [withClients, look, Scheme.clients, shows, toy, bit]

theorem look_core {D} : overCore (D := D) (look (M := M) false) = overCore (look true) := by
  simp [overCore, look, eager, bit]; rfl

/-! ### The request shows how the key was loaded -/

noncomputable def kinds (Q : Type) (R : Q → Type) : Scheme Q R Unit :=
  { toy Q R false with
    CK := Bytes × Bool
    validate := fun _ r => pure ((), r.map (·, false))
    stored := fun _ r => pure ((), some (r, true))
    cref := Prod.fst
    blind := fun k _ xs => pure ((), some (bit k.2, some xs)) }

/-- Loads one key in both forms and, if the references agree, blinds under one of them. -/
def both (b : Bool) : Env M Unit Bool := do
  let r ← ask (.load (.full [] (some [])))
  let r' ← ask (.load (.short [] []))
  if r.2 = r'.2 then (decide <| ·.2 = some [1]) <$> ask (.start b.toNat [] [[]]) else pure false

theorem kinds_real (lim b) : (kinds Q R).withClients lim (both (M := M) b) = PMF.pure b := by
  cases b <;> simp [withClients, both, Scheme.clients, kinds, toy, bit]

theorem both_core {D} : overCore (D := D) (both (M := M) false) = overCore (both true) := by
  simp only [overCore, both, eager, wrap_bind, wrap_call, map_bind, bind_map_left]
  congr 1; funext r; congr 1; funext r'
  split_ifs with e
  · simp [eager, e]; rfl
  · rfl

/-! ### The verdict depends on the input -/

noncomputable def picky (Q : Type) (R : Q → Type) : Scheme Q R Unit :=
  { toy Q R false with finalize := fun st r => pure (((), st.filter (· = [r])), none) }

def probe (b : Bool) : Env M Unit Bool := do
  let _ ← ask (.load (.full [] (some [])))
  let _ ← ask (.start 0 [] [bit b])
  (·.2.isSome) <$> ask (.finish 0 [1])

theorem picky_real (b) : (picky Q R).withClients 1 (probe (M := M) b) = PMF.pure b := by
  cases b <;> simp [withClients, probe, Scheme.clients, picky, toy, bit]

/-- Equal outcomes from every state of the model. -/
def Alike (c d : M.Prog α) : Prop := ∀ t, (c.run M.step t).map Prod.fst = (d.run M.step t).map Prod.fst

theorem Alike.bind {β} (c : M.Prog α) {f g : α → M.Prog β} (h : ∀ a, Alike (f a) (g a)) : Alike (c >>= f) (c >>= g) :=
  fun t => by simp only [Comp.run_bind, PMF.map_bind, h _ _]

theorem Alike.const {β γ} (c : M.Prog β) (d : M.Prog γ) (a : α) : Alike ((fun _ => a) <$> c) ((fun _ => a) <$> d) := fun t => by
  simp only [Comp.run_map, PMF.map_comp, Function.comp_def]
  exact (PMF.map_const ..).trans (PMF.map_const ..).symm

theorem Alike.run {c d : M.Prog α} (h : Alike c d) : M.run c = M.run d := by simp only [run_def, h _]

theorem probe_core {S : Scheme Q R Unit} (X : S.ClientSim) (e lim) :
    withCore X e lim (overCore (probe (M := M) false)) = withCore X e lim (overCore (probe (M := M) true)) := by
  simp only [withCore, overCore, probe, eager, wrap_bind, wrap_call, wrap_map, map_bind, bind_map_left, serve_bind,
    serve_call, serve_map, Functor.map_map]
  refine Alike.run (.bind _ fun _ => .bind _ fun _ => .bind _ fun ⟨⟨l, o⟩, s⟩ => ?_)
  cases o
  · exact fun _ => rfl
  · simp only [Option.elim, serve_map, Functor.map_map]
    exact .const _ _ true

/-! ### Outputs carry a mark of the response -/

/-- Two sessions on one input get different responses; both are accepted and the outputs differ. -/
def mark : Env M Unit Bool := do
  let _ ← ask (.load (.full [] (some [])))
  let _ ← ask (.start 0 [] [[5]])
  let _ ← ask (.start 0 [] [[5]])
  let y ← ask (.finish 0 [1])
  (fun y' => decide (y.2 = some [[1, 5]] ∧ y'.2 = some [[2, 5]])) <$> ask (.finish 1 [2])

theorem loose_real : (toy Q R true).withClients 1 (mark (M := M)) = PMF.pure true := by
  simp [withClients, mark, Scheme.clients, toy]

section
variable (X : (toy Q R true).ClientSim)

/-- The outputs that the exact core gives for the input `[5]`. -/
def outputs (o : Option (List X.Dev)) : Comp Q R (Option (List Bytes)) :=
  o.elim (pure none) fun ds => some <$> (ds.take 1).mapM fun d => (·.getD []) <$> X.fn ([] : Bytes) d [] [5]

noncomputable def marked : Comp Q R Bool := do
  let s : Blinded (toy Q R true).CK X.St := { keys := [([], ([] : Bytes))] }
  let (_, s) ← core X true 1 (.start (some []) [] [1]) s
  let (_, s) ← core X true 1 (.start (some []) [] [1]) s
  let (o, s) ← core X true 1 (.finish 0 [1]) s
  let y ← outputs X o.2
  let (o', _) ← core X true 1 (.finish 1 [2]) s
  (fun y' => decide (y = some [[1, 5]] ∧ y' = some [[2, 5]])) <$> outputs X o'.2

theorem keys_bind {β} (q : Core X.Dev) (hq : ∀ l, q ≠ .load l) (s) {f g : _ → M.Prog β}
    (h : ∀ o : q.Ans Unit × Blinded (toy Q R true).CK X.St, o.2.keys = s.keys → f o = g o) :
    hon (core X true 1 q s) >>= f = hon (core X true 1 q s) >>= g := by
  rcases q with l | _ | _ | _
  · exact (hq l rfl).elim
  all_goals
    simp only [core]
    repeat' split
    all_goals first
      | exact h _ rfl
      | (simp only [hon_map, bind_map_left]; exact congrArg _ (funext fun _ => h _ rfl))

theorem mark_core : withCore X true 1 (overCore (mark (M := M))) = M.run (hon (marked X)) := by
  have key : ∀ (o : List Unit × Option (List X.Dev)) (s : Blinded (toy Q R true).CK X.St) {σ} (u : σ), s.keys = [([], ([] : Bytes))] →
      serve (M := M) (core X true 1) (o.2.elim (pure ((o.1, none), u)) fun ds => (fun ys => ((o.1, some ys), u)) <$>
      (List.zip [[5]] ds).mapM fun xd => call (RG := Core.Ans Unit) (.value [] [] xd.2 xd.1)) s =
      (fun y => (((o.1, y), u), s)) <$> hon (outputs X o.2) := by
    rintro ⟨l, _ | _ | ⟨d, ds⟩⟩ s σ u e
    · rfl
    · rfl
    · simp only [Option.elim, outputs, List.zip_cons_cons, List.zip_nil_left, List.mapM_cons, List.mapM_nil, List.take_succ_cons,
        List.take_zero, map_bind, serve_bind, serve_call, core, e, hon_bind, bind_map_left, pure_bind, map_pure]
      exact (congrArg (· >>= _) (hon_map ..)).trans (bind_map_left ..)
  simp only [withCore, overCore, mark, marked, eager, wrap_bind, wrap_call, wrap_map, map_bind, bind_map_left, serve_bind,
    serve_call, serve_map, Functor.map_map, hon_bind, hon_map, bind_assoc]
  refine congrArg _ ((pure_bind _ _).trans (keys_bind X _ (fun _ h => by cases h) _ fun a ha => keys_bind X _ (fun _ h => by cases h) _ fun b hb =>
    keys_bind X _ (fun _ h => by cases h) _ fun c hc => ?_))
  have e : c.2.keys = _ := hc.trans (hb.trans ha)
  erw [key c.1 c.2 _ e, bind_map_left]
  refine congrArg _ (funext fun y => keys_bind X _ (fun _ h => by cases h) _ fun d hd => ?_)
  erw [key d.1 d.2 _ (hd.trans e), Functor.map_map]

theorem finish_one {H j r s o} (h : May H (core X true 1 (.finish j r) s) o) : ∀ ds ∈ o.1.2, ∀ d ∈ ds, d = X.one := by
  simp only [May, core, if_true] at h
  repeat' split at h
  all_goals first
    | (cases (PMF.mem_support_pure_iff ..).1 h; nofun)
    | (rw [Comp.eval_map, PMF.mem_support_map_iff] at h; obtain ⟨_, -, rfl⟩ := h; simp)

theorem outputs_one {H o v y} (g : Gives H (X.fn ([] : Bytes) X.one [] [5]) v) (h : ∀ ds ∈ o, ∀ d ∈ ds, d = X.one) {a}
    (m : May H (outputs X o) y) (e : y = some [a]) : a = v.getD [] := by
  subst e
  rcases o with _ | _ | ⟨d, ds⟩
  · cases (PMF.mem_support_pure_iff ..).1 m
  · cases (PMF.mem_support_pure_iff ..).1 m
  · obtain rfl := h _ rfl d (by simp)
    have g : (X.fn ([] : Bytes) X.one [] [5]).eval H = _ := g
    have : ∃ i, ¬ (X.fn ([] : Bytes) X.one [] [5]).eval H i = 0 ∧ a = i.getD [] := by
      simpa [May, outputs, Comp.eval_bind, Comp.eval_map, PMF.pure_map, Comp.eval] using m
    obtain ⟨i, n, rfl⟩ := this
    rw [g, PMF.pure_apply] at n
    rw [by_contra fun e : ¬ i = v => n (if_neg e)]

theorem marked_never {H} (hX : ∀ ck t x, ∃ y, Gives H (X.fn ck X.one t x) y) : true ∉ ((marked X).eval H).support := by
  obtain ⟨v, g⟩ := hX ([] : Bytes) [] [5]
  simp only [marked, Comp.eval_bind, Comp.eval_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  rintro ⟨_, -, _, -, o, ho, y, hy, o', ho', y', hy', e⟩
  have e := of_decide_eq_true e
  have := (outputs_one X g (finish_one X ho) hy e.1).trans (outputs_one X g (finish_one X ho') hy' e.2).symm
  simp at this
end

/-! ### None of them has the bounds of `Blinding` -/

variable {M : Model Bytes (Bridge.RB Bytes Block)} {work : Count → ℕ} {ε slack v tries}

/-- The clauses `blind` and `exact` of `Blinding`, with the worlds and counts of `IndRom` and `IndQrom`. -/
def Near (M : Model Bytes (Bridge.RB Bytes Block)) (S : Scheme Bytes (Bridge.RB Bytes Block) Unit) (X : S.ClientSim) (work : Count → ℕ) (ε : ℕ → Count → ℕ → ℝ≥0∞)
    (slack : ℕ → ℝ≥0∞) : Prop := ∀ lim (P : Env M Unit Bool) n N T, AtClients P n → work n ≤ T →
  gap (S.withClients lim P true) (withCore X false lim (overCore P) true) ≤ ε n.start n T + ε 0 n T + slack N
def NearExact (M : Model Bytes (Bridge.RB Bytes Block)) (S : Scheme Bytes (Bridge.RB Bytes Block) Unit) (X : S.ClientSim) (work : Count → ℕ) (ε : ℕ → Count → ℕ → ℝ≥0∞)
    (slack : ℕ → ℝ≥0∞) (tries : ℕ → ℕ → ℝ≥0∞) : Prop := ∀ (R : ℕ) (P : Env M Unit Bool) n N T, AtClients P n → work n + R ≤ T →
  gap (S.withClients R P true) (withCore X true R (overCore P) true) ≤ tries R T + ε n.start n T + ε 0 n T + slack N

section
variable {S : Scheme Bytes (Bridge.RB Bytes Block) Unit} {X : S.ClientSim} {good}
  (h : Blinding X (S.play good M) (fun e lim B => withCore X e lim B true) (fun A a _ => AtClients A a) work ε slack v tries)
include h
theorem near_of : Near M S X work ε slack := h.blind
theorem nearExact_of (hv : v) : NearExact M S X work ε slack tries := h.exact hv
end

/-- At most `n` calls, and no hash. -/
def Steps {G RG} (A : M.Adv G RG α) (n : ℕ) : Prop := ∀ u c, A.Cost (Sum.elim u fun _ => c) (n * c)

theorem Steps.bind {G RG n} (q : G) {f : RG q → M.Adv G RG α} (h : ∀ a, Steps (f a) n) : Steps (call q >>= f) (n + 1) :=
  fun u c => by
    rw [add_mul, one_mul, add_comm]
    exact Comp.Cost.query (R := SumR (SumR M.RE _) RG) (w := Sum.elim u fun _ => c) (.inr q) _ _ fun a => h a u c
theorem Steps.map {G RG} (q : G) (f : RG q → α) : Steps (f <$> call q : M.Adv G RG α) 1 :=
  Steps.bind q (n := 0) fun _ _ _ => .pure ..
theorem Steps.mono {G RG n m} {A : M.Adv G RG α} (h : Steps A n) (l : n ≤ m) : Steps A m :=
  fun u c => (h u c).mono (Nat.mul_le_mul_right c l)

/-- `h` hashes, `n` calls each of load, start and finish, and no server call. -/
abbrev few (h n : ℕ) : Count := ⟨h, 0, 0, 0, 0, 0, 0, 0, n, n, n⟩

theorem within {Leak} {A : Env M Leak α} {h n} (a : Model.Hashes A h) (c : Calls A (fun _ => 1) n) : AtClients A (few h n) := by
  refine ⟨a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 7 exact Calls.zero A
  all_goals exact c.mono_weight fun q => by cases q <;> simp [Cli.shape, Cli.wLoad, Cli.wStart, Cli.wFinish]

theorem Steps.within {A : Env M Unit α} {n} (h : Steps A n) : AtClients A (few 0 n) :=
  Broken.within (h _ 0) ((h (fun _ => 0) 1).mono (by simp))

theorem steps (b) : Steps (look (M := M) b) 5 ∧ Steps (both (M := M) b) 5 ∧ Steps (probe (M := M) b) 5 ∧ Steps (mark (M := M)) 5 := by
  refine ⟨.mono (.bind _ fun _ => .map _ _) (by omega), .mono (.bind _ fun _ => .bind (n := 1) _ fun _ => ?_) (by omega),
    .mono (.bind _ fun _ => .bind _ fun _ => .map _ _) (by omega),
    .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .map _ _⟩
  split
  exacts [.map _ _, fun _ _ => .pure ..]

variable {T} (hT : work (few 0 5) + 1 ≤ T)
include hT

theorem shows_fails {X} (h : Near M (shows _ _) X work ε slack) : 1 ≤ 2 * (ε 5 (few 0 5) T + ε 0 (few 0 5) T + slack 0) :=
  apart (shows_real ⊤) (by rw [look_core]) fun b => h ⊤ _ _ 0 T (steps b).1.within (by omega)

theorem kinds_fails {X} (h : Near M (kinds _ _) X work ε slack) : 1 ≤ 2 * (ε 5 (few 0 5) T + ε 0 (few 0 5) T + slack 0) :=
  apart (kinds_real ⊤) (by rw [both_core]) fun b => h ⊤ _ _ 0 T (steps b).2.1.within (by omega)

theorem picky_fails {X} (h : Near M (picky _ _) X work ε slack) : 1 ≤ 2 * (ε 5 (few 0 5) T + ε 0 (few 0 5) T + slack 0) :=
  apart picky_real (by rw [probe_core]) fun b => h 1 _ _ 0 T (steps b).2.2.1.within (by omega)

/-- For every simulator whose value on an input is determined by the hash function, as `Blinding.laws` requires. -/
theorem loose_fails {X ok} (hM : M.Pointwise ok) (hX : ∀ H ck t x, ∃ y, Gives H (X.fn ck X.one t x) y)
    (h : NearExact M (toy _ _ true) X work ε slack tries) :
    1 ≤ tries 1 T + ε 5 (few 0 5) T + ε 0 (few 0 5) T + slack 0 := by
  refine le_trans ?_ (h 1 mark _ 0 T (steps true).2.2.2.within hT)
  have z := (PMF.apply_eq_zero_iff ..).2 (hM.lifts.zero fun H _ => marked_never X (hX H))
  change _ ≤ gap ((toy _ _ true).withClients 1 mark true) (withCore X true 1 (overCore mark) true)
  rw [loose_real, mark_core, z]
  simp [gap]

end Sylvanite.Ind.Broken
