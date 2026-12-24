import ExactSeeds.SlotBatch.Proof.Joined.KeysPlan
import Common.Tools.Calls
/-! # Many keys: tools on runs that avoid some calls, and the calls of the two simulators -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Keys
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Hash user frontBy sampler acts simulator)

section Tools
variable {Q σ τ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {o : Q → Bool}
theorem inv_quiet {Inv : σ → Prop} (hh : ∀ x s, o x = false → Inv s → ∀ r ∈ (h x s).support, Inv r.2) {p : Prog Q R α}
    (hp : p.Calls o 0) {s : σ} (hs : Inv s) : ∀ r ∈ (lawWith h p s).support, Inv r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) hs r hb
  | ask x k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have e : o x = false := by have := hp.1; cases ox : o x <;> simp_all
    exact ih y.1 (by simpa using hp.2 y.1) (hh x s e hs y hy) r hb
theorem coupled_quiet {Rel : σ → τ → Prop} {Bad : σ → Prop}
    (steps : ∀ x s t, o x = false → Rel s t → ¬ Bad s →
      Coupled (fun r r' => Bad r.2 ∨ (r.1 = r'.1 ∧ Rel r.2 r'.2)) 1 0 (h x s) (h' x t))
    (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2) {p : Prog Q R α} (hp : p.Calls o 0) {s : σ} {t : τ} (hs : Rel s t) :
    Coupled (fun r r' => Bad r.2 ∨ (r.1 = r'.1 ∧ Rel r.2 r'.2)) 1 0 (lawWith h p s) (lawWith h' p t) := by
  have bad (p : Prog Q R α) (s : σ) (b : Bad s) (q : PMF (α × τ)) :
      Coupled (fun r r' => Bad r.2 ∨ (r.1 = r'.1 ∧ Rel r.2 r'.2)) 1 0 (lawWith h p s) q :=
    coupled_of_left q fun a ha _ => .inl (lawWith_inv stays p b a ha)
  induction p generalizing s t with
  | ret a => exact .pure (.inr ⟨rfl, hs⟩)
  | draw l k ih =>
    have := (Coupled.refl l).bind (f := fun a => lawWith h (k a) s) (f' := fun a => lawWith h' (k a) t)
      fun a b e => by subst e; exact ih a (hp a) hs
    rwa [one_mul, add_zero] at this
  | ask x k ih =>
    have e : o x = false := by have := hp.1; cases ox : o x <;> simp_all
    by_cases b : Bad s
    · exact bad _ s b _
    · have := (steps x s t e hs b).bind (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2)
        fun r r' e => e.elim (bad _ _ · _) fun e => e.1 ▸ ih r.1 (by simpa using hp.2 r.1) e.2
      rwa [one_mul, add_zero] at this
/-- A coupling may read the support on the left. -/
theorem coupled_support {β : Type} {Rel : α → β → Prop} {P : α → Prop} {p : PMF α} {p' : PMF β} (c : Coupled Rel 1 0 p p')
    (hP : ∀ a ∈ p.support, P a) : Coupled (fun a b => P a ∧ Rel a b) 1 0 p p' := fun F F' h1 hF => by
  rw [mean_congr p (g' := fun a => if P a then F a else 0) fun a ha => (if_pos (hP a ha)).symm]
  exact c _ F' (fun a => by split; exacts [h1 a, zero_le_one]) fun a b r => by split; exacts [hF a b ⟨‹_›, r⟩, zero_le]
/-- An invariant with the set of values that calls and answers have shown. -/
theorem few_inv {β : Type} {f : (c : Q) → R c → Option β} {m : ℕ} {Inv : Finset β → σ → Prop}
    (hh : ∀ x s N, Inv N s → ∀ r ∈ (h x s).support, Inv (N ∪ (f x r.1).toFinset) r.2) {p : Prog Q R α} {N : Finset β}
    (hp : SeedEngine.Setting.Few f m p N) {s : σ} (hs : Inv N s) : ∀ r ∈ (lawWith h p s).support, ∃ N, #N ≤ m ∧ Inv N r.2 := by
  induction p generalizing s N with
  | ret a => intro r hr; exact ⟨N, hp, by rwa [mem_lawWith_pure.1 hr]⟩
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) hs r hb
  | ask x k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih y.1 (hp y.1) (hh x s N hs y hy) r hb
end Tools

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G}
/-- The calls of honest parties that draw a salt, take an input or read a result. -/
def loud : Ask S → Bool
  | .inl (.draw _) | .inl (.start ..) | .inl (.result ..) => true
  | _ => false
def loudBoth : S.E.Both → Bool
  | .inl (.draw _) | .inl (.start ..) | .inl (.result ..) => true
  | _ => false
/-- The simulator of key generation below a program. -/
def middle {α : Type} (p : Prog S.E.Both (SeedEngine.Setting.Both.Ans S.E) α) (b : Prep.Key.Book S.E S.K.c S.K.g) :
    Prog (Ask S) (Told S) (α × Prep.Key.Book S.E S.K.c S.K.g) :=
  p.serve (fun
    | .inl c, pages => (·, pages) <$> call (R := Told S) (.inl c)
    | .inr c, pages => (Prep.Key.simulator S.π.link S.π.matching c pages).via fun y => call (R := Told S) (.inr y)) b
theorem layers_eq (c : S.E.Call) (u : Upper S) : 
    layers c u = middle (frontBy S.X S.π.matching (sampler S.K.tools) c u.1) u.2 := rfl
theorem middle_quiet {α : Type} {p : Prog S.E.Both (SeedEngine.Setting.Both.Ans S.E) α} (hp : p.Calls loudBoth 0) (b) :
    (middle p b).Calls loud 0 := by
  refine Prog.Calls.serve (k := 1) (m := 0) (fun x s => ?_) hp b
  rcases x with x | x
  · exact ((Prog.Calls.call _).mono (by cases x <;> simp [loud, loudBoth])).map
  · exact (Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun y => .call_zero rfl _) (Prog.Calls.none _ _)).mono (by simp)
theorem acts_quiet {α : Type} (p : S.E.Acts α) : (acts p).Calls loudBoth 0 :=
  Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun _ => .call_zero rfl _) (Prog.Calls.none _ _)
theorem layers_quiet (c : S.E.Call) (u : Upper S) (h₁ : ∀ i, c ≠ .draw i) (h₂ : ∀ i x p, c ≠ .start i x p)
    (h₃ : ∀ i n, c ≠ .result i n) : (layers c u).Calls loud 0 := by
  refine middle_quiet ?_ _
  cases c with
  | draw i => exact absurd rfl (h₁ i)
  | start i x p => exact absurd rfl (h₂ i x p)
  | result i n => exact absurd rfl (h₃ i n)
  | hash | store | peek => exact (Prog.Calls.call_zero rfl _).map
  | fix | aside | verdict => exact acts_quiet _
  | join | reply => exact Prog.Calls.bind_le (.call_zero rfl 0) (fun _ => acts_quiet _) le_rfl
theorem layers_draw (i) (u : Upper S) : layers (.draw i) u = (fun a => ((a, u.1), u.2)) <$> call (R := Told S) (.inl (.draw i)) := rfl
theorem layers_result (i n) (u : Upper S) :
    layers (.result i n) u = (fun a => ((a, u.1), u.2)) <$> call (R := Told S) (.inl (.result i n)) := rfl
/-- What follows the call of the party at a start. -/
def started (i : S.E.H) (x : S.E.Name) (u : Upper S) : Option (S.E.Dg × ℕ) →
    Prog (Ask S) (Told S) ((Option (S.E.Dg × (S.E.H → S.E.Mac)) × S.E.Sim) × Prep.Key.Book S.E S.K.c S.K.g)
  | none => pure ((none, u.1), u.2)
  | some (rid, n) => (fun o => ((some (rid, o.1.1), o.1.2), o.2)) <$> middle (acts (simulator S.X S.π.matching (.started i n x rid) u.1)) u.2
theorem layers_start (i x p) (u : Upper S) :
    layers (.start i x p) u = call (R := Told S) (.inl (.start i x p)) >>= started i x u := by
  refine congrArg (Prog.ask _) (funext fun a => ?_)
  rcases a with _ | ⟨rid, n⟩
  · rfl
  · exact serve_map _ _ _ _
theorem started_quiet (i x) (u : Upper S) (a) : (started i x u a).Calls loud 0 := by
  rcases a with _ | ⟨rid, n⟩
  exacts [trivial, (middle_quiet (acts_quiet _) _).map]

/-- A call of the engine over a host `g` for the calls below the simulators. -/
theorem under_upper {γ : Type} (g : (c : Low S) → γ → PMF (Low.Ans S c × γ)) (c : S.E.Call) (u : Upper S) (z : γ) :
    under g upper (.inl c) (u, z) =
      (lawWith (fun x => g (.inl x)) (layers c u) z).map fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2) := by
  simp only [under, upper, lawWith_map, lawWith_via, lawWith_call, PMF.map_comp]
  rfl
theorem under_upper_key {γ : Type} (g : (c : Low S) → γ → PMF (Low.Ans S c × γ)) (y : Under S) (u : Upper S) (z : γ) :
    under g upper (.inr y) (u, z) = (g (.inr y) z).map fun r => (r.1, u, r.2) := by
  simp only [under, upper, lawWith_map, lawWith_call, PMF.map_comp]
  rfl
end ExactSeeds.SlotBatch.Joined.Proof.Keys
