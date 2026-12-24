import ExactSeeds.Specified.Statement.Reduction
import ExactSeeds.Joined.Proof.KeysNear
import ExactSeeds.Joined.Proof.WholeBack
import ExactSeeds.Joined.Proof.WholeCells
import ExactSeeds.Joined.Proof.KeyCountsGuess
/-! # The two simulators of key generation, with the written sampler -/
noncomputable section
namespace ExactSeeds.Joined.Specified.Proof.By
open Classical Finset Function Common Suite
open Shares (Engine)
open SeedEngine.Setting (Call Hash frontBy sampler)
open Joined.Proof.Keys hiding layers layers_quiet layers_draw layers_result layers_start layers_unread
open Joined.Proof.Keys.Acts
open Joined.Proof.Keys.Ends (counted base_none ideal)
open Joined.Proof.Whole.Back (quiet_salt)
open Joined.Proof.Whole.Cells (Sim opening)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G}
/-- The two simulators on a call of the engine. -/
def layers (c : S.E.Call) (u : Upper S) : Prog (Joined.Proof.Keys.Ask S) (Joined.Proof.Keys.Told S) ((Call.Ans S.E c × S.E.Sim) × Prep.Key.Book S.E S.K.c S.K.g) :=
  middle (frontBy S.X S.π.matching (sampler S.K.tools) c u.1) u.2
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
theorem layers_draw (i) (u : Upper S) : layers (.draw i) u = (fun a => ((a, u.1), u.2)) <$> call (R := Joined.Proof.Keys.Told S) (.inl (.draw i)) := rfl
theorem layers_result (i n) (u : Upper S) :
    layers (.result i n) u = (fun a => ((a, u.1), u.2)) <$> call (R := Joined.Proof.Keys.Told S) (.inl (.result i n)) := rfl
theorem layers_start (i x p) (u : Upper S) :
    layers (.start i x p) u = call (R := Joined.Proof.Keys.Told S) (.inl (.start i x p)) >>= started i x u := Joined.Proof.Keys.layers_start i x p u
theorem layers_unread (c : S.E.Call) (u : Upper S) (h : ∀ i n, c ≠ .result i n) : (layers c u).Calls reads 0 := by
  have le {α : Type} {p : Prog (Joined.Proof.Keys.Ask S) (Joined.Proof.Keys.Told S) α} (hp : p.Calls loud 0) : p.Calls reads 0 :=
    hp.of_le fun x => by rcases x with x | x; cases x <;> simp [reads, loud]; simp [reads]
  by_cases h₁ : ∃ i, c = .draw i
  · obtain ⟨i, rfl⟩ := h₁; exact (Prog.Calls.call_zero rfl 0).map
  by_cases h₂ : ∃ i x p, c = .start i x p
  · obtain ⟨i, x, p, rfl⟩ := h₂
    rw [layers_start]
    exact Prog.Calls.bind_le (.call_zero rfl 0) (fun _ => le (started_quiet ..)) le_rfl
  exact le (layers_quiet c u (fun i e => h₁ ⟨i, e⟩) (fun i x p e => h₂ ⟨i, x, p, e⟩) h)

section Engine
variable (o : Option (Rho × Pair)) (k : ℕ)
/-- The two simulators over the ideal step, as a host for calls of the engine. -/
def simEngine (c : S.E.Call) (e : Upper S × Desk S × Tape S) : PMF (Call.Ans S.E c × Upper S × Desk S × Tape S) :=
  (lawWith (base o k) (layers c e.1) e.2).map fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)
theorem start_salt (i x p) (e : Upper S × Desk S × Tape S) : ∀ r ∈ (simEngine o k (.start i x p) e).support,
    (r.1 ≠ none → e.2.1.1.1.salt i ≠ none) ∧ ∀ j, r.2.2.1.1.1.salt j ≠ none → e.2.1.1.1.salt j ≠ none :=
  Joined.Proof.Whole.Back.start_salt o k i x p e
theorem engine_salt (c : S.E.Call) (e : Upper S × Desk S × Tape S) (j) : ∀ r ∈ (simEngine o k c e).support,
    r.2.2.1.1.1.salt j ≠ none → e.2.1.1.1.salt j ≠ none ∨ c = .draw j := by
  by_cases h : ∃ i n y z, c = .reply i n y z
  · obtain ⟨i, n, y, z, rfl⟩ := h
    intro r hr h
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    have q := quiet_salt o k (layers_quiet (.reply i n _ z) e.1 nofun nofun nofun) e.2 y hy
    exact .inl (by rwa [q] at h)
  · have : simEngine o k c e = Joined.Proof.Whole.Back.simEngine o k c e := by
      cases c <;> first | exact absurd ⟨_, _, _, _, rfl⟩ h | rfl
    rw [this]
    exact Joined.Proof.Whole.Back.engine_salt o k c e j
end Engine

theorem bench_sim (rho : Rho) (t : Vec 6 Fq) (k : ℕ) {σ : Type} {Q : Type} {R : Q → Type} (g : (x : Q) → σ → PMF (R x × σ))
    (c : S.E.Call) (e : Upper S × Desk S × Tape S) (o : σ) :
    lawWith g (sampled rho t k c ⟨e.1.1, e.1.2, (counted k e.2).1, e.2.2⟩) o =
      (simEngine (some (rho, standIn t)) k c e).map fun r => ((r.1, ⟨r.2.1.1, r.2.1.2, (counted k r.2.2).1, r.2.2.2⟩), o) := by
  have a := lawWith_abs (h := base (some (rho, standIn t)) k) (counted k) (Ends.base_plants rho t k) (layers c e.1) e.2
  have b := (Ends.lawWith_keeps g (Hash.law S.E) ((layers c e.1).serve (plants rho t k) (counted k e.2).1) e.2.2 o).trans
    (congrArg (PMF.map _) ((lawWith_serve _ _ _ _).trans (congrArg (PMF.map _) a.symm)))
  refine (lawWith_map _ _ _).trans ((congrArg (PMF.map _) b).trans ?_)
  simp only [simEngine, PMF.map_comp]
  rfl
theorem quiet_bench {rho : Rho} {t : Vec 6 Fq} {k : ℕ} {Q : Type} {R : Q → Type} (o : Q → Bool) (c : S.E.Call) (b : S.Bench) :
    (sampled (Q := Q) (R := R) rho t k c b).Calls o 0 := by
  refine .map ((Prog.Calls.serve (o := Sum.isLeft) (k := 1) (m := 0) (fun x T => ?_)
    (Joined.Proof.KeyCounts.quiet_via (fun z => Prog.Calls.call_zero rfl _) _) _).mono le_rfl)
  rcases x with x | z
  · exact (Prog.Calls.call_one x).map
  · simp only [keeps]
    split
    exacts [trivial, (Prog.Calls.sample _ _).map]

def engine (c : S.E.Call) (e : Sim S) : PMF (Call.Ans S.E c × Sim S) := (simEngine none 0 c e.1).map fun r => (r.1, r.2, e.2)
theorem world_answer (c : S.E.Call) (u : Upper S) (d : Prep.Key.State S.E × Tape S) :
    (S.π.world S.X).answer c (u.1, u.2, d) =
      (lawWith (ideal S).answer (layers c u) d).map fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2) := by
  refine Eq.trans ?_ ((congrArg (PMF.map _) (lawWith_serve _ _ _ _)).trans (PMF.map_comp _ _ _)).symm
  refine congrArg (PMF.map _) (congrArg (lawWith · _ _) (?_ : (Prep.Key.simulated S.π.link S.K.reading S.K.expandA
    S.π.matching S.X).answer = _))
  funext x u
  rcases x with x | x <;> rfl
/-- The ideal step under both simulators is this host. -/
theorem ideal_eq (A : Prog S.E.Call (Call.Ans S.E) Prop) :
    (S.π.world S.X).law A True = mean (lawWith engine A (opening S)) fun r => ind r.1 := by
  let see (e : Sim S) : (S.π.world S.X).σ := (e.1.1.1, e.1.1.2, e.1.2.1.1, e.1.2.2)
  have s : (S.π.world S.X).start = .pure (see (opening S)) :=
    (congrArg _ ((congrArg _ (PMF.pure_map _ _)).trans (PMF.pure_map _ _))).trans (PMF.pure_map _ _)
  have b := lawWith_abs (h := engine) (h' := (S.π.world S.X).answer) see (fun c e => by
    have a := lawWith_abs (h := base none 0) (fun d : Desk S × Tape S => (d.1.1, d.2)) (base_none 0) (layers c e.1.1) e.1.2
    refine Eq.symm ((world_answer c e.1.1 (e.1.2.1.1, e.1.2.2)).trans ((congrArg (PMF.map _) a.symm).trans
      ((PMF.map_comp _ _ _).trans ?_)))
    simp only [engine, simEngine, PMF.map_comp]
    rfl) A (opening S)
  refine (Env.law_true _ _).trans ?_
  rw [show _ = _ from s, mean_pure]
  exact (congrArg (mean · _) b.symm).trans (mean_map _ _ _)
end ExactSeeds.Joined.Specified.Proof.By
