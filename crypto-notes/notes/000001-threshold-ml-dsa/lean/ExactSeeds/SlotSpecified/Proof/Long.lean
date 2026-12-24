import ExactSeeds.SlotSpecified.Proof.LongUnder
import ExactSeeds.SlotBatch.Proof.Joined.Long
/-! # Long streams in the whole game on the engine as specified -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call)
open SeedEngine.Specified (Top setSolver)
open SeedEngine.Specified.Proof.JoinSets (starts)
open SeedEngine.Setup.Setting (Serves)
open SeedEngine.Keyed (Distinct)
open ExactSeeds.Joined.Specified.Proof.Labels (Other Own solver_other solver_own byLabels)
open Joined.Proof
open Joined.Proof.Long (distinct_or distinct_less)

namespace Long
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {H : Bytes → Out} {C : Finset G.H}
  {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type} {A : Attacker Z P RB}

theorem whole_starts {n : ℕ} (h : A.Calls (fun | .start .. => true | _ => false) n) (cap strong) :
    (whole H C cap strong A).Calls (Top.mark starts) n := by
  refine Prog.Calls.map (Nat.one_mul n ▸ Prog.Calls.serve (k := 1) (fun c s => ?_) h _)
  have host (x : S.Ask) (engine : (c : S.E.Call) → SeedEngine.Specified.Joint Z.top P B RB (Call.Ans S.E c))
      (he : ∀ c, (engine c).Calls (Top.mark starts) (Call.starts c).toNat) :=
    KeyCounts.calls_host (C := C) (u := fun | .inr (.start ..) => true | _ => false) (w := Call.starts)
      (by constructor <;> simp [Call.starts]) he (fun kid key x w => (quiet_idle kid key x w).mono (Nat.zero_le _)) (.inr x) s
  have run (c : S.E.Call) : (call (R := Above.Ans (Z := Z) (P := P) RB) (.inr (.run c))).Calls (Top.mark starts) (Call.starts c).toNat :=
    Prog.Calls.call _
  cases c <;> simp only [parties]
  case setup => exact (Prog.Calls.call_zero rfl _).map
  case admit => exact (Prog.Calls.call_zero rfl _).map
  case hash => exact (Prog.Calls.call_zero rfl _).map
  case draw i z => exact host (.draw i) _ fun c => by cases c <;> first | exact run _ | exact Prog.Calls.call_zero rfl _
  case start i x => exact host (.start i x) _ run
  case join i m y => exact host (.join i m y) _ run
  case round i m y => exact host (.round i m y) _ run
  case verdict i m y => exact host (.verdict i m y) _ run
  case clock i m u => refine .map ?_; cases (s.1.runs i)[m]?; exacts [trivial, Prog.Calls.call_zero rfl _]
  case under kid x =>
    refine .ite (Prog.Calls.map (Prog.Calls.map ?_)) trivial
    exact calls_store (w := fun _ => false) (calls_streamed fun _ _ h => h) fun hh hu => tenant_calls hh hu
      (fun y salt => WholeCounts.quiet_serve (fun c s => supplies_calls hh hu salt c s
        (fun _ _ => (Prog.Calls.none _ 0).of_le (by rintro (_ | _) h <;> cases h)) fun _ _ _ => rfl) _ _) (fun _ _ _ _ _ _ => rfl) x
theorem opening_calls {n : ℕ} (h : A.Calls (Act.asks fun | .start .. => true | _ => false) n) : A.Calls opening n :=
  h.of_le fun c k => by
    cases c <;> try cases k
    rename_i kid x
    cases x <;> try cases k
    rename_i y
    cases y <;> first | rfl | cases k

variable (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn) (opens : B → Option (P.Id × P.H × P.Terms)) (V : P.Simulator B RB)
/-- A solver asks for one label of key generation or of a batch for each start, and for one label of a run for each attempt. -/
theorem labels {s₀ s₁ size : ℕ} (h₀ : A.Calls (fun | .start .. => true | _ => false) s₀)
    (h₁ : A.Calls (Act.asks fun | .start .. => true | _ => false) s₁)
    (small : ∀ M x y, (S.J M).order x = some y → y.r.attempts.length ≤ size) (cap strong U) :
    let D := setSolver T S.X (filling Z.fill₀) F opens V {S.E.plus} (.inl U) (whole H C cap strong A)
    Distinct (fun z => Own z ∨ Other OfBatch z) (s₀ + s₁) D ∅ ∧ Distinct (Other OfRun) (size * s₁) D ∅ :=
  ⟨distinct_or (fun _ => id) (solver_own _ _ T F opens V _ U (whole_starts h₀ cap strong))
    (one_mul s₁ ▸ solver_other _ _ T F opens V _ U _ (sparse_batches U (opening_calls h₁) cap strong)) (by simp) (by simp) (by simp),
    solver_other _ _ T F opens V _ U _ (sparse_runs small U (opening_calls h₁) cap strong)⟩
theorem label_cases (z : P.Dg × Z.top.short.Label) : (Own z ∨ Other OfBatch z) ∨ Other OfRun z := by
  obtain ⟨m, u | ⟨a, kid, u | y⟩⟩ := z
  exacts [.inl (.inl ⟨u, rfl⟩), .inl (.inr ⟨a, _, rfl, kid, u, rfl⟩), .inr ⟨a, _, rfl, kid, y, rfl⟩]
end Long
open Long

theorem long : Long := by
  intro H Γ G S Z P T L B RB opens V C cap s₀ s₁ size strong A h₀ h₁ small n
  refine byLabels _ _ T opens V _ L _ n fun U => ?_
  have k := labels (H := H) (C := C) T L.fn opens V h₀ h₁ small cap strong U
  have e : n = s₀ + s₁ + size * s₁ := by simp only [n]; ring
  exact e ▸ distinct_or (fun z _ => label_cases z) k.1 k.2 (by simp) (by simp) (by simp)
end ExactSeeds.SlotBatch.Joined.Specified.Proof
