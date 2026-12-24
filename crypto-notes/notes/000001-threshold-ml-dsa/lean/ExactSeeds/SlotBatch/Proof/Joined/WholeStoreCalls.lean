import ExactSeeds.SlotBatch.Proof.Joined.WholeStoreNames
import ExactSeeds.SlotBatch.Proof.Joined.WholeCountsReads
/-! # The calls of the parties under a key -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole.Store
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SlotRuns.Engine (front)
open SlotRuns.Proof.Hop (quiet_bind)
open SeedEngine.Setting (Call)
open WholeCounts (isAct isAct_cases quiet_of_none)

variable {Γ : Profile} {G : Engine Γ}
/-- The holder whose step a call of the engine is. -/
def holderOf {E : SeedEngine.Setting} : E.Call → Option E.H
  | .draw j | .start j .. | .join j .. | .reply j .. | .aside j .. | .verdict j .. | .result j _ | .peek j .. => some j
  | _ => none

section Host
variable {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair} {streams : J.State → G.H → G.Streams}
theorem host_quiet {o : J.E.Call → Bool} {x : J.Calls} (hash : ∀ z, o (.hash z) = false)
    (fix : ∀ t u v, x = .inr (.fix t u v) → o (.fix t) = false)
    (step : ∀ y, x = .inr y → ∀ i ∈ y.party, ∀ c : J.E.Call, holderOf c = some (J.holder i) → o c = false) (st : J.State) :
    (host H C a s streams x st).Calls (onEngine o) 0 := by
  have wait {c : Prop} [Decidable c] {y : Option J.Book} {k : J.Book → J.Code (J.Answer × J.State)}
      (hk : ∀ B, (k B).Calls (onEngine o) 0) :
      (if c then y.elim (pure (.refused, st)) k else pure (.refused, st)).Calls (onEngine o) 0 :=
    .ite (by cases y; exacts [trivial, hk _]) trivial
  rcases x with (z | z) | x
  · exact (quiet_engine (hash z)).map
  · exact (quiet_oracle z).map
  have own {i} {c : J.E.Call} (hi : x.party = some i) (hc : holderOf c = some (J.holder i)) := quiet_engine (step x rfl i hi c hc)
  cases x <;> simp only [host]
  case fix => exact .ite (quiet_engine (fix _ _ _ rfl)).map trivial
  case draw i => exact quiet_bind (own rfl rfl) fun _ => by split <;> trivial
  case start i x =>
    cases J.request x _ _
    · trivial
    · refine quiet_bind (quiet_rules ..) fun _ => ?_
      split
      · exact quiet_bind (own rfl rfl) fun _ => by split <;> trivial
      · trivial
  case join i b y => exact wait fun B => quiet_bind (own rfl rfl) fun _ => by split; exacts [quiet_ends .., trivial]
  case round i b y => exact wait fun B => quiet_bind (own rfl rfl) fun _ => by split; exacts [quiet_ends .., trivial]
  case verdict i b y => exact wait fun B => quiet_bind (own rfl rfl) fun _ => quiet_bind (own rfl rfl) fun _ => quiet_ends ..
  case fail => exact wait fun B => quiet_ends ..
  case run i r =>
    cases Setup.own _ r
    · exact trivial
    · simp only [Option.elim]
      split_ifs
      exacts [quiet_acts .., trivial]
  case closeAttempt i x => cases item _ x; exacts [trivial, quiet_acts ..]
  case drop i k x => cases item _ x; exacts [trivial, quiet_acts ..]
  all_goals exact quiet_acts ..

variable {Q : Type} {R : Q → Type} {lift : (y : J.E.Call ⊕ G.Hash) → Prog Q R (Two (Call.Ans J.E) Engine.Hash.Ans y)}
  {pk : Online.Key} {key : G.H → G.Wires} {read : J.State → G.H → G.Sight → Prog Q R G.Streams}
theorem act_quiet {o : Q → Bool} (ho : ∀ z, (lift (.inr z)).Calls o 0) {y : J.Ask} (h : isAct (.inr y : J.Calls) = true) {st : J.State}
    (hr : ∀ i ∈ y.party, ∀ u, (read st i u).Calls o 0) : (hostOn lift H C pk key read (.inr y) st).Calls o 0 := by
  have act (i) (hi : y.party = some i) (z : G.Ask noRule) : (front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim)
      (fun z => lift (.inr z)) (fun z => pure (H z)) pk (sideOn lift H C pk key read st i) (.inr z)
      ((st.party i).mem, (st.party i).mind)).Calls o 0 :=
    (SlotRuns.Proof.Hop.calls_front (a := 0) (b := 0) (side := sideOn lift H C pk key read st i) (hash := fun z => pure (H z))
      (fun y => y.elim) ho (fun _ => trivial) (fun _ _ => quiet_of_none (quiet_rules ..) _) (fun _ _ _ _ => (hr i hi _).map)
      (fun _ _ _ _ _ => (hr i hi _).map) (fun _ _ _ _ _ => (hr i hi _).map) (fun _ _ _ _ _ => (hr i hi _).map) _ _).mono (by
      unfold SlotRuns.Proof.Hop.cost; split <;> simp)
  obtain ⟨i, r, e⟩ | ⟨i, n, y, e⟩ | ⟨i, n, e', y, e⟩ := isAct_cases h <;> cases e <;> simp only [hostOn]
  · cases Setup.own _ r
    · exact trivial
    · simp only [Option.elim]
      split_ifs
      exacts [(act i rfl _).map, trivial]
  all_goals exact (act i rfl _).map
end Host
end ExactSeeds.SlotBatch.Joined.Proof.Whole.Store
