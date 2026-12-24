import ExactSeeds.Proof.KeysCalls
import ExactSeeds.Robust.Statement.Simulator
/-! # The online forger starts one attempt for each attempt of a batch that goes on

The host of the parties counts the attempts of batches that go on, and refuses a batch that would pass the cap. Only this step
starts attempts of the online game. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Function Common
open Protocol (Sim)
open ExactSeeds.Proof.ManyKeys (Costs Quiet leaves_any leaves_then leaves_fold calls_then calls_each calls_fold calls_budget quiet_sim)
namespace ManyKeys

section Host
variable {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {o : Q → Bool} {Γ : Profile} {ρ : Rule} {C : Finset (Fin Γ.N)}
  {cap : ℕ} {up : (y : Q₀) → Prog Q R (R₀ y)} {hash : Bytes → Prog Q R Out} {pk : Online.Key} {val : Values Q R Γ.N ρ τ}
theorem calls_challenges (hh : ∀ x, (hash x).Calls o 0) (r : Request Γ) (v : List Reply) :
    (challenges hash pk r v).Calls o 0 := by
  unfold challenges
  split
  · exact calls_then (.digest hh _ _) fun _ => (calls_each fun _ => .challengeOf hh _ _).map
  · trivial
theorem costs_settle (hv : Quiet o val) (r : Request Γ) (st : State Γ τ) {c : ℕ} (h : st.count = c) :
    Costs o 0 (fun s => s.count = c) (settle Γ ρ val r st) := by
  refine ⟨calls_fold (k := 0) (fun s a => ?_) _ _, leaves_fold (fun s a hs => ?_) _ h⟩
  · exact .ite (calls_then (hv.settle _ _ _) fun _ => trivial) trivial
  · split
    · exact leaves_then _ fun _ => hs
    · exact hs
/-- Each answer pays its marked calls from the attempts that may still go on. -/
theorem costs_host (hup : ∀ y, (up y).Calls o 0) (hh : ∀ x, (hash x).Calls o 0) (hv : Quiet o val) (x) (st : State Γ τ) :
    ∃ k ≤ cap - st.count, Costs o k (fun r => k + (cap - r.2.count) ≤ cap - st.count) (host Γ ρ C cap up hash pk val x st) := by
  have same {x} (h : Costs o 0 (fun r => r.2.count = st.count) (host Γ ρ C cap up hash pk val x st)) :
      ∃ k ≤ cap - st.count, Costs o k (fun r => k + (cap - r.2.count) ≤ cap - st.count)
        (host Γ ρ C cap up hash pk val x st) := ⟨0, Nat.zero_le _, h.mono fun r e => by simp [e]⟩
  rcases x with y | a
  · exact same (.map ⟨hup y, leaves_any _ fun _ => rfl⟩)
  cases a
  case go b z named =>
    unfold host; dsimp only
    split
    · split
      · rename_i B _ h
        have := h.2.2.2.1
        exact ⟨B.req.attempts.length, by omega, .bind (hv.go ..) fun _ => .pure (by dsimp only; omega)⟩
      · exact ⟨0, Nat.zero_le _, .pure (by simp)⟩
    · exact ⟨0, Nat.zero_le _, .pure (by simp)⟩
  all_goals
    refine same ?_
    unfold host; dsimp only
    repeat' first
      | exact Costs.pure rfl
      | exact Costs.map (costs_settle hv _ _ rfl)
      | refine Costs.ite ?_ ?_
      | refine Costs.bind (calls_challenges hh _ _) fun _ => ?_
      | refine Costs.bind (hv.spoil ..) fun _ => ?_
      | refine Costs.bind (hv.shift ..) fun _ => ?_
      | refine Costs.bind (hv.mark ..) fun _ => ?_
      | refine Costs.bind (hv.low ..) fun _ => ?_
      | refine Costs.bind (hv.release ..) fun _ => ?_
      | split
end Host

end ManyKeys
open ManyKeys

/-- The online forger starts one attempt for each attempt of a batch that goes on. -/
theorem bounded : Bounded := fun W Γ ρ C cap B pk => by
  have up (y : W.Q) : (call (R := Two W.R Online.Ask.Reply) (Sum.inl y)).Calls
      (Sum.elim (fun _ => false) Online.Ask.isAttempt) 0 := .call_zero rfl _
  refine (calls_budget (fun st : State Γ (Sim ρ) => cap - st.count) (costs_host up (fun x => ?_)
    (quiet_sim W _ ρ _)) (B pk) _).map
  exact Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) up (.none _ 0)
end ExactSeeds.Robust.Proof
