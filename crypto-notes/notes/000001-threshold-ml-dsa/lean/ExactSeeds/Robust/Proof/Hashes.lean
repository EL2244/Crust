import ExactSeeds.Proof.RulesHashes
import ExactSeeds.Robust.Proof.KeysCalls
import ExactSeeds.Robust.Proof.Requests
/-! # The oracle calls of the reduction to the online game -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Function Common ManyKeys Requests
open Protocol (Sim)
open ExactSeeds.Proof.ManyKeys (Costs Quiet leaves_any leaves_mono)
open ExactSeeds.Proof.Votes (calls_paid calls_via costs_up sim_quiet sim_go)
namespace Votes

section Host
variable {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {o : Q → Bool} {Γ : Profile} {ρ : Rule} {C : Finset (Fin Γ.N)}
  {cap k : ℕ} {up : (y : Q₀) → Prog Q R (R₀ y)} {hash : Bytes → Prog Q R Out} {pk : Online.Key} {val : Values Q R Γ.N ρ τ}
/-- All runs are on requests with at most `k` attempts. -/
abbrev Short (k : ℕ) (party : Fin Γ.N → Local Γ) : Prop := All (fun r => r.attempts.length ≤ k) party
theorem calls_hashes (hh : ∀ x, (hash x).Calls o 1) (r : Request Γ) (v : List Reply) (l : r.attempts.length ≤ k) :
    (challenges hash pk r v).Calls o (2 + 2 * k) := by
  unfold challenges
  split
  · exact Prog.Calls.bind_le (.digest hh _ _) (fun _ => (Prog.Calls.each fun _ => .challengeOf hh _ _).map) (by omega)
  · trivial
theorem settle_short (hv : Quiet o val) (r : Request Γ) (st : State Γ τ) (h : Short k st.party) :
    Costs o 0 (fun s => Short k s.party) (settle Γ ρ val r st) :=
  ⟨(costs_settle hv r st rfl).1, leaves_mono (leaves_settle val r st) fun _ ⟨_, _, _, e⟩ => e ▸ h⟩
/-- Each ask costs at most `2 + 2k` hash values, if the values make no marked call. -/
theorem costs_ask (hh : ∀ x, (hash x).Calls o 1) (hv : Quiet o val) (go : ∀ b r z n x, (val.go b r z n x).Calls o 0)
    (x : Ask Γ ρ) (st : State Γ τ) (e : long k x = false) (h : Short k st.party) :
    Costs o (2 + 2 * k) (fun r => Short k r.2.party) (host Γ ρ C cap up hash pk val (.inr x) st) := by
  cases x
  case look r v a named =>
    unfold host; dsimp only
    refine .ite (.bind (calls_hashes hh _ _ (by simpa [long] using e)) fun _ => ?_) (.pure h)
    repeat' first
      | exact Costs.pure h
      | refine Costs.ite ?_ ?_
      | refine Costs.bind (hv.shift ..) fun _ => ?_
      | refine Costs.bind (hv.mark ..) fun _ => ?_
      | split
  case reply i n x =>
    unfold host; dsimp only
    split
    · rename_i r v hx
      have this (e) : Short k _ := all_reply h i hx e x
      refine .ite (.pure h) (.bind (calls_hashes hh _ _ (h i _ (List.mem_of_getElem? hx))) fun _ => .ite ?_ (.pure h))
      repeat' first
        | exact Costs.pure (this _)
        | refine Costs.bind (hv.low ..) fun _ => ?_
        | refine Costs.bind (hv.release ..) fun _ => ?_
        | split
    · exact .pure h
  case start i r =>
    unfold host; dsimp only
    have : Short k _ := all_start h i (r := r) (by simpa [long] using e)
    exact .ite (.ite (costs_up (.map (settle_short hv _ _ this)) (Nat.zero_le _)) (.pure this)) (.pure h)
  case closeRun i n =>
    unfold host; dsimp only
    split
    · rename_i hx
      exact .ite (.pure (all_close h i hx)) (.pure h)
    · exact .pure h
  case restart i => exact .pure (all_restart h i)
  all_goals
    refine costs_up (m := 0) ?_ (Nat.zero_le _)
    unfold host; dsimp only
    repeat' first
      | exact Costs.pure h
      | exact Costs.pure (all_update h _ (h _))
      | refine Costs.ite ?_ ?_
      | refine Costs.bind (hv.spoil ..) fun _ => ?_
      | refine Costs.bind (go ..) fun _ => ?_
      | split
end Host

end Votes
open Votes

/-- The reduction to the online game adds at most `2 + 2k` oracle calls for each ask. -/
theorem hashes : Hashes := fun W Γ ρ C cap h n k B pk hh hB => by
  refine (Prog.Calls.mono (calls_paid (a := 1) (I := fun st : State Γ (Sim ρ) => Short k st.party)
    (fun y s i => .map ⟨.call_one _, leaves_any _ fun _ => i⟩) (fun x s => costs_ask (fun x => ?_) (sim_quiet ..) (sim_go _ _ _ _) x s)
    hB fun _ _ h => by simp [State.start] at h) (by rw [Nat.one_mul, Nat.mul_comm])).map
  exact calls_via (fun _ => .call_one _) (hh x)
end ExactSeeds.Robust.Proof
