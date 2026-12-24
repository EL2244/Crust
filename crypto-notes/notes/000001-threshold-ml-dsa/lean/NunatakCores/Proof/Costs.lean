import NunatakCores.Proof.Fresh.Step
import MoulinCores.Proof.Many
/-! # The calls of the hash that the reductions make -/
noncomputable section
namespace NunatakCores
open Classical Function Common Common.KeyOnly
variable {p : Profile} (Q : ℕ) {A : Adversary p (Bytes × Sig)} {h m : ℕ}

theorem costs_served {σ α : Type} (hA : A.Calls h m) {H : (x : Bytes ⊕ Ask p) → σ → P (Two (fun _ => Out) Ask.Reply x × σ)}
    (h1 : ∀ x s, MoulinCores.Costs (fun _ => 1) (H (.inl x) s) 1) (h2 : ∀ x s, MoulinCores.Costs (fun _ => 1) (H (.inr x) s) 4) (s : σ)
    {f : (Bytes × Sig) × σ → P α} (hf : ∀ r, (f r).Calls (fun _ => true) 4) :
    MoulinCores.Costs (fun _ => 1) (A.serve H s >>= f) (h + 4 * m + 4) :=
  (MoulinCores.Costs.serve (by rintro (x | x) s; exacts [h1 x s, h2 x s]) (.two hA.1 hA.2 1 4) s).bind
    (fun r => .of_calls (hf r)) (by omega)
theorem costs_sim (settle : Public → Settle p) (k : Public) (x : Ask p) (s) :
    MoulinCores.Costs (fun _ => 1) (simHost (programmed Q settle) k (.inr x) s) 4 :=
  (MoulinCores.costs_host k.pk (.of_calls (sim_calls Q settle k x s.1).1) (sim_calls Q settle k x s.1).2 s.2).le (by omega)
theorem answer_calls (key : Key) (entry : ℕ → Entry p) (x : Ask p) (s : Seen p) (V : Vault p) :
    (answer key entry x s V).Calls (fun _ => true) 4 := by
  cases x with
  | key | showNonce | showBlock | spoil | release => trivial
  | settle => exact ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩
  | _ => exact fun _ => trivial

theorem costs : Costs := by
  intro p Q A h m hA
  refine ⟨fun k => MoulinCores.costs_iff.1 ?_, fun k a b => ⟨fun copies => MoulinCores.costs_iff.1 fun s _ => ?_,
    MoulinCores.costs_iff.1 fun s _ => ?_⟩⟩
  · exact costs_served hA (fun x s => (MoulinCores.costs_read _ _).map) (costs_sim Q simSettle k) _ fun _ => trivial
  · refine costs_served hA (fun x s => (MoulinCores.Costs.call le_rfl).map) (fun x s => ?_) _ fun r => ?_
    · exact .ite (MoulinCores.Costs.map (.of_calls (answer_calls ..))) trivial
    · exact (Prog.Calls.accepts (k := 1) (fun x => Prog.Calls.call_one x) 55 _ _ _).bind_le (fun _ => Prog.Calls.pure _ 0) le_rfl
  · refine costs_served hA (fun x s => (MoulinCores.costs_read _ _).map) (costs_sim Q _ _) _ fun r => ?_
    exact (Prog.Calls.accepts (k := 1) (fun x => calls_read _ x) 55 _ _ _).bind_le (fun _ => Prog.Calls.pure _ 0) le_rfl
end NunatakCores
