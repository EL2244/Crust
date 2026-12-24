import Gyre.Keyed.Witness.Shares
/-! # All honest members take one step of the batch -/
noncomputable section
namespace Gyre.Keyed.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {π : Primitives} {enc : Text p π → Bytes} {z : Seeds p.N π} {g : (x : In p π) → x.Out}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- The members `L` stand at the transcript `U`, with process `base j` at place `n j`, and claims that meet `S`. -/
def Sh (L : List (Party p)) (n : Party p → ℕ) (base : Party p → Proc p π) (D : Finset (Party p)) (h : Party p → Option (Head p π))
    (U : List (Event p)) (S : Party p → List (Claim p π) → Prop) (s : State p π) : Prop :=
  ∀ j ∈ L, ∃ sd, s.procs[n j]? = some { base j with script := some ⟨D, h, U⟩, said := sd } ∧ S j sd
variable {L : List (Party p)} {n : Party p → ℕ} {base : Party p → Proc p π} {D : Finset (Party p)} {h : Party p → Option (Head p π)}
theorem group (nd : L.Nodup) (ni : ∀ i ∈ L, ∀ j ∈ L, n i = n j → i = j) {U U' : List (Event p)} {S : Party p → List (Claim p π) → Prop}
    (mv : Party p → Move p π) (sd' : Party p → List (Claim p π) → List (Claim p π)) (W : Party p → List (Party p × Label p π × Vec 5 Fq))
    (step : ∀ j ∈ L, ∀ s sd, s.procs[n j]? = some { base j with script := some ⟨D, h, U⟩, said := sd } → S j sd →
      Ends z g (fun r => r.2.procs = s.procs.set (n j) { base j with script := some ⟨D, h, U'⟩, said := sd' j sd } ∧
        r.2.disk = s.disk ++ W j) (drive enc Γ H E (mv j) s))
    {s : State p π} (hs : Sh L n base D h U S s) :
    Ends z g (fun s' => Sh L n base D h U' (fun j x => ∃ sd, S j sd ∧ x = sd' j sd) s' ∧ s'.disk = s.disk ++ L.flatMap W ∧
      ∀ m, (∀ j ∈ L, n j ≠ m) → s'.procs[m]? = s.procs[m]?) (run enc Γ H E (L.map mv) s) := by
  induction L generalizing s with
  | nil => exact ⟨fun _ h => (List.not_mem_nil h).elim, by simp, fun _ _ => rfl⟩
  | cons j L ih =>
    obtain ⟨sd, e, hS⟩ := hs j (.head _)
    refine ends_run_cons (Q := fun s₁ => s₁.procs = s.procs.set (n j) { base j with script := some ⟨D, h, U'⟩, said := sd' j sd } ∧
      s₁.disk = s.disk ++ W j) (step j (.head _) s sd e hS) fun s₁ ⟨e1, e2⟩ => ?_
    have lt := (List.getElem?_eq_some_iff.1 e).1
    have hs₁ : Sh L n base D h U S s₁ := fun i hi => by
      obtain ⟨sd, e', hS'⟩ := hs i (.tail _ hi)
      refine ⟨sd, ?_, hS'⟩
      rw [e1, List.getElem?_set_ne fun x => (List.nodup_cons.1 nd).1 (ni j (.head _) i (.tail _ hi) x ▸ hi)]; exact e'
    refine Path.imp (ih (List.nodup_cons.1 nd).2 (fun a ha b hb => ni a (.tail _ ha) b (.tail _ hb)) (fun i hi => step i (.tail _ hi)) hs₁)
      fun s' ⟨a1, a2, a3⟩ => ⟨fun i hi => ?_, by rw [a2, e2]; simp, fun m hm => ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · refine ⟨sd' i sd, ?_, sd, hS, rfl⟩
        rw [a3 _ fun k hk x => (List.nodup_cons.1 nd).1 (ni k (.tail _ hk) i (.head _) x ▸ hk), e1, List.getElem?_set_self lt]
      · exact a1 i hi
    · rw [a3 m fun k hk => hm k (.tail _ hk), e1, List.getElem?_set_ne (hm j (.head _))]
end Gyre.Keyed.Witness
