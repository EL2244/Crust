import Rime.Estimates.Proof.Costs.Plan
import Rime.Estimates.Proof.ShownShape
open Common.Hop
noncomputable section
namespace Rime.Estimates.Costs
open Classical Function Shared.Games Common Rime.Estimates.Shown
variable {ρ : Row} {W : World ρ.n}
def kept (e : Keep ρ W) : ℕ := if e.held.isSome then 8 else 0
def owing (s : Above ρ W) : ℕ := (if s.hints = none then 1 else 0) + load kept s.links
theorem rank_le {ι Λ : Type} {rank : Λ → ℕ} {f : ι → Λ} (h : Few rank f) (i : ι) : rank (f i) ≤ load rank f := by
  rw [load, finsum_eq_sum_of_support_subset _ (s := insert i h.toFinset) fun j e => by
    rw [Finset.coe_insert]; exact .inr (h.mem_toFinset.2 e)]
  exact Finset.single_le_sum (f := fun j => rank (f j)) (fun _ _ => Nat.zero_le _) (Finset.mem_insert_self ..)
theorem set_le {ι Λ : Type} [DecidableEq ι] {rank : Λ → ℕ} {f : ι → Λ} (h : Few rank f) (i : ι) (v : Λ) :
    Few rank (update f i v) ∧ load rank (update f i v) + rank (f i) = load rank f + rank v :=
  ⟨by convert few_update h i v, by convert load_update h i v⟩
theorem after_le (i l free) (x : Rest.Masked.Req ρ W) (r n e) : kept (after x r n e) ≤ kept e + signed (.request i l free x) (r, n) := by
  obtain ⟨S, _ | h⟩ := e <;> cases x <;> cases r <;> simp [after, kept, signed]
theorem reply_spends (kap u want) (e : Keep ρ W) (m : ℕ) :
    Law.Spends (fun _ => true) (reply kap u want e) (kept e + m) fun y r => kept y.2 + m ≤ r := by
  have c := calls_reply kap u want e
  obtain ⟨_ | S, _ | ⟨u', z⟩⟩ := e
  iterate 3 exact le_rfl
  simp only [reply] at c ⊢
  split_ifs at c ⊢
  · show Law.Spends _ _ (8 + m) _
    exact Pass.spends_up (spends_of c (leaves_map (P := fun y => kept y.2 = 0) _ fun _ => rfl)) (Nat.le_add_right 8 m)
      fun _ _ _ v w => by omega
  · exact le_rfl
end Rime.Estimates.Costs
