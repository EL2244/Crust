import Twins.SignedBranchFull
import Twins.ToyJoins
/-! splice_signed_full has an instance: a toy with n uniform handles shown at set-up. -/
open Classical
noncomputable section
namespace LazyTwins.JoinToy
open Sys
variable {K : Type} [Field K] [Fintype K] {n : ℕ}
def suH (s : (_root_.Fin n → K × K) × K) : P (T K) ((Pub K × (_root_.Fin n → K × K)) × K) := (su s.2).bind fun o => .ret ((o.1, s.1), o.2)
omit [Fintype K] in
theorem suH_ends {s : (_root_.Fin n → K × K) × K} {r D} (x : Ends (suH s) [] r D) : D.length ≤ 3 ∧ ∃ o, r = some o ∧ o.1.2 = s.1 := by
  rcases x with _ | _ | ⟨_, x⟩ | ⟨_, x⟩ <;> rcases x with _ | _ | ⟨_, x⟩ | ⟨_, x⟩ <;> rcases x with _ | _ | ⟨_, x⟩ | ⟨_, x⟩ <;>
    cases x <;> simp
/-- all premises are met; the splice: an accepted root is a handle and was not signed -/
def closed_splice_handles {Γ : Type} {q : ℕ} (A : Pub K × (_root_.Fin n → K × K) → Game (T K).C (K × K) K K Γ) (hq : ∀ b, (A b).Calls [] q)
    (bl : Γ → List (Node (T K))) :=
  splice_signed_full (T := T K) (n := n) (Q := q + 3) (Q' := q + 3) (κ := (q + 3 : ℕ) * (3 * (q + 3 : ℕ) + 7) / Fintype.card K) suH (fun b => S b.1) (fun b => V0 b.1) (fun b => (S b.1).Ev) (by positivity)
    (fun _ => (twin_of sound rare (kap_le (q + 3))).toX) dv (fun b => avoids b.1) (fun b => Z b.1) (fun _ => plants) A
    (fun s o D x r E y D' z _ => List.countP_le_length.trans (z.length_le.trans (((play_ends _ y).2 (hq _) (by simp)).trans
      (by have := (suH_ends x).1; omega)))) (fun _ => app_none) bl
    (fun b x _ => ∃ u ∈ bl x.1, u.root ∉ x.2.map (·.1) ∧ ∃ i, u.root = (b.2 i).1) (S 0) (rare (b := 0)).dg (·.2)
    (fun s o D x => by obtain ⟨-, _, e, y⟩ := suH_ends x; cases e; exact y)
    (fun s r E x => List.countP_le_length.trans (by
      rcases x.of_bind with y | ⟨o, D, y, z⟩
      · have := (suH_ends y).1; omega
      · have := (suH_ends y).1; have := (play_ends _ z).2 (hq _) (by simp); omega))
    fun b B x l _ _ _ ⟨⟨_, g⟩, e⟩ _ ⟨u, m, k, i, j⟩ => by
      obtain ⟨r, r1, r2⟩ := g u m
      rcases e r r1 with a | a
      · obtain ⟨v, v1, v2⟩ := Option.bind_eq_some_iff.1 a
        exact .inl ⟨_, v, i, .inl ⟨_, rfl⟩, v1, ((Option.some.inj v2).trans r2.2.2).trans j⟩
      · exact (k (r2.2.2 ▸ a.2)).elim
end LazyTwins.JoinToy
#print axioms LazyTwins.JoinToy.closed_splice_handles
