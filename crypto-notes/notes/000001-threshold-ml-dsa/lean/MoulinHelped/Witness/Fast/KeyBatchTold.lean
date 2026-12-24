import MoulinHelped.Witness.Runs.RestCoin
open Common
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset MoulinHelped MoulinHelped.Witness Shared.Games Moulin.Proof

attribute [local irreducible] batchProgram in
theorem batch_told {G : Setup} (hG : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {K : Size} (t : Task G)
    (htb : t = .batch S key K) (ht : t.Ok) (hk : K.slots = 0) (h4 : K.attempts = 4) {T : Table G} {δ : Row → ℕ → Pair}
    (htot : ∀ n < t.plan.signs, Find.totals t (own' t T δ) false n = coinSign n) {r : ℕ → Broadcast G}
    (haud : #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts)) {N : ℕ} {κ : PrepResult G} {i₀ : Party G}
    (hi₀ : i₀ ∈ t.parties) (hd : Witness.after t i₀ (L t T δ r N) = .done κ) : (κ.revealed 0).isSome := by
  have hn : t.receivers = ∅ := by subst htb; rfl
  have htk : t.slots = 0 := by subst htb; exact hk
  have htr : t.attempts = 4 := by subst htb; exact h4
  have hA := agree_ownOf t T (dithOf t δ)
  obtain ⟨r₂, out, -, hκ, hsq, -, -, hsem⟩ := pass_sem planned hG ht hn hA (replies_true t _ r (N := N) fun _ => haud) hd
  have hsig : t.plan.signs = 62716 * 4 := by subst htb; obtain ⟨K, k, w, kp⟩ := K; subst h4; rfl
  have hrun : ∀ e live, t.plan.program e live = batchProgram t.row (cell true) e 4 live := by
    intro e live; subst htb; obtain ⟨K, k, w, kp⟩ := K; subst h4; rfl
  rw [hrun] at hsem
  obtain ⟨htold, -, -⟩ := coin_out (r := t.row) (fun i => htr ▸ live_lt t r₂ (by omega) i htk)
    (fun n hn => ⟨(hsq n (by omega)).1, htot n (by omega)⟩) hsem
  rw [hκ]; exact htold
end MoulinHelped.Fast.Witness
