import MoulinHelped.Witness.Fast.CompleteShut
open MoulinHelped.MacField
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset MoulinHelped

theorem complete : Complete := by
  intro G t p c o ts ch h hG ht hb hl hfit hpad live w x y z
  have H : Honest t p c o := ⟨hG, ht, hb, hfit, hpad⟩
  have hlive : ∀ τ ∈ live, τ < t.attempts ∧ τ ∈ ts := fun τ hτ => let m := List.mem_of_mem_filter hτ; ⟨hl τ m, m⟩
  have hw : w = ((sentW (G := G) p.A ts (p.on ts)).body (total t p o)).sum := replied_lin t p o h (lin_sentW p.A ts (p.on ts))
  have hx : x = ((sentGv t p.maskedKey ch ts live w).body (total t p o)).sum := replied_lin t p o h (lin_sentGv t p.maskedKey ch ts live w)
  have hy : y = ((sentAcc t h ch live x).body (total t p o)).sum := replied_lin t p o h (lin_sentAcc t h ch live x)
  have hW : ∀ τ ∈ ts, ∀ g < 1536, (w (1536 * ts.idxOf τ + g)).2 = imaged p.A τ (c 0) g := fun τ hτ g hg => by
    rw [hw]; exact H.w_snd p.A hτ hg
  have hG' : ∀ τ ∈ live, (x (live.idxOf τ)).1 = testShare t p.maskedKey ((ch τ).getD 0) τ (c 0) := fun τ hτ => by
    rw [hx]; exact H.gv_fst ch ts live w hτ
  have hX : ∀ τ ∈ live, ∀ k < 8, (x (8 * live.idxOf τ + k)).2 = -(macOf t τ (fun _ => c 0 .macKeys) k).2 := fun τ hτ k hk => by
    rw [hx]; exact H.gv_snd ch ts live hlive w hW hτ hk
  refine ⟨hW, hG', fun k hk => ?_, fun τ hτ hacc k => ?_⟩
  · rw [hy]; exact H.acc_snd ch live (fun τ hτ => (hlive τ hτ).1) x hX h hk
  · have hY : (MacField.element y (live.idxOf τ)).1 = -(wide (macOf t τ fun _ => c 0 .macKeys)).1 := by
      rw [hy]; exact H.acc_fst ch live (fun τ hτ => (hlive τ hτ).1) x h hτ (hG' τ hτ) hacc
    exact H.shut_val ch live (fun τ hτ => (hlive τ hτ).1) x y h hτ hY k
end MoulinHelped.Fast.Witness
