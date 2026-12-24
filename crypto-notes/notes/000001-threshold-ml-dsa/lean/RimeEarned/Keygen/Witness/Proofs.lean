import RimeEarned.Keygen.Witness.Met
import RimeCapped.Keygen.Witness.Won
/-! # The game can be won when identity keys fail -/
noncomputable section
namespace RimeEarned.Keys.Wit
open Classical Finset Function Common Common.Hop RimeCapped RimeCapped.Keygen RimeCapped.Keygen.Wit RimeEarned.Wit
open Rime.Live (ev ev_pure ev_bind ev_map ev_call ev_pointOf)

variable {ρ : Row} (pr : Price) (S : Samplers ρ) (D : Draws ρ) (i : Fin ρ.T) (K : Kem) (F : Prf) (a b : ℕ)
def forger : Keygen.Attacker (form pr S (world i K F a b) D) := fun vk =>
  .ask (.name (names S i K F a b vk)) fun _ => .ret ⟨data S i K F a b, [], [], Rime.Live.forged 0⟩
def table : (z : Ora (form pr S (world i K F a b) D)) → z.Ans
  | .f _ => 0
  | z => z.law.support_nonempty.some
theorem table_mem (z) : table pr S D i K F a b z ∈ (Ora.law z).support := by
  cases z
  case f => exact PMF.mem_support_uniformOfFintype _
  all_goals exact Set.Nonempty.some_mem _
theorem check_ok (g : (z : Ora (form pr S (world i K F a b) D)) → z.Ans) (p) : ∃ G', Keygen.Wit.val g (check p (data S i K F a b)) = some G' := by
  rw [check, val_bind, val_test _ _ (by intro j; simp [data, Listed])]
  simp only [Option.bind_some, val_bind, val_H]
  rw [val_all _ _ _ fun j => by simp only [val_bind, val_H, Option.bind_some]; exact val_test _ _ rfl]
  exact ⟨_, rfl⟩
theorem won_at (c : Keygen.Win (form pr S (world i K F a b) D)) (hc : ∀ m x, c (fun _ => RimeEarned.start) m x) :
    0 < (game _ c).chance (forger pr S D i K F a b) := by
  rw [chance_eq]
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  have m := ev_mem_lazy (table_mem pr S D i K F a b) ((game _ c).play (forger pr S D i K F a b)) (fun _ => none) (by simp)
  suffices e : ev (table pr S D i K F a b) ((game _ c).play (forger pr S D i K F a b)) = true from e ▸ m
  refine one_move (G := setting S (world i K F a b)) (T := form pr S (world i K F a b) D) (table pr S D i K F a b) _ (names S i K F a b) _
    (fun seed => ?_) fun p => ?_
  · have hv (j : Fin ρ.T) (c : j ≠ i) : vkOf (table pr S D i K F a b) seed j = none := if_neg (by simp [Honest, world, c])
    have hi : vkOf (table pr S D i K F a b) seed i = some (.inl (table pr S D i K F a b (.h (.identity (seed i))))) := if_pos (by simp [Honest, world])
    refine ⟨fun j l e => ?_, fun j h => ?_⟩
    · by_cases c : j = i <;> by_cases d : l = i
      · rw [c, d]
      · rw [c] at e; simp only [names, hi, hv l d] at e; cases e
      · rw [d] at e; simp only [names, hi, hv j c] at e; cases e
      · simp only [names, hv l d, hv j c] at e; exact Fin.ext (Sum.inr.inj e)
    · have c : j = i := by simpa [Honest, world] using h
      rw [c]; simp only [names, hi]; rfl
  · obtain ⟨G', e⟩ := check_ok pr S D i K F a b (table pr S D i K F a b) p
    refine ⟨G', e, ?_⟩
    obtain ⟨x, hx⟩ := ev_pointOf (table pr S D i K F a b) (hash := fun y => call (Ora.f y)) (o := 0) (fun _ => rfl) G'.pk (format [] [])
    simp only [verdict, ev_bind, ev_pure, hx]
    simp [hc]
theorem won : Won := fun _ pr cp S D i K F a b => ⟨forger pr S D i K F a b, ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
  fun w => won_at pr S D i K F a b _ fun _ _ => ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, by cases w <;> simp [RimeEarned.start]⟩,
  won_at pr S D i K F a b _ fun _ _ => ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, by simp [RimeEarned.start]⟩⟩
end RimeEarned.Keys.Wit
