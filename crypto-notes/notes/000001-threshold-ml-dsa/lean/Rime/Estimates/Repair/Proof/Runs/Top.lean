import Rime.Estimates.Proof.KeyGeneration.ShellInvEval
import Rime.Estimates.Repair.Proof.End.Small
import Rime.Estimates.Repair.Proof.HashBytes.Base
import Rime.Estimates.Repair.Proof.Runs.Key
import Rime.Estimates.Repair.Proof.Slip
open Rime.Estimates.Repair.Bound
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Estimates.Repair.Runs
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Bound (Low Few low_quantum search_le row_caps work_small chosen chosen_ok few row_sizes width_le)
theorem end_le {ρ : Row} (hl : ρ ∈ rows) {W : World ρ.n} {g} (cap : Capped W g) {e weak E δ}
    (H : End.EndBox e (Rest.Core.Many.frame ρ W 512) weak E δ) (v : Gains) (L : Low v (2 ^ 137) (2 ^ 141)) :
    Rest.Core.endAdv (Rest.Core.Many.frame ρ W 512) v E ≤ δ + 1 / 2 ^ 86 :=
  have na : W.qS * ρ.K ≤ 2 ^ 64 * 1000 := Nat.mul_le_mul cap.2.2.2.2 (row_caps ρ hl).2.2.2
  (min_le_right _ _).trans (add_le_add ((e.le _).trans H.2) (((L.under (c := id) (B' := 2) (fun _ h => h)
    (by change 2 + 8 * (16 * (513 * (W.qS * ρ.K)) + 16) ≤ _; omega)).factor 2 (by norm_num) 2 le_rfl (2 ^ 512)).trans (by norm_num)))
variable [Caps]
theorem sized {p : Route} (hp : ∀ G, Few G → p.width G ≤ 8) (toll : Cheap p.S) (Q : Quantum p) : Sized p := fun _ g hδ hg => by
  obtain ⟨κ, hκ, rfl⟩ := Bound.exists_scale hδ
  intro ρ hl W C' ld A q d h N f cap mv ⟨w, a, s⟩ c H
  rw [show κ * (1 / 2 ^ 73) / 2 ^ 29 = κ * (1 / 2 ^ 102) by ring] at H
  obtain ⟨n10, t8, parts, k⟩ := row_caps ρ hl
  have hN := w.2.2.2.2
  have l := few hl f
  have y : Few (Masked.setting ρ W) := ⟨n10, show #W.C ≤ 7 by omega, parts⟩
  have u := Q ρ hl W C' ld chosen f chosen_ok A q d h N a s
  have b : termsFlags p C' chosen c ld A.shadow (Gains.quantum q d h) N ≤ g * κ * (1723 / 10 / 2 ^ 76) + κ * (129 / 2 ^ 76) := by
    refine whole_small hκ (low_quantum w (by norm_num)) (low_quantum w (by norm_num)) (exact_quantum w) y (hp _ y) toll hg cap mv
      (cover_small hl f) (work_small hl) hN (H.elim (·.1) fun ⟨_, H⟩ => H.1) fun r hr v' L => ?_
    obtain H | ⟨e, H⟩ := H
    · exact (masked_end hκ (L.under (fun _ h => max_le h (by norm_num)) (by omega)) hl cap l (by omega) (H.2 r hr).1
        fun _ _ => (min_le_left _ _).trans ((H.2 r hr).2.trans (by norm_num))).trans (by linarith only [hκ])
    · exact (masked_end hκ (L.under (fun _ h => max_le h (by norm_num)) (by omega)) hl cap l (by omega) (H.2 r hr).1
        (end_le hl cap (H.2 r hr))).trans (by linarith only [hκ])
  have z := search_le w (n := (16 * ρ.K + 12) * (N + 2))
    ((Nat.mul_le_mul (show 16 * ρ.K + 12 ≤ 2 ^ 14 by omega) (show N + 2 ≤ 2 ^ 94 by omega)).trans (by norm_num))
  have r := Plain.rare ρ hl W C' ld chosen f chosen_ok _ _ N ((tools.meets _ _ _ _ _).2 A q d h a) s
  have x : Plain.zero W (Gains.quantum q d h) N ≤ 1 / 2 ^ 100 := Plain.zero_small hl W w
  have hσ := scale hg hκ
  rw [show (17 + 22 * (g : ℝ)) * (κ * (1 / 2 ^ 73)) = κ * (136 / 2 ^ 76) + g * κ * (176 / 2 ^ 76) by ring]
  generalize (g : ℝ) * κ = σ at hσ b
  have t₁ := (u.1 c).trans b
  refine ⟨⟨t₁.trans (by linarith only [hκ, hσ]), (r.1 c).trans ((add_le_add t₁ x).trans (by linarith only [hκ, hσ]))⟩, fun e => ?_⟩
  subst e
  have t₂ := u.2.trans (add_le_add b (max_le (by norm_num) z))
  exact ⟨t₂.trans (by linarith only [hκ, hσ]), r.2.trans ((add_le_add t₂ x).trans (by linarith only [hκ, hσ]))⟩
omit [Caps] in
def world (n : ℕ) (C : Finset (Fin n)) (h : Fin n) (g : ℕ) : World n := { Idle.world n C h with qG := g }
theorem idle {p : Route} (q : Idle.Quiet p) : Idle p := fun g ρ hl => by
  obtain ⟨t, n, -⟩ := row_sizes ρ hl
  obtain ⟨C, -, c⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.n))) (n := ρ.t - 1) (by simp; omega)
  obtain ⟨h, -, hh⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ) (by simp; omega)
  obtain ⟨ld, e⟩ := Rime.Live.lead_some (G := Masked.setting ρ (world ρ.n C h g)) t n.le ⟨C, c⟩
  exact ⟨world ρ.n C h g, ⟨C, c⟩, ld, Idle.still (Idle.junk _ (0, [], [])), c, ⟨hh, subset_rfl, e, by show 2 ^ 24 ≤ _; norm_num,
    fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, Idle.keeps _, Slip.toy,
    fun c => ⟨Idle.hardFlags q (fun _ _ => rfl) _ _ _ c, fun e => End.hard q (fun _ _ => rfl) _ _ _ e c⟩⟩
theorem oneRun (p : Route) : OneRun p := fun S => by
  have a {δ : ℝ} (h : 1 / 2 ^ 73 ≤ δ) : (17 + 22 * ((1 : ℕ) : ℝ)) * δ ≤ 64 * δ := by
    have : (0 : ℝ) ≤ δ := le_trans (by norm_num) h
    push_cast; linarith
  have b {δ : ℝ} (h : 1 / 2 ^ 73 ≤ δ) : (17 + 22 * ((1 : ℕ) : ℝ)) * δ ≤ 64 * δ + 1 / 2 ^ 100 := (a h).trans (by norm_num)
  refine ⟨fun δ hδ ρ hl W C' ld A q d h N f cap mv k c H => ?_, fun δ hδ ρ hl W C' ld A q d h N f cap mv k c H => ?_,
    fun e δ hδ ρ hl W C' ld A q d h N f cap mv k c H => ?_⟩
  · have u := S δ 1 hδ le_rfl ρ hl W C' ld A q d h N f ⟨cap.1.le, cap.2⟩ mv k c (.inl H)
    exact ⟨u.1.1.trans (a hδ), fun e => (u.2 e).1.trans (a hδ)⟩
  · have u := S δ 1 hδ le_rfl ρ hl W C' ld A q d h N f ⟨cap.1.le, cap.2⟩ mv k c (.inl H)
    exact ⟨u.1.2.trans (b hδ), fun e => (u.2 e).2.trans (b hδ)⟩
  · have u := S δ 1 hδ le_rfl ρ hl W C' ld A q d h N f ⟨cap.1.le, cap.2⟩ mv k c (.inr ⟨e, H⟩)
    exact ⟨⟨u.1.1.trans (a hδ), fun e => (u.2 e).1.trans (a hδ)⟩, u.1.2.trans (b hδ), fun e => (u.2 e).2.trans (b hδ)⟩
/-- The number against quantum adversaries, for any count of runs. -/
theorem claims : Claims :=
  ⟨⟨sized (fun _ => width_le) cheap Bound.claims.2.2.1,
      sized (fun _ _ => (by norm_num : 2 ≤ 8)) cheap_digested digest_claims.1.2.2.1⟩,
    ⟨idle Idle.quiet_tested, idle quiet_digested⟩, oneRun, by norm_num [Values]⟩
end Rime.Estimates.Repair.Runs
