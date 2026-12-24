import MoulinHelped.Sealed.Keys.Proof.CountsGains
import MoulinHelped.Sealed.Proof.Top
/-! # From the steps of the proof to the claims -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority Moulin.Proof
set_option exponentiation.threshold 6000
set_option maxRecDepth 8000
variable {G : Setup} {W : Wire G}

/-- The ten steps. -/
structure Ten : Prop where
  (opens : Opens) (toTables : ToTables) (toLogged : ToLogged) (toGuarded : ToGuarded) (toFlowing : ToFlowing) (toShut : ToShut) (toVeiled : ToVeiled)
  (toBooks : ToBooks) (toNames : ToNames) (toGame : ToGame)
/-- The five steps that read the output, for a goal with the chance p. -/
structure Outcome {α : Type} (p : ℝ) (fin : α → Seats W → Box.X Bool) (pick : Pick G α) (ver : Win → State G → Box.X Bool)
    (A : Threshold.Adversary (layered W) α) : Prop where
  opens : p ≤ (keyed G).chance ((worldBy W fin).run A)
  toGuarded : (logged G).chance ((worldBy W fin).run A) ≤ (guarded G).chance ((worldBy W fin).run A)
  toBooks : (veiled G).chance ((worldBy W fin).run A) ≤ (lazilyBy G ver false).chance ((booksBy W pick).run A)
  toNames : ∀ (B : Unit → Calls G Win) (v : Gains) M, Mono v → v.Bounds Call.marked B → Blind B M →
    Near ((lazilyBy G ver false).chance B) ((lazilyBy G ver true).chance B) (2 * v.hideX 1 0 (secrets G M / 2 ^ 512))
      (2 * v.hideE 1 0 (secrets G M / 2 ^ 512) + 2 * secrets G M ^ 2 / 2 ^ 513)
  toGame : (lazilyBy G ver true).chance ((booksBy W pick).run A) ≤ (gameLate ver).chance ((unlayerBy W pick).run A)
theorem near_by (h : Ten) {α p fin ver M A} {pick : Pick G α} {v : Gains} (room : Room G M) (few : M ≤ 2 ^ 64) (mono : Mono v) (c0 : 0 ≤ v.collide 1 (own G M) (1 / 2 ^ 512))
    (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) (e : Outcome (W := W) p fin pick ver A) :
    Near p ((gameLate ver).chance ((unlayerBy W pick).run A)) (rootTerm v G (own G M) M) (addedTerm v G (own G M) M) := by
  have hG := room.1
  have g := world_gains (fin := fin) hG hv hM; have t := world_tame (fin := fin) hG hM; have nm := world_named (fin := fin) hG A
  have μ0 : (0 : ℝ) ≤ secrets G M / 2 ^ 512 := by positivity
  obtain ⟨-, -, a₃, a₄⟩ := mono.hide _ _ _ _ (le_refl (own G M)) μ0 le_rfl
  obtain ⟨-, -, b₃, b₄⟩ := mono.hide _ _ (1 / 2 ^ 384) _ (le_refl (own G M)) (by positivity) le_rfl
  obtain ⟨-, -, d₃, d₄⟩ := mono.hide _ _ (1 / 2 ^ 256) _ (le_refl (own G M)) (by positivity) le_rfl
  obtain ⟨-, -, c₃, c₄⟩ := mono.fresh _ _ M (1 / 2 ^ 384) (le_refl (own G M)) (by positivity)
  have s₆ := e.toNames _ _ M (mono.under _) (books_gains (W := W) (pick := pick) hG hv hM) (books_blind hG hM)
  simp only [Gains.under, id, one_mul, zero_add] at s₆
  have p₁ : (0 : ℝ) ≤ secrets G M ^ 2 / 2 ^ 513 := by positivity
  have p₂ : (0 : ℝ) ≤ M * G.n / 2 ^ 256 := by positivity
  have p₃ : (0 : ℝ) ≤ 2 ^ 17 * M ^ 2 / 2 ^ 256 := by positivity
  have p₄ : (0 : ℝ) ≤ 2 ^ 8 * M ^ 2 * G.n / 2 ^ 512 := by positivity
  have e₄ : (4 : ℝ) * secrets G M ^ 2 / 2 ^ 513 = 4 * (secrets G M ^ 2 / 2 ^ 513) := mul_div_assoc ..
  have e₂ : (2 : ℝ) * secrets G M ^ 2 / 2 ^ 513 = 2 * (secrets G M ^ 2 / 2 ^ 513) := mul_div_assoc ..
  have e₈ : (8 : ℝ) * secrets G M ^ 2 / 2 ^ 513 = 8 * (secrets G M ^ 2 / 2 ^ 513) := mul_div_assoc ..
  have z {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (B) : 0 ≤ Γ.chance B := chance_nonneg ..
  have u₀ := (h.toLogged G _ v M mono g t).trans (add_le_add (add_le_add e.toGuarded le_rfl) le_rfl)
  rw [add_assoc] at u₀
  have u₁ := near_next (h.toTables G _ v M mono g t nm) (near_le u₀) (by linarith) le_rfl (add_nonneg (z ..) (by linarith))
  have u₂ := near_next u₁ (h.toFlowing G _ v M mono g t nm) (by linarith) (by linarith) (add_nonneg (z ..) (by linarith))
  have u₃ := near_next u₂ (h.toShut G _ v M mono g t) (by linarith) (by linarith) (add_nonneg (z ..) (by linarith))
  have p₅ : (0 : ℝ) ≤ M / 2 ^ 183 := by positivity
  have u₃' := near_next u₃ (near_le ((h.toVeiled G _ M few t).trans (add_le_add e.toBooks le_rfl))) (by linarith) le_rfl (add_nonneg (z ..) p₅)
  have u₄ := near_next u₃' s₆ (by linarith) (by linarith) (add_nonneg (z ..) (by linarith))
  refine (Real.sqrt_le_sqrt e.opens).trans (near_up u₄ ?_ (add_le_add e.toGame ?_))
  · unfold rootTerm; linarith
  · unfold addedTerm; linarith
theorem near_late (h : Ten) {M A} {v : Gains} (room : Room G M) (few : M ≤ 2 ^ 64) (mono : Mono v) (c0 : 0 ≤ v.collide 1 (own G M) (1 / 2 ^ 512))
    (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    Near (forgery W A) (late W A) (rootTerm v G (own G M) M) (addedTerm v G (own G M) M) :=
  near_by (pick := passedOn G) h room few mono c0 hv hM ⟨h.opens G W A, h.toGuarded G W A, h.toBooks G W A M room hM, h.toNames G, h.toGame G W A room.1⟩
theorem added_nonneg (G : Setup) (n c M : ℕ) : 0 ≤ addedTerm (.counted n) G c M := by
  have a₁ := ((mono_counted n).hide _ _ _ _ (le_refl c) (show (0 : ℝ) ≤ secrets G M / 2 ^ 512 by positivity) le_rfl).2.2.2
  have a₂ := ((mono_counted n).hide _ _ _ _ (le_refl c) (show (0 : ℝ) ≤ 1 / 2 ^ 384 by positivity) le_rfl).2.2.2
  have a₀ := ((mono_counted n).hide _ _ _ _ (le_refl c) (show (0 : ℝ) ≤ 1 / 2 ^ 256 by positivity) le_rfl).2.2.2
  have a₃ := ((mono_counted n).fresh _ _ M _ (le_refl c) (show (0 : ℝ) ≤ 1 / 2 ^ 384 by positivity)).2.2.2
  have a₄ := collide_counted n c (show (0 : ℝ) ≤ 1 / 2 ^ 512 by positivity)
  have a₅ : (0 : ℝ) ≤ 8 * secrets G M ^ 2 / 2 ^ 513 := by positivity
  have a₆ : (0 : ℝ) ≤ M * G.n / 2 ^ 256 := by positivity
  have p₃ : (0 : ℝ) ≤ 2 ^ 17 * M ^ 2 / 2 ^ 256 := by positivity
  have p₄ : (0 : ℝ) ≤ 2 ^ 8 * M ^ 2 * G.n / 2 ^ 512 := by positivity
  have p₅ : (0 : ℝ) ≤ M / 2 ^ 183 := by positivity
  unfold addedTerm; linarith
theorem toLate_of (h : Ten) : ToLate := fun G W n M A room few a m => by
  have u := near_late (W := W) h room few (mono_counted n) (collide_counted _ _ (by positivity)) ((tools.meets _ _ _ _ _).1 A n a) m
  rw [show rootTerm (.counted n) G (own G M) M = 0 by simp only [rootTerm, Gains.counted, mul_zero, add_zero], Near, add_zero] at u
  exact (Real.sqrt_le_sqrt_iff (add_nonneg (chance_nonneg ..) (added_nonneg ..))).1 u
theorem toLateQuantum_of (h : Ten) : ToLateQuantum := fun G W n d k M A room few caps m =>
  near_late h room few (mono_quantum n d k) (collide_quantum _ _ _ _ (by positivity)) ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d k caps) m
end MoulinHelped.Sealed.Keys
