import MoulinMajority.Sealed.Adaptive.Moves.Proof.CountsGains
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CountsPairs
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.Top
import MoulinMajority.Sealed.Adaptive.Late.Proof.Silent
import MoulinMajority.Adaptive.OnBytes.Proof.RingAll
/-! # From the steps of the proof to the claims -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sealed.Silent (lall lany lserve lrun lmapfst)
open Moulin.Proof
set_option exponentiation.threshold 6000
variable {G : Setup} {W : Gear G}

theorem near_chain {p k r r₀ r₁ t l g f c s y y' q a A b B d D S N τ γ ρ x e : ℝ} (a0 : 0 ≤ a) (A0 : 0 ≤ A) (b0 : 0 ≤ b) (B0 : 0 ≤ B) (d0 : 0 ≤ d) (D0 : 0 ≤ D) (S0 : 0 ≤ S / N) (τ0 : 0 ≤ τ)
    (γ0 : 0 ≤ γ) (ρ0 : 0 ≤ ρ) (x0 : 0 ≤ x) (e0 : 0 ≤ e) (z₀ : 0 ≤ r₀) (z₁ : 0 ≤ r₁) (z₂ : 0 ≤ t) (z₃ : 0 ≤ g) (z₄ : 0 ≤ f) (z₅ : 0 ≤ c) (z₆ : 0 ≤ s) (z₇ : 0 ≤ y') (o : p ≤ k)
    (s₀ : Near k r (3 * a) (3 * A + 3 * S / N)) (rare : r ≤ r₀ + ρ) (kem : Near r₀ r₁ x e) (s₁ : Near r₁ t a (A + 2 * S / N + γ + τ)) (s₂ : t ≤ l + γ) (s₂' : l ≤ g)
    (s₃ : Near g f (3 * a) (3 * A + 3 * S / N)) (s₄ : f ≤ c + γ) (s₅ : Near c s (d + b) (D + B)) (books : s ≤ y) (s₆ : Near y y' (2 * a) (2 * A + 2 * S / N)) (last : y' ≤ q) :
    Near p q (9 * a + d + b + x) (9 * A + D + B + 10 * S / N + 3 * γ + τ + (ρ + e)) := by
  rw [mul_div_assoc] at s₀ s₁ s₃ s₆ ⊢
  have u₀ := near_next (near_next s₀ (near_le rare) (by linarith) le_rfl (by linarith)) kem (by linarith) x0 (by linarith)
  have u₁ := near_next u₀ s₁ (by linarith) a0 (by linarith)
  have u₂ := near_next u₁ (near_le (s₂.trans (add_le_add s₂' le_rfl))) (by linarith) le_rfl (by linarith)
  have u₃ := near_next u₂ s₃ (by linarith) (by linarith) (by linarith)
  have u₄ := near_next u₃ (near_le s₄) (by linarith) le_rfl (by linarith)
  have u₅ := near_next u₄ s₅ (by linarith) (by linarith) (by linarith)
  have u₆ := near_next (near_up u₅ le_rfl (add_le_add books le_rfl)) s₆ (by linarith) (by linarith) (by linarith)
  exact (Real.sqrt_le_sqrt o).trans (near_up u₆ (by linarith) (by linarith))
theorem clash_nonneg (W : Gear G) (P : Finset (Party G × Party G)) (r : ℕ) : 0 ≤ (#P * r ^ 2 * W.K.clash : ℝ) := mul_nonneg (by positivity) ENNReal.toReal_nonneg
/-- All steps but the one for the KEM, which is a premise with the terms x and e. -/
theorem near_by (h : AllSteps) {α p fin ver M P r A} {pick : Pick G α} {v : Gains} (hG : G.Fit) (len : ∀ y m, (W.K.enc y m).1.length = 1568) (mono : Mono v)
    (c0 : ∀ c, 0 ≤ v.collide 1 c (1 / 2 ^ 512)) (hv : v.Bounds Threshold.Move.isOracle A) (hA : Paced A M P r)
    (opens : p ≤ (keyed W).chance ((worldBy W (orRepeated fin)).run ((replayer W α).run A)))
    (books : (shut W).chance ((worldBy W fin).run ((replayer W α).run A)) ≤ (lazily G ver false).chance ((booksBy W pick).run ((replayer W α).run A))) {x e : ℝ} (x0 : 0 ≤ x) (e0 : 0 ≤ e)
    (kem : Near ((Adaptive.OnBytes.ring (kit W P r) false).chance ((upper W fin).run A)) ((Adaptive.OnBytes.ring (kit W P r) true).chance ((upper W fin).run A)) x e) :
    Near p ((gameFallsLate ver).chance ((unlayer W pick).run A)) (rootTerm v G (own G M) M + x) (addedTerm v G (own G M) M + (#P * r ^ 2 * W.K.clash + e)) := by
  obtain ⟨hv', hM', -⟩ := replayer_passes (α := α) hG hA.1
  replace hv' := hv' v hv
  have mono' := mono.under (inside G M)
  have g := world_gains (fin := fin) hG hv' hM'; have t := world_tame (fin := fin) hG hM'; have o := world_owns (fin := fin) hG hM'
  have d := world_drew (fin := fin) hG hM'; have q := world_paired (fin := fin) hG hA
  have μ0 : (0 : ℝ) ≤ secrets G M / 2 ^ 512 := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  have ν0 : (0 : ℝ) ≤ 1 / 2 ^ 384 := div_nonneg zero_le_one (pow_nonneg zero_le_two _)
  obtain ⟨-, -, a₃, a₄⟩ := mono.hide _ _ _ _ (le_refl (own G M)) μ0 le_rfl
  obtain ⟨-, -, b₃, b₄⟩ := mono.hide _ _ _ _ (le_refl (own G M)) ν0 le_rfl
  obtain ⟨-, -, c₃, c₄⟩ := mono.fresh _ _ M _ (le_refl (own G M)) ν0
  have s₀ := h.toRing G W P r _ _ M mono' (world_gains (fin := orRepeated fin) hG hv' hM') (world_tame hG hM') (world_owns hG hM') (world_drew hG hM') (world_paired hG hA) len
  have rare := h.rare G α W P r fin A M hG hA len
  have s₁ := h.toTables G W P r _ _ M hG mono' g t o d (world_bound hG hM') q len
  have s₂ := h.toLogged G W _ _ M mono' g t
  have s₃ := h.toFlowing G W _ _ M mono' g t o
  have s₄ := h.toCleaned G W _ _ M mono' g t
  have s₅ := h.toShut G W _ _ M mono' g t o
  have s₆ := h.toNames G ver _ _ M (mono'.under _) (books_gains (pick := pick) hG hv' hM') (books_blind hG hM')
  simp only [Gains.under, id, one_mul, zero_add, Nat.add_assoc, ← own_halves] at s₀ s₁ s₂ s₃ s₄ s₅ s₆
  rw [upper_run] at kem rare
  rw [upper_run] at rare
  have z {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (B) : 0 ≤ Γ.chance B := chance_nonneg ..
  rw [unlayer, composes]
  exact near_chain a₃ a₄ b₃ b₄ c₃ c₄ (div_nonneg (sq_nonneg _) (pow_nonneg zero_le_two _)) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg zero_le_two _)) (c0 _)
    (clash_nonneg ..) x0 e0 (z ..) (z ..) (z ..) (z ..) (z ..) (z ..) (z ..) (z ..) opens s₀ rare kem s₁ s₂ (h.toGuarded G α W fin _ hG) s₃ s₄ s₅
    books s₆ (h.toGame G α W ver pick _ hG)
theorem near_forgery (h : AllSteps) {M P r A} {v : Gains} (room : Room G M) (len : ∀ y m, (W.K.enc y m).1.length = 1568) (mono : Mono v)
    (c0 : ∀ c, 0 ≤ v.collide 1 c (1 / 2 ^ 512)) (hv : v.Bounds Threshold.Move.isOracle A) (hA : Paced A M P r) {x e : ℝ} (x0 : 0 ≤ x) (e0 : 0 ≤ e)
    (kem : Near ((Adaptive.OnBytes.ring (kit W P r) false).chance ((upper W judged).run A)) ((Adaptive.OnBytes.ring (kit W P r) true).chance ((upper W judged).run A)) x e) :
    Near (chance W forged A) ((gameFallsLate (stock false false)).chance ((unlayer W (forging G)).run A)) (rootTerm v G (own G M) M + x)
      (addedTerm v G (own G M) M + (#P * r ^ 2 * W.K.clash + e)) :=
  near_by h room.1 len mono c0 hv hA ((h.opens G W).1 A) ((h.toBooks G W M room).1 _ (replayer_passes room.1 hA.1).2.1) x0 e0 kem
theorem near_exposure (h : AllSteps) {M P r A} {v : Gains} (room : Room G M) (len : ∀ y m, (W.K.enc y m).1.length = 1568) (mono : Mono v)
    (c0 : ∀ c, 0 ≤ v.collide 1 c (1 / 2 ^ 512)) (hv : v.Bounds Threshold.Move.isOracle A) (hA : Paced A M P r) {x e : ℝ} (x0 : 0 ≤ x) (e0 : 0 ≤ e)
    (kem : Near ((Adaptive.OnBytes.ring (kit W P r) false).chance ((upper W sighted).run A)) ((Adaptive.OnBytes.ring (kit W P r) true).chance ((upper W sighted).run A)) x e) :
    Near (chance W exposed A) ((gameFallsLate (stock true false)).chance ((unlayer W (naming G)).run A)) (rootTerm v G (own G M) M + x)
      (addedTerm v G (own G M) M + (#P * r ^ 2 * W.K.clash + e)) :=
  near_by h room.1 len mono c0 hv hA ((h.opens G W).2 A) ((h.toBooks G W M room).2 _ (replayer_passes room.1 hA.1).2.1) x0 e0 kem
/-- The code above the KEM is a fair caller. -/
theorem upper_fair (h : RingIsFair) {α M A} {fin : α → Seats W → Box.X Bool} (hG : G.Fit) (len : ∀ y m, (W.K.enc y m).1.length = 1568) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (∀ pk, Adaptive.OnBytes.Linking.RingFair [] ((upper W fin).run A pk)) ∧
      ∀ n, (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → ∀ pk, Law.Calls Adaptive.OnBytes.Linking.Rg.reads ((upper W fin).run A pk) (n + own G M) := by
  have hM' := (replayer_passes (α := α) hG hM).2.1
  obtain ⟨f, c⟩ := h G W _ M (world_tame (fin := fin) hG hM') (world_owns hG hM') len
  have l : 4 * G.n * M ≤ inside G M := by unfold inside; exact Nat.mul_le_mul (by omega) (by omega)
  rw [upper_run]
  exact ⟨f, fun n hA pk => Law.calls_mono (c _ (served_calls hG hM hA) pk) (by rw [own_halves]; omega)⟩
/-- The terms of the step for the KEM. -/
def ringTerm {α} (fin : α → Seats W → Box.X Bool) (P : Finset (Party G × Party G)) (r : ℕ) (A : Threshold.Adversary (layered W) α) (c : ℕ) : ℝ := let k := kit W P r
  Adaptive.OnBytes.placeTerms k + ∑ p ∈ P, (ManyKeys.cca W.K Unit r ((Adaptive.OnBytes.toKem k p).run ((upper W fin).run A)) + 4 * c / 2 ^ 256)
theorem kemTerm_eq {α} (fin : α → Seats W → Box.X Bool) (P r A c) : kemTerm fin P r A c = #P * r ^ 2 * W.K.clash + ringTerm fin P r A c := by
  simp only [kemTerm, ringTerm]; ring
theorem ringTerm_nonneg {α} (fin : α → Seats W → Box.X Bool) (P r A c) : 0 ≤ ringTerm fin P r A c := by
  have f0 : 0 ≤ W.K.fail := ENNReal.toReal_nonneg
  have k0 : 0 ≤ W.K.clash := ENNReal.toReal_nonneg
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) f0) (mul_nonneg (sq_nonneg _) k0)) (sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (by positivity))
theorem kemTerm_nonneg {α} (fin : α → Seats W → Box.X Bool) (P r A c) : 0 ≤ kemTerm fin P r A c :=
  kemTerm_eq fin P r A c ▸ add_nonneg (clash_nonneg ..) (ringTerm_nonneg ..)
theorem added_nonneg (G : Setup) (n c M : ℕ) : 0 ≤ addedTerm (.counted n) G c M := by
  have a₁ := ((mono_counted n).hide _ _ _ _ (le_refl c) (show (0 : ℝ) ≤ secrets G M / 2 ^ 512 by positivity) le_rfl).2.2.2
  have a₂ := ((mono_counted n).hide _ _ _ _ (le_refl c) (show (0 : ℝ) ≤ 1 / 2 ^ 384 by positivity) le_rfl).2.2.2
  have a₃ := ((mono_counted n).fresh _ _ M _ (le_refl c) (show (0 : ℝ) ≤ 1 / 2 ^ 384 by positivity)).2.2.2
  have a₄ := collide_counted n c (show (0 : ℝ) ≤ 1 / 2 ^ 512 by positivity)
  have a₅ : (0 : ℝ) ≤ 10 * secrets G M ^ 2 / 2 ^ 513 := by positivity
  have a₆ : (0 : ℝ) ≤ M * G.n / 2 ^ 256 := by positivity
  unfold addedTerm; linarith
theorem kem_counted (h : AllSteps) {α n M P r A} {fin : α → Seats W → Box.X Bool} (f : Fits W n M) (a : ∀ i, Law.Calls Threshold.Move.isOracle (A i) n) (m : Paced A M P r) :
    Near ((Adaptive.OnBytes.ring (kit W P r) false).chance ((upper W fin).run A)) ((Adaptive.OnBytes.ring (kit W P r) true).chance ((upper W fin).run A)) 0 (ringTerm fin P r A (n + own G M)) :=
  have u := upper_fair (fin := fin) h.fair f.1.1 f.2.2.2 m.1
  near_le ((Adaptive.OnBytes.Linking.ringed G (kit W P r) _ _ f.2.2.2 u.1 (u.2 n a)).trans_eq (add_assoc ..))
theorem add_of_near {p x e : ℝ} {n c M : ℕ} (u : Near p x (rootTerm (.counted n) G c M + 0) (addedTerm (.counted n) G c M + e)) (x0 : 0 ≤ x) (e0 : 0 ≤ e) :
    p ≤ x + addedTerm (.counted n) G c M + e := by
  rw [show rootTerm (.counted n) G c M = 0 by simp only [rootTerm, Gains.counted, mul_zero, add_zero], Near, add_zero, add_zero] at u
  exact ((Real.sqrt_le_sqrt_iff (add_nonneg x0 (add_nonneg (added_nonneg ..) e0))).1 u).trans_eq (add_assoc ..).symm
theorem unforgeable_of (h : AllSteps) : Unforgeable := fun G W n M P r A f a m => by
  intro _
  have k := (counted_holds G _ W (forging G)).2.2 M A f.1.1 m.1
  exact (add_of_near (kemTerm_eq judged P r A _ ▸ near_forgery h f.1 f.2.2.2 (mono_counted n) (fun _ => collide_counted _ _ (by positivity)) ((tools.meets _ _ _ _ _).1 A n a) m le_rfl
    (ringTerm_nonneg ..) (kem_counted h f a m)) (chance_nonneg ..) (kemTerm_nonneg ..)).trans (add_le_add (add_le_add (Late.unforgeable G _ _ _ ⟨f.2.1, f.2.2.1, k.2.2 n a, k.2.1⟩) le_rfl) le_rfl)
/-- The reduction for keys and shares never outputs a forgery. -/
theorem naming_silent (A) (i) : Leaves Silent.NF ((unlayer W (naming G)).run A i) := by
  rw [unlayer, composes]
  refine lrun (direct W (naming G)) _ (P := fun _ => True) (fun i => lall _) (fun a s _ => lmapfst _ (lserve (P := Silent.NF) _ _ _ (lany _ fun y => ?_))) i
  show Silent.NF (naming G a _)
  cases a <;> intro a b c h <;> cases h
theorem secret_of (h : AllSteps) : Secret := fun G W n M P r pre A f a m => by
  intro _
  have k := (counted_holds G _ W (naming G)).2.2 M A f.1.1 m.1
  exact (add_of_near (kemTerm_eq sighted P r A _ ▸ near_exposure h f.1 f.2.2.2 (mono_counted n) (fun _ => collide_counted _ _ (by positivity)) ((tools.meets _ _ _ _ _).1 A n a) m le_rfl
    (ringTerm_nonneg ..) (kem_counted h f a m)) (chance_nonneg ..) (kemTerm_nonneg ..)).trans (add_le_add (add_le_add (Late.Silent.signer_classical ⟨f.2.1, f.2.2.1, k.2.2 n a, k.2.1⟩ (naming_silent A) pre) le_rfl) le_rfl)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
