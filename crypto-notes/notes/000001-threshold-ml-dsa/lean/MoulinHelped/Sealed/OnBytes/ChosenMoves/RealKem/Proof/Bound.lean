import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Top
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Under
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Books
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Secret
import Common.Hops.Back
/-! # The key-only bound around the reduction -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
open Classical Function Common Common.Threshold Common.Hop Shared.Games Moulin Moulin.Proof
open MoulinMajority
open Moulin.Proof.Box (Ora X Finds)
set_option exponentiation.threshold 6000
variable {G : Setup} {W : Wire G} {K : MoulinHelped.Kem}

theorem steps_le {M} (room : Room G M) (s : Clean.Sizes G (moves M)) : M ≤ 2 ^ 64 := room.2.2.1.trans s.2.1
theorem judges_forged : Judges (W := W) forged fun f s => judged' s.log f := fun g f c s e _ => by rw [judged_eq', e]
theorem judges_exposed : Judges (exposed W) sighted := fun g a c s e st => by
  have k {i k P} : Keeps c i k P ↔ s.Keeps i k P := by rw [Keeps, Seats.Keeps, e, st i]
  cases a with
  | key k x => exact congrArg PMF.pure (decide_eq_decide.2 (by rw [← e]))
  | modP i _ x => exact congrArg PMF.pure (decide_eq_decide.2 (by rw [← e, ← k]))
  | modQ i _ x => exact congrArg PMF.pure (decide_eq_decide.2 (by rw [← e, ← k]))
theorem booked_forged {M} (room : Room G M) : Booked (W := W) (fun f s => judged' s.log f) (passedOn G) (KeyOnly.stock false false) M := fun _ A hM =>
  Core.Wider.books_by (fun o f s d => by
    obtain ⟨v, -, e⟩ := Core.judged_at o s.log f
    rw [e]; exact PMF.pure_apply_of_ne _ _ fun u => d (of_decide_eq_true u.symm).2.2.2)
  (fun o f _ _ J => Core.last_step room.1 o f J) (fun _ _ _ _ h => Core.Numbers.same_forged h) room hM
theorem booked_exposed {M} (room : Room G M) : Booked (W := W) sighted (naming G) (KeyOnly.stock true true) M := fun _ _ hM =>
  Core.Wider.books_by sighted_lost sighted_ends sighted_same room hM
theorem kemTerm_nonneg {α} (win : Goal (layered W) α) (M S A) : 0 ≤ kemTerm K W win M S A :=
  add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (add_nonneg (mul_nonneg zero_le_two (fail_nonneg K)) (mul_nonneg (mul_nonneg zero_le_three (Nat.cast_nonneg _)) (spread_ge K))))
theorem classical_by (h : Steps) {α fin ver n M S A} {win : Goal (layered W) α} {pick : Pick G α} (sz : Sized K) (room : Room G M) (few : M ≤ 2 ^ 64)
    (a : ∀ i, Law.Calls Threshold.Move.isOracle (A i) n) (hM : Paced A M S) (jd : Judges win fin) (bk : Booked fin pick ver M) :
    reach K W win A ≤ (gameLate ver).chance ((reduction K W fun a d => lastBy pick a d).run A) + (addedTerm' (.counted n) G (own G M) M + kemTerm K W win M S A) := by
  have u := near_by h sz room few (mono_counted n) (collide_counted _ _ (by positivity)) ((tools.meets _ _ _ _ _).1 A n a) ((Hop.back.2.1 _ _ _ _ _).1 A n a) hM jd bk
  rw [show rootTerm' (.counted n) G (own G M) M = 0 by simp only [rootTerm', rootTerm, Gains.counted, mul_zero, add_zero], Near, add_zero] at u
  have a₀ := ((mono_counted n).hide _ _ _ _ (le_refl (own G M)) (show (0 : ℝ) ≤ 1 / 2 ^ 256 by positivity) le_rfl).2.2.2
  exact (Real.sqrt_le_sqrt_iff (add_nonneg (chance_nonneg ..) (add_nonneg (add_nonneg (added_nonneg ..) a₀) (kemTerm_nonneg ..)))).1 u
theorem unforgeable_of (h : Steps) (r : ReductionPasses) : Unforgeable := fun G K W n M S A sz ⟨room, s, c⟩ a m => by
  intro _
  obtain ⟨-, k₂, k₃, k₁⟩ := r G K W _ (passedOn G) A M room.1 m.1
  rw [add_assoc]
  exact (classical_by h sz room (steps_le room s) a m judges_forged (booked_forged room)).trans (add_le_add (LateNames.unforgeable G _ _ _ _ ⟨room.1, s, c, k₁ n a, k₂⟩ k₃) le_rfl)
theorem late_quantum {n d k c M P : ℕ} {B : Adversary G Win} (ok : G.Ok) (hs : Clean.Sizes G M) (hn : n + d + k + c ≤ 2 ^ 258)
    (hv : ((Gains.quantum n d k).under (max · 1) c).Bounds Move.isOra B) (hS : Common.Sends Move.isOra B M) (hP : Probed.Tests B P) :
    KeyOnly.WinsLate G B P ((Gains.quantum n d k).search 1 (c + 4096 * (M + 2)) (1 / 2 ^ 512))
      (((Gains.quantum n d k).under (max · 1) c).collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)) := by
  refine fun all => KeyOnly.wins_ofLate ok hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) _ _ hv hS hP (fun j hj => ?_) (fun j hj => ⟨?_, ?_, ?_⟩) all
  · simp only [Gains.under, max_self, one_mul]
    exact search_le n d k (by positivity) (by omega)
  · simp only [Gains.under, max_self]; simp only [Gains.quantum]; unfold Moulin.Proof.Chain.eCell; positivity
  · have := KeyOnly.fresh_small (n := 1 * n + (j + c + 1 * k)) (by omega) hs.2.2.1
    simp only [Gains.under, max_self, one_mul c]; simp only [Gains.quantum]; exact_mod_cast this
  · simp only [Gains.under, max_self]; exact le_rfl
theorem quantum_by (h : Steps) {α fin ver n d k M S} {A : Attacker K W α} {win : Goal (layered W) α} {pick : Pick G α} (sz : Sized K) (room : Room G M) (few : M ≤ 2 ^ 64)
    (caps : A.Caps Threshold.Move.isOracle 1 n d k) (hM : Paced A.shadow M S) (jd : Judges win fin) (bk : Booked fin pick ver M) :
    Near (reach K W win A.shadow) ((gameLate ver).chance ((reduction K W fun a d => lastBy pick a d).run A.shadow)) (rootTerm' (.quantum n d k) G (own G M) M)
      (addedTerm' (.quantum n d k) G (own G M) M + kemTerm K W win M S A.shadow) :=
  near_by h sz room few (mono_quantum n d k) (collide_quantum _ _ _ _ (by positivity)) ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d k caps)
    ((Hop.back.2.1 _ _ _ _ Threshold.Move.isOracle).2 A n d k caps) hM jd bk
theorem quantum_of (h : Steps) (r : ReductionPasses) : UnforgeableQuantum := fun G K W n d k M S A sz f caps m => by
  intro N v c
  refine near_up (quantum_by h sz f.1 (steps_le f.1 f.2.1) caps m judges_forged (booked_forged f.1)) le_rfl (add_le_add ?_ le_rfl)
  rw [← KeyOnly.bound_eqLate]
  obtain ⟨hv, hS, hP, -⟩ := r G K W _ (passedOn G) A.shadow M f.1.1 m.1
  refine (late_quantum f.1.1 f.2.1 f.2.2 (hv _ ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d k caps)) hS hP false).2.trans (le_of_eq ?_)
  simp only [Gains.under, max_self, one_mul, N, c, Nat.add_comm (own G M)]; rfl
theorem late_relayed {n d k m c M P : ℕ} {B : Adversary G Win} (ok : G.Ok) (hs : Clean.Sizes G M) (hn : 4 * (n + d + k) + m + c ≤ 2 ^ 258)
    (hv : ((relayed n d k m).under (max · 1) c).Bounds Move.isOra B) (hS : Common.Sends Move.isOra B M) (hP : Probed.Tests B P) :
    KeyOnly.WinsLate G B P ((relayed n d k m).search 1 (c + 4096 * (M + 2)) (1 / 2 ^ 512)) ((relayed n d k m).collide 1 (c + 1024 * (M + 2)) (1 / 2 ^ 512)) := by
  intro all
  have := KeyOnly.wins_ofLate ok hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) _ _ hv hS hP
    (e := (relayed n d k m).search 1 (c + 4096 * (M + 2)) (1 / 2 ^ 512)) (fun j hj => ?_) (fun j hj => ⟨?_, ?_, ?_⟩) all
  · simpa only [Gains.under, max_self, one_mul, Nat.add_comm c] using this
  · show max 0 ((relayed n d k m).search (max 1 1) (j + 1 * c) _) ≤ _
    rw [max_self 1]
    exact search_relayed n d k m (by positivity) (by omega)
  · simp only [Gains.under, max_self, relayed]; simp only [Gains.quantum]; unfold Moulin.Proof.Chain.eCell; positivity
  · have := KeyOnly.fresh_small (n := (1 + 3) * n + (j + 1 * c + 1 * m + (1 + 3) * k)) (by omega) hs.2.2.1
    simp only [Gains.under, max_self, relayed]; simp only [Gains.quantum]; exact_mod_cast this
  · simp only [Gains.under, max_self, relayed]; exact le_rfl
theorem under_by (h : Steps) {α fin ver n d k m M S A} {win : Goal (layered W) α} {pick : Pick G α} (sz : Sized K) (room : Room G M) (few : M ≤ 2 ^ 64)
    (hv : (relayed n d k m).Bounds Threshold.Move.isOracle A) (hb : (relayed n d k m).Back Threshold.Move.isOracle A) (hM : Paced A M S) (jd : Judges win fin)
    (bk : Booked fin pick ver M) :
    Near (reach K W win A) ((gameLate ver).chance ((reduction K W fun a d => lastBy pick a d).run A)) (rootTerm' (relayed n d k m) G (own G M) M)
      (addedTerm' (relayed n d k m) G (own G M) M + kemTerm K W win M S A) :=
  near_by h sz room few (mono_relayed n d k m) (collide_relayed _ _ _ _ _ (by positivity)) hv hb hM jd bk
theorem under_of (h : Steps) (r : ReductionPasses) : UnforgeableUnder := fun G K W n d k m M S A sz f => by
  intro v hv hb hM N c
  refine near_up (under_by h sz f.1 (steps_le f.1 f.2.1) hv hb hM judges_forged (booked_forged f.1)) le_rfl (add_le_add ?_ le_rfl)
  rw [← KeyOnly.bound_eqLate]
  obtain ⟨hv', hS, hP, -⟩ := r G K W _ (passedOn G) A M f.1.1 hM.1
  exact (late_relayed f.1.1 f.2.1 f.2.2 (hv' _ hv) hS hP false).2

/-! ## Keys and shares -/
open Silent in
theorem first_term_zero (κ : ℕ) (A : Threshold.Adversary (real K W) (Guess G)) :
    World.rom.nma65 true (KeyOnly.forger G.caps (KeyOnly.innerLate G true κ ((exposing K W).run A))) = 0 := by
  have silent (i) : Leaves NF ((exposing K W).run A i) := by
    refine lrun _ A (P := fun _ => True) (fun i => lall _) (fun a s _ => ?_) i
    refine lmapfst _ (lserve (P := NF) _ _ _ (lany _ fun y => ?_))
    show NF (a.win _)
    cases a <;> intro a b c h <;> cases h
  generalize (exposing K W).run A = B at silent
  have h (i) : Leaves (fun r : Box.Output => r.forgery = none) (KeyOnly.innerLate G true κ B i) := by
    unfold KeyOnly.innerLate
    refine lrun _ _ (P := fun r : Box.Output => r.forgery = none) (fun i => ?_) (fun o s h => ?_) i
    · refine lrun (simulatorLate G) _ (P := NF) (fun i => ?_) (fun o (s : GameState G) h => lvia _ _ (simLast o s.2 h)) i
      refine lb (silent i) fun o h => ?_
      show NF (KeyOnly.trim true o)
      unfold KeyOnly.trim; split_ifs
      · exact h
      · intro a b c h; cases h
    · show Option.bind o.forgery _ = none
      rw [h]; rfl
  generalize KeyOnly.innerLate G true κ B = C at h ⊢
  have h' := forger_default G.caps C h
  generalize KeyOnly.forger G.caps C = F at h' ⊢
  exact nma_zero F h'
theorem bound_finder (A : Threshold.Adversary (real K W) (Guess G)) {P : ℕ} {e : ℝ} (e0 : 0 ≤ e) {r : ℕ → ℝ}
    (h : ∀ κ, KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ ((exposing K W).run A))) ≤ r κ) :
    KeyOnly.boundLate G true ((exposing K W).run A) P e ≤ P / 2 ^ 183 + loss G fun κ => r κ + e := by
  unfold KeyOnly.boundLate loss
  refine add_le_add le_rfl <| add_le_add le_rfl (Finset.sum_le_sum fun κ _ => add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ (by norm_num)) (by norm_num)) le_rfl)
  · exact add_nonneg (add_nonneg (KeyOnly.nma_nonneg _) (KeyOnly.recover_nonneg _)) e0
  · exact add_le_add ((add_le_add ((Forms.nma_eq _).trans (first_term_zero κ A)).le (h κ)).trans_eq (zero_add _)) le_rfl
theorem secret_of (h : Steps) (r : ReductionPasses) : Secret := fun G K W n M S pre A sz ⟨room, s, c⟩ a m => by
  intro _
  obtain ⟨-, k₂, k₃, k₁⟩ := r G K W _ (naming G) A M room.1 m.1
  rw [add_assoc]
  refine (classical_by h sz room (steps_le room s) a m judges_exposed (booked_exposed room)).trans (add_le_add ?_ le_rfl)
  have e0 (a b : ℕ) : (0 : ℝ) ≤ fixedPoint a b := by unfold fixedPoint; positivity
  exact (LateNames.secret.1 G _ _ _ _ ⟨room.1, s, c, k₁ n a, k₂⟩ k₃ true).1.trans (bound_finder (e := fixedPoint (n + own G M) (moves M)) _ (e0 _ _) fun _ => Forms.recover_le _ pre)
theorem secretQuantum_of (h : Steps) (r : ReductionPasses) : SecretQuantum := fun G K W n d k M S pre A sz f caps m => by
  intro N v c
  refine near_up (quantum_by h sz f.1 (steps_le f.1 f.2.1) caps m judges_exposed (booked_exposed f.1)) le_rfl (add_le_add ?_ le_rfl)
  obtain ⟨hv, hS, hP, -⟩ := r G K W _ (naming G) A.shadow M f.1.1 m.1
  exact (late_quantum f.1.1 f.2.1 f.2.2 (hv _ ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d k caps)) hS hP true).1.trans (bound_finder _ (sq_nonneg _) fun _ => Forms.recover_le _ pre)
theorem secretUnder_of (h : Steps) (r : ReductionPasses) : SecretUnder := fun G K W n d k m M S pre A sz f => by
  intro v hv hb hM N c
  refine near_up (under_by h sz f.1 (steps_le f.1 f.2.1) hv hb hM judges_exposed (booked_exposed f.1)) le_rfl (add_le_add ?_ le_rfl)
  obtain ⟨hv', hS, hP, -⟩ := r G K W _ (naming G) A M f.1.1 hM.1
  have s0 : 0 ≤ v.search 1 (c + 4096 * N) (1 / 2 ^ 512) := (le_max_left ..).trans (search_relayed n d k m (by positivity) le_rfl)
  exact (late_relayed f.1.1 f.2.1 f.2.2 (hv' _ hv) hS hP true).1.trans (bound_finder _ s0 fun _ => Forms.recover_le _ pre)
theorem byFinderUnder_of (h : Steps) (r : ReductionPasses) : SecretByFinderUnder := fun G K W n d k m M S A sz f => by
  intro v hv hb hM N c
  refine near_up (under_by h sz f.1 (steps_le f.1 f.2.1) hv hb hM judges_exposed (booked_exposed f.1)) le_rfl (add_le_add ?_ le_rfl)
  obtain ⟨hv', hS, hP, -⟩ := r G K W _ (naming G) A M f.1.1 hM.1
  have s0 : 0 ≤ v.search 1 (c + 4096 * N) (1 / 2 ^ 512) := (le_max_left ..).trans (search_relayed n d k m (by positivity) le_rfl)
  exact (late_relayed f.1.1 f.2.1 f.2.2 (hv' _ hv) hS hP true).1.trans (bound_finder _ s0 fun _ => le_rfl)
end MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
