import MoulinMajority.Sealed.OnBytes.Moves.Starts.Proof.Books
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.OwnKey.Proof
/-! # The bounds with a KEM that all can run, while few identifiers stand -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.RealKem
open Classical Function Common Common.Threshold Common.Hop Shared.Games Moulin Moulin.Proof
open MoulinMajority.Approvals (pubs)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Sealed.OnBytes.Moves.Starts
set_option exponentiation.threshold 6000
variable {G : Setup} {W : Wire G} {K : MoulinMajority.Kem}

theorem near_ok (h : Steps) {α fin ver M S A} {win : Goal (layered W) α} {pick : Pick G α} {v : Gains} (sz : Sized K) (hG : G.Ok) (mono : Mono v)
    (c0 : 0 ≤ v.collide 1 (own G M) (1 / 2 ^ 512)) (hv : v.Bounds Threshold.Move.isOracle A) (hb : v.Back Threshold.Move.isOracle A) (hM : Paced A M S)
    (jd : Judges win fin) (bk : Booked fin pick ver M) :
    Near (reach K W win A) ((gameLate ver).chance ((reduction K W fun a d => lastBy pick a d).run A)) (rootTerm' v G (own G M) M)
      (addedTerm' v G (own G M) M + kemTerm K W win M S A) := by
  have p₁ : (0 : ℝ) ≤ secrets G M ^ 2 / 2 ^ 513 := frac (sq_nonneg _) _
  have p₂ : (0 : ℝ) ≤ M * G.n / 2 ^ 256 := frac (by positivity) _
  have p₃ : (0 : ℝ) ≤ 2 ^ 17 * M ^ 2 / 2 ^ 256 := frac (mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _)) _
  have p₄ : (0 : ℝ) ≤ 2 ^ 8 * M ^ 2 * G.n / 2 ^ 512 := frac (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _)) (Nat.cast_nonneg _)) _
  have p₅ : (0 : ℝ) ≤ (2 ^ 8 * S : ℕ) * (M * G.n : ℝ) := by positivity
  have e₈ : (9 : ℝ) * secrets G M ^ 2 / 2 ^ 513 = 9 * (secrets G M ^ 2 / 2 ^ 513) := mul_div_assoc ..
  have F0 : (0 : ℝ) ≤ (2 ^ 8 * S : ℕ) * G.n * K.fail := mul_nonneg (by positivity) (fail_nonneg K)
  obtain ⟨-, -, a₃, a₄⟩ := mono.hide _ _ (secrets G M / 2 ^ 512) _ (le_refl (own G M)) (frac (Nat.cast_nonneg _) _) le_rfl
  obtain ⟨-, -, d₃, d₄⟩ := mono.hide _ _ (1 / 2 ^ 256) _ (le_refl (own G M)) (frac zero_le_one _) le_rfl
  obtain ⟨-, -, b₃, b₄⟩ := mono.hide _ _ (1 / 2 ^ 384) _ (le_refl (own G M)) (frac zero_le_one _) le_rfl
  obtain ⟨-, -, r₃, r₄⟩ := mono.fresh _ _ M (1 / 2 ^ 384) (le_refl (own G M)) (frac zero_le_one _)
  have n₀ : 0 ≤ advantage K W false win (2 ^ 8 * S) A := abs_nonneg _
  have n₁ : 0 ≤ advantage K W true win (2 ^ 8 * S) A := abs_nonneg _
  obtain ⟨ε, hε, me⟩ := h.masses G K sz
  have M0 : (0 : ℝ) ≤ meanR (unif (Party G → Dig)) ε := ENNReal.toReal_nonneg
  obtain ⟨un, sv, c₁, c₂, c₃, e, f, l₁, l₂, l₃, l₄, pl, g₁, b₁, g₂, dr, g₃⟩ := h.passing G K W α fin A M S v hG hM hv hb
  have S0 : (0 : ℝ) ≤ (2 ^ 8 * S : ℕ) * (2 * e) * G.n * spread K :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two (Nat.cast_nonneg _))) (Nat.cast_nonneg _)) (spread_ge K)
  have ti := tight (m := (2 ^ 8 * S : ℕ)) (Nat.cast_nonneg _) (Nat.cast_nonneg G.n) M0 (spread_ge K) (Nat.cast_nonneg _) (Nat.cast_le.2 l₄) (steps_le G M) me
  have fr := near_front h sz hG mono jd ((h.opens G K W α win fin A jd).trans (h.thinned G K _ (fun y => (sv y).2.1) (fun y => world_named hG _) fun y => (sv y).1))
    l₁ l₂ pl g₁ b₁ g₂ dr
  have bk' := near_mean (e := fun x => ((2 ^ 8 * S : ℕ) * (M * G.n : ℝ)) * ε x) (fun _ => chance_nonneg ..) (fun _ => chance_nonneg ..) (fun x => mul_nonneg p₅ (hε x).1)
    (by linarith) (by linarith) fun x => near_back h (keyData K x) (A := (undress K W α (view K x)).run A) hG mono c0 (un _).1 (un _).2 bk (sv _).2.2 (sv _).2.1
      (hε x).1 (hε x).2 l₃ (g₃ _ _).1 (g₃ _ _).2
  rw [meanR_mul (fun x => (hε x).1) p₅] at bk'
  have M1 := mul_nonneg p₅ M0
  clear un sv pl g₁ b₁ g₂ dr g₃ hv hb hM jd bk
  unfold kemTerm; dsimp only
  generalize 2 ^ 8 * S = m at *
  have u := near_next fr bk' (by linarith) (by linarith) (add_nonneg ENNReal.toReal_nonneg (by linarith))
  refine near_up u ?_ (add_le_add (h.reduced G K W α pick ver A) ?_)
  · unfold rootTerm' rootTerm; linarith
  · clear u fr bk'; unfold addedTerm' addedTerm; linarith
/-- The verdict fin, while few identifiers stand. -/
def only {α} (n T : ℕ) (fin : α → Seats W → X Bool) (a : α) (s : Seats W) : X Bool := (· && decide (Scarce n T s.log)) <$> fin a s
section
variable {α : Type} {n T : ℕ} {fin : α → Seats W → X Bool}
theorem only_yes {f} {s : Seats W} (h : Scarce n T s.log) : only n T fin f s = fin f s := by simp [only, h]
theorem only_no {f} {s : Seats W} (h : ¬ Scarce n T s.log) (o) : fixed o (only n T fin f s) = .pure false := by
  simp only [only, h, decide_false, Bool.and_false, fixed_map]; exact PMF.map_const ..
theorem judges_few {win : Goal (layered W) α} (h : Judges win fin) : Judges (few n T win) (only n T fin) := fun g a c s e st => by
  have := congrArg (PMF.map (· && decide (Scarce n T s.log))) (h g a c s e st)
  rw [← fixed_map, ← fixed_map] at this
  refine Eq.trans (congrArg (fixed g) ?_) (this.trans (congrArg (fixed g) (Hop.via_map ..).symm))
  simp only [few, e, bind_pure_comp, Functor.map_map, Bool.decide_and]
theorem booked_few {pick : Pick G α} {ver M} (room : Space G n T) (lost : ∀ o f s, ¬ (Budget s.log ∧ Capped s.log) → fixed o (fin f s) true = 0)
    (ends : ∀ o f (w : Core.Both W) m, w.Inv m → fixed o (fin f w.S) true ≤ fixed o (ver (pick true f w.d (pubs w.z)) w.z.2) true)
    (same : ∀ d σ d' σ', Core.Numbers.Paired d σ d' σ' → ∀ f,
      ver (pick true f d (σ.1.2.stored.map fun y => (y.1, y.2.1))) σ.1.2 = ver (pick false f d' (σ'.1.2.stored.map fun y => (y.1, y.2.1))) σ'.1.2) :
    Booked (only n T fin) pick ver M := fun _ A hM => by
  refine Core.Wider.books_few (fun o f s d => ?_) (fun o f w m J => ?_) same room hM
  · by_cases h : Scarce n T s.log
    · rw [only_yes h]; exact lost o f s fun u => d ⟨u.1, u.2, h⟩
    · rw [only_no h]; exact PMF.pure_apply_of_ne _ _ nofun
  · by_cases h : Scarce n T w.S.log
    · rw [only_yes h]; exact ends o f w m J
    · rw [only_no h]; exact (PMF.pure_apply_of_ne false true nofun).trans_le zero_le
end
variable {n₁ T : ℕ}
theorem here_few {M} (room : Space G n₁ T) : Booked (W := W) (only n₁ T judgedHere) (passedOn G) either M := by
  refine booked_few room (fun o f s d => ?_) (fun o f w m J => ?_) fun _ _ _ _ h f => ?_
  · obtain ⟨v, -, e⟩ := here_at o s f
    rw [e]; exact PMF.pure_apply_of_ne _ _ fun u => d (of_decide_eq_true u.symm).2.2.2
  · rw [either_at]
    split_ifs with t
    · exact (PMF.coe_le_one _ _).trans_eq (PMF.pure_apply_self _).symm
    refine le_trans ?_ (Core.last_step room.1 o f J)
    obtain ⟨v, e, e'⟩ := here_at o w.S f
    rw [e, e']
    refine pure_le fun u => ⟨u.1, u.2.1, fun ⟨k, S, ts, a, b, c⟩ => u.2.2.1 ⟨k, S, ts, a, b, by_contra fun n => t ?_, c⟩, u.2.2.2⟩
    have held {k} (s : Stored w.S.log k) : ∃ y ∈ w.z.2.stored, y.2.1 = k :=
      let ⟨_, m⟩ := Core.stored_low J s; let ⟨y, my, e⟩ := List.mem_map.1 m; ⟨y, my, congrArg Prod.snd e⟩
    obtain ⟨x, mx, ex⟩ := held u.2.1; obtain ⟨y, my, rfl⟩ := held a
    exact tears _ _ x mx ⟨y, my, ex ▸ b, ex ▸ n⟩
  · rw [either, either, Core.Numbers.same_forged h f, torn_renumbered h.ds.fair h.sr.stored]
theorem exposed_few {M} (room : Space G n₁ T) : Booked (W := W) (only n₁ T sighted) (naming G) (KeyOnly.stock true true) M :=
  booked_few room sighted_lost sighted_ends sighted_same
theorem classical_ok {α fin ver n M S A} {win : Goal (layered W) α} {pick : Pick G α} (sz : Sized K) (hG : G.Ok)
    (a : ∀ i, Law.Calls Threshold.Move.isOracle (A i) n) (hM : Paced A M S) (jd : Judges win fin) (bk : Booked fin pick ver M) :
    reach K W win A ≤ (gameLate ver).chance ((reduction K W fun a d => lastBy pick a d).run A) + (addedTerm' (.counted n) G (own G M) M + kemTerm K W win M S A) := by
  have u := near_ok (steps Solve.reduced) sz hG (mono_counted n) (collide_counted _ _ (by positivity)) ((tools.meets _ _ _ _ _).1 A n a) ((Hop.back.2.1 _ _ _ _ _).1 A n a) hM jd bk
  rw [show rootTerm' (.counted n) G (own G M) M = 0 by simp only [rootTerm', rootTerm, Gains.counted, mul_zero, add_zero], Near, add_zero] at u
  have a₀ := ((mono_counted n).hide _ _ _ _ (le_refl (own G M)) (show (0 : ℝ) ≤ 1 / 2 ^ 256 by positivity) le_rfl).2.2.2
  exact (Real.sqrt_le_sqrt_iff (add_nonneg (chance_nonneg ..) (add_nonneg (add_nonneg (added_nonneg ..) a₀) (kemTerm_nonneg ..)))).1 u
theorem forgery_few {n M S A} (sz : Sized K) (f : Suffices G n₁ T n M) (a : ∀ i, Law.Calls Threshold.Move.isOracle (A i) n) (m : Paced A M S) : let c := n + own G M
    reach K W (few n₁ T forgedHere) A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((unlayer K W).run A)) + fixedPoint c (moves M)) + collision c (moves M) +
      (checkError G + G.maxKeys / 2 ^ 146) + addedTerm' (.counted n) G (own G M) M + kemTerm K W (few n₁ T forgedHere) M S A := by
  intro _
  obtain ⟨room, s, c⟩ := f
  obtain ⟨-, k₂, k₁⟩ := reductionPasses G K W _ (passedOn G) A M room.1 m.1
  rw [add_assoc]
  exact (classical_ok sz room.1 a m (judges_few judges_here) (here_few room)).trans (add_le_add ((either_le _).trans
    (add_le_add (LateNames.unforgeable G _ _ _ ⟨room.1, s, c, k₁ n a, k₂⟩) (LateNames.storedConsistent G _ _ room.1))) le_rfl)
theorem secret_few {n M S A} (pre) (sz : Sized K) (f : Suffices G n₁ T n M) (a : ∀ i, Law.Calls Threshold.Move.isOracle (A i) n) (m : Paced A M S) : let c := n + own G M
    reach K W (few n₁ T (exposed W)) A ≤ loss G (fun κ => resigned G ((exposing K W).run A) pre κ + fixedPoint c (moves M)) + addedTerm' (.counted n) G (own G M) M +
      kemTerm K W (few n₁ T (exposed W)) M S A := by
  intro _
  obtain ⟨room, s, c⟩ := f
  obtain ⟨-, k₂, k₁⟩ := reductionPasses G K W _ (naming G) A M room.1 m.1
  rw [add_assoc]
  refine (classical_ok sz room.1 a m (judges_few judges_exposed) (exposed_few room)).trans (add_le_add ?_ le_rfl)
  have e0 (a b : ℕ) : (0 : ℝ) ≤ fixedPoint a b := by unfold fixedPoint; positivity
  exact (LateNames.secret.1 G _ _ _ ⟨room.1, s, c, k₁ n a, k₂⟩ true).1.trans (bound_finder (e := fixedPoint (n + own G M) (moves M)) _ (e0 _ _) fun _ => Forms.recover_le _ pre)
theorem forgery_few_under {n d k m M S A} (sz : Sized K) (f : Suffices G n₁ T (3 * (n + d + k) + m) M) : let v := (Gains.quantum n d k).under (· + 2) m
    v.Bounds Threshold.Move.isOracle A → v.Back Threshold.Move.isOracle A → Paced A M S → let N := moves M + 2; let c := own G M
    Near (reach K W (few n₁ T forgedHere) A) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((unlayer K W).run A)) +
      v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146)) (rootTerm' v G c M)
      (addedTerm' v G c M + kemTerm K W (few n₁ T forgedHere) M S A) := by
  intro v hv hb hM N c
  refine near_up (near_ok (steps Solve.reduced) sz f.1.1 (mono_relayed n d k m) (collide_relayed _ _ _ _ _ (by positivity)) hv hb hM (judges_few judges_here) (here_few f.1)) le_rfl
    (add_le_add ((either_le _).trans (add_le_add ?_ (LateNames.storedConsistent G _ _ f.1.1))) le_rfl)
  rw [← KeyOnly.bound_eqLate]
  obtain ⟨hv', hS, -⟩ := reductionPasses G K W _ (passedOn G) A M f.1.1 hM.1
  exact (late_relayed f.1.1 f.2.1 f.2.2 (hv' _ hv) hS false).2
theorem secret_few_under {n d k m M S A} (pre) (sz : Sized K) (f : Suffices G n₁ T (3 * (n + d + k) + m) M) : let v := (Gains.quantum n d k).under (· + 2) m
    v.Bounds Threshold.Move.isOracle A → v.Back Threshold.Move.isOracle A → Paced A M S → let N := moves M + 2; let c := own G M
    Near (reach K W (few n₁ T (exposed W)) A) (loss G fun κ => resigned G ((exposing K W).run A) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
      (rootTerm' v G c M) (addedTerm' v G c M + kemTerm K W (few n₁ T (exposed W)) M S A) := by
  intro v hv hb hM N c
  refine near_up (near_ok (steps Solve.reduced) sz f.1.1 (mono_relayed n d k m) (collide_relayed _ _ _ _ _ (by positivity)) hv hb hM (judges_few judges_exposed) (exposed_few f.1)) le_rfl
    (add_le_add ?_ le_rfl)
  obtain ⟨hv', hS, -⟩ := reductionPasses G K W _ (naming G) A M f.1.1 hM.1
  have s0 : 0 ≤ v.search 1 (c + 4096 * N) (1 / 2 ^ 512) := (le_max_left ..).trans (search_relayed n d k m (by positivity) le_rfl)
  exact (late_relayed f.1.1 f.2.1 f.2.2 (hv' _ hv) hS true).1.trans (bound_finder _ s0 fun _ => Forms.recover_le _ pre)
end MoulinMajority.Sealed.OnBytes.Moves.RealKem
