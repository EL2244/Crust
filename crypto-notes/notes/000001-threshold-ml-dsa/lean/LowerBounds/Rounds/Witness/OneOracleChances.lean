import LowerBounds.Rounds.Witness.OneOracleShares
import LowerBounds.Rounds.Proof.OneOracleTables
import LowerBounds.Rounds.Proof.OneOracleFamily
/-! # The chances of that protocol

It signs unless SampleInBall runs out of its stream, and a forger with a guess wins only if two digests or two hash
values agree. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Function Finset LowerBounds.Oracle Fips204
attribute [local irreducible] challenges Key.pk restOf times wZero inKey inDigest inPoint inStream Answer.first request chalAt add

/-- The value of a uniform table at one point is uniform. -/
theorem avg_point {M W Y : Type} [Fintype M] [Fintype W] [Fintype Y] [Nonempty Y] (i : Fintype (M → W → Y)) (μ : M)
    (x : W) (f : Y → ℝ) : @avg _ i (fun H => f (H μ x)) = avg f := by
  obtain rfl : i = Pi.instFintype := Subsingleton.elim _ _
  rw [avg_eval μ fun R : W → Y => f (R x), avg_eval x f]

/-- Its values in two rows agree with chance one over the number of values. -/
theorem avg_agree {M W Y : Type} [Fintype M] [Fintype W] [Fintype Y] [Nonempty Y] (i : Fintype (M → W → Y)) {μ μ' : M}
    (h : μ ≠ μ') (x : W) : @avg _ i (fun H => ind (H μ x = H μ' x)) = 1 / Fintype.card Y := by
  obtain rfl : i = Pi.instFintype := Subsingleton.elim _ _
  rw [avg_update μ']
  refine (congrArg avg (funext fun H => ?_)).trans (avg_const _)
  simp only [update_self, update_of_ne h]
  rw [avg_eval x fun y => ind (H μ x = y)]
  simpa using avg_single (H μ x) fun _ => (1 : ℝ)

/-- Two of several uniform values agree with the same chance. -/
theorem avg_pair {Y : Type} [Fintype Y] [Nonempty Y] (i : Fintype (Bool → Y)) :
    @avg _ i (fun ν => ind (ν false = ν true)) = 1 / Fintype.card Y := by
  obtain rfl : i = Pi.instFintype := Subsingleton.elim _ _
  rw [avg_update true]
  refine (congrArg avg (funext fun ν => ?_)).trans (avg_const _)
  simp only [update_self, update_of_ne Bool.false_ne_true]
  simpa using avg_single (ν false) fun _ => (1 : ℝ)

/-- A run in which only honest parties query is not redirected. -/
theorem redirect_run {L X Y O : Type} (hon : L → Prop) (R R' : X → Y) (t : ℕ) :
    ∀ P : Tree L X Y O, (∀ e ∈ P.tr R, hon e.2) → redirect hon R R' t P = P.run R
  | .ret _, _ => by cases t <;> rfl
  | .ask l x k, h => by
    have hl : hon l := h (x, l) (by simp [Tree.tr])
    have := redirect_run hon R R' t (k (R x)) fun e he => h e (by simp [Tree.tr, he])
    cases t <;> simpa [redirect, hl, Tree.run] using this

theorem onRow_own {L M W Y O : Type} (μ : M) (H : M → W → Y) (P : Tree L (M × W) Y O) :
    (onRow μ H P).run (H μ) = P.run (uncurry H) ∧
      ∀ e ∈ (onRow μ H P).tr (H μ), ∃ e' ∈ P.tr (uncurry H), e'.2 = e.2 := by
  rw [run_onRow, tr_onRow, update_eq_self]
  refine ⟨rfl, fun e he => ?_⟩
  obtain ⟨e', h, rfl⟩ := List.mem_map.1 he
  exact ⟨e', (List.mem_filter.1 h).1, rfl⟩

variable {ℓ nb : ℕ} (hℓ : 1952 ≤ ℓ) {X₀ : Xof} {b : Bound} (pk : Pk)
include hℓ

theorem digest_merge (Bk : Input ℓ → Answer nb) (H : Str 64 → W1 → Str 48) (M : Str 64) :
    digest (shake X₀ (merge Bk H)) pk M = digest (shake X₀ Bk) pk M := by
  rw [digest_eq hℓ, digest_eq hℓ]
  simp only [merge, point_key, point_digest]

/-- The hash value at the point of a message runs out of its stream with chance at most $2^{-340}$. -/
theorem runs_out_point (h1 : 221 ≤ b.ball) (h2 : b.ball ≤ nb) (w : W1) (M : Str 64) :
    avg (fun O : Input ℓ → Answer nb => ind (sampleInBall ml65 (shake X₀ O) b
      (points O (digest (shake X₀ O) pk M) w).1 = none)) ≤ 1 / 2 ^ 340 := by
  have he : Injective fun y : Str 48 => (⟨y.1, by rw [y.2]; omega⟩ : Input ℓ) := fun y y' h =>
    List.Vector.eq _ _ (congrArg (fun x : Input ℓ => x.1) h)
  rw [avg_merge (by omega) (by omega)]
  simp only [points_merge (show 832 ≤ ℓ by omega) (show 48 ≤ nb by omega), digest_merge hℓ pk,
    sib_shake X₀ _ (show 48 ≤ ℓ by omega), streamsOf_merge]
  have e : ∀ Bk : Input ℓ → Answer nb, _ = _ := fun Bk => avg_point inferInstance (digest (shake X₀ Bk) pk M) w
    fun y : Str 48 => ind (sampleInBall ml65 (withStream X₀ (streamsOf Bk)) b y.1 = none)
  rw [congrArg avg (funext e), avg_comm]
  refine avg_le fun y => ?_
  rw [← pr_eq]
  simp only [streamsOf_eq (show 48 ≤ ℓ by omega)]
  exact (pr_comp_inj he fun G => sampleInBall ml65 (withStream X₀ G) b y.1 = none).trans_le
    (runs_out_proof X₀ b nb y h1 h2)

/-- The hash values at the points of two messages agree with chance at most $2^{-383}$. -/
theorem points_agree (h64 : 64 ≤ nb) (w : W1) {M M' : Str 64} (hM : M ≠ M') :
    avg (fun O : Input ℓ → Answer nb => ind (points O (digest (shake X₀ O) pk M) w =
      points O (digest (shake X₀ O) pk M') w)) ≤ 1 / 2 ^ 512 + 1 / 2 ^ 384 := by
  have c64 : (Fintype.card (Str 64) : ℝ) = 2 ^ 512 := by
    rw [show Fintype.card (Str 64) = 256 ^ 64 by simp [Str, card_vector], Nat.cast_pow, Nat.cast_ofNat,
      show (256 : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
  have c48 : (Fintype.card (Str 48) : ℝ) = 2 ^ 384 := by
    rw [card_str48, Nat.cast_pow, Nat.cast_ofNat, show (256 : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
  let Ms : Bool → Str 64 := fun i => bif i then M' else M
  have hMs : Injective Ms := by
    rintro (_ | _) (_ | _) h
    exacts [rfl, absurd h hM, absurd h.symm hM, rfl]
  have dig : avg (fun O : Input ℓ → Answer nb => ind (digest (shake X₀ O) pk M = digest (shake X₀ O) pk M')) ≤
      1 / 2 ^ 512 := by
    have := avg_plant hℓ h64 (fun _ => pk) (fun _ => []) (fun _ _ _ => ⟨rfl, rfl⟩) Ms hMs
      fun O => digest (shake X₀ O) pk (Ms false) = digest (shake X₀ O) pk (Ms true)
    simp only [List.not_mem_nil, false_imp_iff, implies_true, true_and, digest_plant hℓ h64 X₀ _ pk Ms _ hMs] at this
    refine (this.trans ?_).le
    rw [avg_pair, avg_const, c64]
  rw [avg_merge (by omega) (by omega)]
  simp only [points_merge (show 832 ≤ ℓ by omega) (show 48 ≤ nb by omega), digest_merge hℓ pk]
  refine le_trans (avg_mono (g := fun Bk => ind (digest (shake X₀ Bk) pk M = digest (shake X₀ Bk) pk M') +
    1 / 2 ^ 384) fun Bk => ?_) (by rw [avg_add, avg_const]; exact add_le_add dig le_rfl)
  by_cases h : digest (shake X₀ Bk) pk M = digest (shake X₀ Bk) pk M'
  · rw [ind_pos h]
    exact (avg_le fun _ => ind_le_one).trans (le_add_of_nonneg_right (by positivity))
  · rw [ind_neg h, zero_add, avg_agree _ h, c48]

variable {k : Key} (hA : expandA ml65 X₀ b k.rho = some k.A) (c₀ : Chal)
include hA

omit hℓ in
theorem sigOf_lands (O : Input ℓ → Answer nb) (M : Str 64) : (ballFmt (shake X₀ O) b c₀ k.pk.1).Lands
    (points O (digest (shake X₀ O) k.pk M)) (some (sigOf k X₀ b c₀ O M)) wZero :=
  ⟨_, rfl, commit_zero k (X := shake X₀ O) hA c₀ _⟩

/-- The protocol signs with chance at least $1 - 2^{-340}$, and each coalition can move the signature. -/
theorem shares_signs (h1 : 221 ≤ b.ball) (h2 : b.ball ≤ nb) :
    1 - 1 / 2 ^ 340 ≤ (shares hℓ k X₀ b c₀ nb).signs X₀ b c₀ (plain wZero _) 2 1 := by
  have bad : pr (fun x : Str 64 × (Fin 5 → Fin 256 → Common.Fq) × (Input ℓ → Answer nb) =>
      sampleInBall ml65 (shake X₀ x.2.2) b (points x.2.2 (digest (shake X₀ x.2.2) k.pk x.1) wZero).1 = none) ≤
      1 / 2 ^ 340 := by
    rw [pr_eq, avg_prod]
    refine avg_le fun M => ?_
    rw [avg_prod]
    exact avg_le fun _ => runs_out_point hℓ k.pk h1 h2 _ M
  have good := pr_not fun x : Str 64 × (Fin 5 → Fin 256 → Common.Fq) × (Input ℓ → Answer nb) =>
      sampleInBall ml65 (shake X₀ x.2.2) b (points x.2.2 (digest (shake X₀ x.2.2) k.pk x.1) wZero).1 = none
  refine le_trans (le_of_le_of_eq (sub_le_sub_left bad 1) good.symm) (pr_mono ?_)
  rintro ⟨M, ω, O⟩ hs
  have hl := sigOf_lands hA c₀ O M
  have hacc : Accepts (shake X₀ O) b k.pk M (sigOf k X₀ b c₀ O M) :=
    accept_of_valid X₀ O hℓ b c₀ k.pk M _ ⟨_, hl⟩ hs
  obtain ⟨w, hw, -⟩ := has_point_proof _ _ _ _ _ _ _ hacc
  obtain ⟨z, e1, e2⟩ := tie_lands X₀ O hℓ b c₀ k.pk M _ ⟨w, commitmentOf_length b hw⟩ hacc hw
  obtain ⟨e3, rfl⟩ := Prod.mk.inj (Option.some.inj e1)
  rw [← e3] at e2
  have e4 : wZero = ⟨w, commitmentOf_length b hw⟩ :=
    Option.some.inj ((commit_zero k (X := shake X₀ O) hA c₀ _).symm.trans e2)
  refine ⟨sigOf k X₀ b c₀ O M, (shares_full hℓ k X₀ b c₀ M _ O).2.trans (shares_run hℓ k X₀ b c₀ M ω O), hacc, wZero,
    hw.trans (congrArg (fun x : W1 => some x.1) e4.symm), fun F _ _ => ⟨(), if_pos rfl, commit_zero k hA c₀ _⟩⟩

/-- A forger with a guess finds no query of the coordinator to redirect, and wins with chance at most $2^{-383}$. -/
theorem shares_guess (h64 : 64 ≤ nb) (t : ℕ) : (shares hℓ k X₀ b c₀ nb).guess X₀ b 2 t ≤ 1 / 2 ^ 512 + 1 / 2 ^ 384 := by
  have bound : pr (fun x : Str 64 × Str 64 × (Fin 5 → Fin 256 → Common.Fq) × (Input ℓ → Answer nb) => x.1 ≠ x.2.1 ∧
      points x.2.2.2 (digest (shake X₀ x.2.2.2) k.pk x.1) wZero =
        points x.2.2.2 (digest (shake X₀ x.2.2.2) k.pk x.2.1) wZero) ≤ 1 / 2 ^ 512 + 1 / 2 ^ 384 := by
    rw [pr_eq, avg_prod]
    refine avg_le fun M => ?_
    rw [avg_prod]
    refine avg_le fun M' => ?_
    rw [avg_prod]
    refine avg_le fun _ => ?_
    by_cases h : M = M'
    · exact avg_le fun _ => (ind_neg fun e => e.1 h).trans_le (by positivity)
    · exact (avg_mono fun _ => ind_mono And.right).trans (points_agree hℓ k.pk h64 _ h)
  refine le_trans (pr_mono ?_) bound
  rintro ⟨M, M', ω, O⟩ ⟨σ, hσ, hne, -, hacc⟩
  rw [redirect_run, (onRow_own _ _ _).1, run_expose, merge_points, shares_run] at hσ
  · obtain rfl := Option.some.inj hσ
    obtain ⟨x, z, e1, e2⟩ := tie_valid X₀ O hℓ b c₀ k.pk M' _ hacc
    obtain ⟨e3, rfl⟩ := Prod.mk.inj (Option.some.inj e1)
    rw [← e3] at e2
    obtain rfl : wZero = x := Option.some.inj ((commit_zero k (X := shake X₀ O) hA c₀ _).symm.trans e2)
    exact ⟨hne.symm, e3⟩
  · intro e he
    obtain ⟨e', h1, h0⟩ := (onRow_own _ _ _).2 e he
    rw [tr_expose, merge_points, shares_useful] at h1
    rw [← h0]
    obtain ⟨e'', h2, h3⟩ := List.mem_filterMap.1 h1
    obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 h3
    simp only [Tree.tr, List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [shares]

end LowerBounds.Rounds.Witness
