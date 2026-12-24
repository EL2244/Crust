import LowerBounds.Reductions.Witness.Plain
/-! # Each term of the bound on shown signatures is needed

One toy signer always answers `false`, and its verifier accepts both bits. One watcher requests a signature and takes the
reply. If the honest side relays the signer, the pair found is the signer's answer and no strong forgery. If it replies
`true`, which the signer never gives, a reduction that forges by itself meets the premises and asks its signer nothing.
If the reduction returns nothing of use, its further term carries all. -/
noncomputable section
namespace LowerBounds.Reductions.Witness
open Common Classical Function
open scoped ENNReal

/-- A signer with one answer. An empty message has no valid signature. -/
abbrev flat : Signer Unit Unit Bool := ⟨pure ((), ()), fun _ _ => pure (some false), fun _ m _ => m ≠ []⟩
/-- The honest side replies `true` to each request. -/
abbrev other : Protocol Unit Bytes (Option Bool) where
  State := Unit
  setup := pure ((), ())
  step _ _ := pure (some true, ())
  request := some
/-- The watcher requests the message `[0]`, and takes the reply. -/
def taker : Watcher Unit Bool Bytes (Option Bool) Unit where
  test _ v := pure (match v with
    | (a :: m, some s) :: _ => some (a :: m, s)
    | _ => none)
  follow _ _ := pure [0]
/-- A reduction that calls nothing and returns `f`. -/
def idle (f : Bytes × Bool) : Reduction Unit Bool Bytes (Option Bool) := fun _ => .ret f

/-- The premises of the claim on shown signatures, for the watcher above and two moves. -/
def Met (P : Protocol Unit Bytes (Option Bool)) (R : Reduction Unit Bool Bytes (Option Bool)) (δ : ℝ≥0∞) : Prop :=
  R.Proves P flat (pure ()) 2 .id (fun _ => δ) ∧ (∃ forge, Forges P flat forge) ∧ taker.test.Fixed ∧ taker.follow.Fixed ∧
    taker.Only flat.valid

theorem met {P : Protocol Unit Bytes (Option Bool)} {R δ} (hP : ∀ x, P.request x = some x)
    (h : R.Proves P flat (pure ()) 2 .id (fun _ => δ)) : Met P R δ := by
  refine ⟨h, ⟨fun _ v => (List.replicate ((v.map (·.1.length)).sum + 1) 0, false), fun k _ v => ⟨by simp, fun e he h => ?_⟩⟩,
    fun _ _ => trivial, fun _ _ => trivial, fun _ v f hf => ?_⟩
  · have h1 := congrArg List.length (Option.some.inj ((hP e.1).symm.trans h))
    have h2 : e.1.length ≤ (v.map (·.1.length)).sum := List.single_le_sum (by simp) _ (List.mem_map.2 ⟨e, he, rfl⟩)
    rw [List.length_replicate] at h1
    omega
  · split at hf
    · cases hf; simp
    · cases hf

theorem finds_one (P : Protocol Unit Bytes (Option Bool)) (s : Bool) (h : ∀ st, P.step [0] st = pure (some s, st)) :
    taker.finds P (pure ()) 2 = 1 := by
  simp only [Watcher.finds, Protocol.chance, chance_eq, mean_bind]
  refine (mean_congr _ fun k _ => ?_).trans (mean_const _ 1)
  simp only [Protocol.play, Watcher.look, taker, Prog.map_eq, Prog.bind_eq, Prog.bind, pure, sample, lazy, h, PMF.pure_bind]
  exact (mean_pure _ _).trans ind_true

theorem forges_le (P : Protocol Unit Bytes (Option Bool)) (A) : P.forges flat (pure ()) 2 A ≤ 1 := by
  rw [Protocol.forges, Protocol.chance, chance_eq]
  exact mean_ind_le_one _ _

theorem idle_strong (f : Bytes × Bool) (B : Unit → WithSigner Bool (Bytes × Bool)) (hB : B () = .ret f) :
    flat.strong flat.valid B = ind (f.1 ≠ []) := by
  simp only [Signer.strong, Signer.run, chance_eq, mean_bind, mean_pure', mean_map, hB]
  exact (mean_pure _ _).trans (by simp)
theorem idle_given (f : Bytes × Bool) : taker.given flat (pure ()) (idle f) = 0 := by
  simp only [Watcher.given, Signer.run, chance_eq, mean_bind, mean_pure', mean_map]
  exact (mean_pure _ _).trans (ind_neg fun ⟨_, h, _⟩ => nomatch h)

/-- **Control: the signer's answers.** The premises hold with no further term, the watcher finds a pair, and the
meta-reduction never wins the strong game. -/
theorem given_needed : Met (relay flat) (fun _ => passOn ([], false) 2 []) 0 ∧ taker.finds (relay flat) (pure ()) 2 = 1 ∧
    flat.strong flat.valid (taker.forger (pure ()) fun _ => passOn ([], false) 2 []) = 0 := by
  refine ⟨met (fun _ => rfl) (passOn_proves _ _ _ _), finds_one _ false fun _ => PMF.pure_map _ _, ?_⟩
  simp only [Signer.strong, Signer.run, chance_eq, mean_bind, mean_pure', mean_map, Watcher.forger, mean_lawWith_map]
  refine (runW_move flat (pure ()) () () taker _ [] 0 [] _ _).trans ((mean_pure _ _).trans ?_)
  refine (runW_sign flat (pure ()) () () taker _ [] [0] _ _).trans ((mean_pure _ _).trans ?_)
  refine (runW_move flat (pure ()) () () taker _ _ 0 _ _ _).trans ((mean_pure _ _).trans ?_)
  exact (mean_pure _ _).trans (ind_neg fun h => h.2 List.mem_cons_self)

/-- **Control: the strong forgery.** The premises hold with no further term, since the reduction forges by itself. The
watcher finds a pair, and the meta-reduction holds no answer of its signer. -/
theorem strong_needed : Met other (idle ([0], true)) 0 ∧ taker.finds other (pure ()) 2 = 1 ∧
    taker.given flat (pure ()) (idle ([0], true)) = 0 :=
  ⟨met (fun _ => rfl) fun A _ => (forges_le _ A).trans (by
    rw [idle_strong ([0], true) _ rfl]; simp [ind]), finds_one _ true fun _ => rfl, idle_given _⟩

/-- **Control: the further term.** With a further term of 1 any reduction meets the premises. The watcher finds a pair,
and both other terms are zero. -/
theorem further_needed : Met other (idle ([], false)) 1 ∧ taker.finds other (pure ()) 2 = 1 ∧
    flat.strong flat.valid (taker.forger (pure ()) (idle ([], false))) = 0 ∧
    taker.given flat (pure ()) (idle ([], false)) = 0 :=
  ⟨met (fun _ => rfl) fun A _ => (forges_le _ A).trans le_add_self, finds_one _ true fun _ => rfl,
    (idle_strong ([], false) _ rfl).trans (ind_neg fun h => h rfl), idle_given _⟩

/-- A watcher that takes an invalid pair at once. -/
def hasty : Watcher Unit Bool Bytes (Option Bool) Unit := ⟨fun _ _ => pure (some ([], false)), fun _ _ => pure []⟩

/-- **Control: valid pairs.** The relay has a plain reduction with no further term. A watcher that takes an invalid pair
meets the other premises and finds its pair with certainty, and both terms of the meta-reduction are zero. -/
theorem valid_needed : Reduction.Proves (fun _ => passOn ([], false) 2 []) (relay flat) flat (pure ()) 2 .id 0 ∧
    (∃ forge, Forges (relay flat) flat forge) ∧ hasty.test.Fixed ∧ hasty.follow.Fixed ∧
    hasty.finds (relay flat) (pure ()) 2 = 1 ∧
    flat.strong flat.valid (hasty.forger (pure ()) fun _ => passOn ([], false) 2 []) = 0 ∧
    hasty.given flat (pure ()) (fun _ => passOn ([], false) 2 []) = 0 := by
  refine ⟨given_needed.1.1, given_needed.1.2.1, fun _ _ => trivial, fun _ _ => trivial, ?_, ?_, ?_⟩
  · simp only [Watcher.finds, Protocol.chance, chance_eq, mean_bind]
    exact (mean_congr _ fun k _ => (mean_pure _ _).trans ind_true).trans (mean_const _ 1)
  · simp only [Signer.strong, Signer.run, chance_eq, mean_bind, mean_pure', mean_map, Watcher.forger, mean_lawWith_map]
    refine (runW_move flat (pure ()) () () hasty _ [] 0 [] _ _).trans ((mean_pure _ _).trans ?_)
    exact (mean_pure _ _).trans (ind_neg fun h => h.1 rfl)
  · simp only [Watcher.given, Signer.run, chance_eq, mean_bind, mean_pure', mean_map]
    refine (runW_move flat (pure ()) () () hasty _ [] 0 [] _ _).trans ((mean_pure _ _).trans ?_)
    exact (mean_pure _ _).trans (ind_neg fun ⟨_, _, h⟩ => nomatch h)

end LowerBounds.Reductions.Witness
