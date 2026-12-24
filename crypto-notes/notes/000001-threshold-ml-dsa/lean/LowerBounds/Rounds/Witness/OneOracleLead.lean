import LowerBounds.Rounds.Witness.OneOracleChances
/-! # Control: the coordinator alone hashes

Hosts 1 and 2 hold additive shares of a stock key, as in `shares`, but host 0 hashes the point and sends the challenge
with its request. The signers answer the challenge times their share and make no call. The protocol meets the premises
of `OneOracle65`. Each birthday forger has empty lists and never wins, so the claim needs its first branch. That branch
holds: the forger with guess 0 sends the challenge of another message, and wins almost surely. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Function Finset LowerBounds.Oracle Fips204
attribute [local irreducible] challenges Key.pk restOf times wZero inKey inDigest inPoint inStream Answer.first chalAt add
variable {ℓ nb : ℕ} (hℓ : 1952 ≤ ℓ) (k : Key) (X₀ : Xof) (b : Bound) (c₀ : Chal)

/-- One round in which host 0 finds the challenge. It asks again at each tick until both answers are in. -/
def lead (nb : ℕ) : Signer 3 ℓ nb (Fin 5 → Fin 256 → Common.Fq) (Vector Rq 5 × Option (Str 48 × Bytes))
    (Str 48 × Chal × Vector Rq 5) where
  G := ⊤
  connected := SimpleGraph.connected_top
  coord := 0
  setup := (shares hℓ k X₀ b c₀ nb).setup
  step M h s box :=
    if h = 0 then
      match box 1, box 2 with
      | some a, some a' => .ret ((s.1, some (a.1, restOf (add a.2.2 a'.2.2))), fun _ => none)
      | _, _ => .ask () (inKey hℓ k.pk) fun a => .ask () (inDigest hℓ M a) fun e => .ask () (inPoint hℓ wZero e) fun y =>
        .ask () (inStream hℓ y) fun u => .ret (s, fun _ => some (y.first 48, chalAt X₀ b c₀ y u, s.1))
    else .ret (s, fun g => if g = 0 then (box 0).map fun a => (a.1, a.2.1, times a.2.1 s.1) else none)
  out s := s.2

theorem lead_tree (M : Str 64) (st : Fin 3 → Vector Rq 5 × Option (Str 48 × Bytes)) (A : ℕ → Fin 3 → Prop)
    (hA : A = (lead hℓ k X₀ b c₀ nb).net.Useful 2 ∨ A = fun _ _ => True) :
    (lead hℓ k X₀ b c₀ nb).session M A st 2 =
      .ask 0 (inKey hℓ k.pk) fun a => .ask 0 (inDigest hℓ M a) fun e => .ask 0 (inPoint hℓ wZero e) fun y =>
      .ask 0 (inStream hℓ y) fun u =>
      .ask 0 (inKey hℓ k.pk) fun a' => .ask 0 (inDigest hℓ M a') fun e' => .ask 0 (inPoint hℓ wZero e') fun y' =>
      .ask 0 (inStream hℓ y') fun _ =>
        .ret (some (y.first 48,
          restOf (add (times (chalAt X₀ b c₀ y u) (st 1).1) (times (chalAt X₀ b c₀ y u) (st 2).1)))) := by
  rcases hA with rfl | rfl <;>
  simp [Signer.session, Network.upTo, Network.tick, Network.wakes, Network.inbox, Network.Useful, lead,
    Signer.net, Tree.all, Tree.bind, Oracle.Tree.map, Tree.relabel, SimpleGraph.dist_top, Fin.exists_fin_succ] <;>
  rfl

theorem shares_sum (c : Chal) (ω) (O : Input ℓ → Answer nb) :
    add (times c ((((lead hℓ k X₀ b c₀ nb).setup ω).run O).1.2 1).1)
      (times c ((((lead hℓ k X₀ b c₀ nb).setup ω).run O).1.2 2).1) = times c (modq k.s1) := by
  rw [times_add, ← share_add (share ω) (modq k.s1)]
  rfl

theorem lead_run (M : Str 64) (ω) (O : Input ℓ → Answer nb) :
    ((lead hℓ k X₀ b c₀ nb).session M (fun _ _ => True) (((lead hℓ k X₀ b c₀ nb).setup ω).run O).1.2 2).run O =
      some (sigOf k X₀ b c₀ O M) := by
  rw [lead_tree hℓ k X₀ b c₀ M _ _ (Or.inr rfl), sigOf, digest_eq hℓ, points_eq hℓ, ← chalAt_eq hℓ]
  simp only [Tree.run, shares_sum]

/-- Eight calls in a session, all by the coordinator. -/
theorem lead_bounded : (lead hℓ k X₀ b c₀ nb).Bounded X₀ (plain wZero _) 2 1 8 8 1 := by
  refine ⟨fun _ _ => ⟨by simp [lead, shares, Tree.tr], by simp [lead, shares, Tree.run]⟩, fun s M O =>
    ⟨by rw [lead_tree hℓ k X₀ b c₀ M _ _ (Or.inr rfl)]; simp [Tree.tr],
      by rw [lead_tree hℓ k X₀ b c₀ M _ _ (Or.inl rfl)]; simp [Tree.tr], fun F hF => ?_⟩⟩
  have h0 : (0 : Fin 3) ∉ F := fun h => by simpa [lead] using (mem_powersetCard.1 hF).1 h
  rw [lead_tree hℓ k X₀ b c₀ M _ _ (Or.inl rfl)]
  simp [Tree.tr, h0]

/-- The forger with guess 0 outputs the signature on the second message. -/
theorem lead_redirect (h48 : 48 ≤ nb) (M M' : Str 64) (ω) (O : Input ℓ → Answer nb) :
    redirect (· ≠ (0 : Fin 3)) (points O (digest (shake X₀ O) k.pk M)) (points O (digest (shake X₀ O) k.pk M')) 0
      (onRow (digest (shake X₀ O) k.pk M) (points O) (expose O ((lead hℓ k X₀ b c₀ nb).session M
        ((lead hℓ k X₀ b c₀ nb).net.Useful 2) (((lead hℓ k X₀ b c₀ nb).setup ω).run O).1.2 2))) =
      some (sigOf k X₀ b c₀ O M') := by
  rw [lead_tree hℓ k X₀ b c₀ M _ _ (Or.inl rfl), digest_eq hℓ k.pk X₀ O M]
  simp only [expose, point_key, point_digest, point_point, point_stream, onRow, if_true, redirect, ne_eq,
    not_true_eq_false, if_false, pinned, shares_sum, chalAt_eq hℓ, first_splice _ _ h48, sigOf]

variable {X₀ b k} (hA : expandA ml65 X₀ b k.rho = some k.A) (h1 : 221 ≤ b.ball) (h2 : b.ball ≤ nb)
include hA h1 h2

theorem lead_signs : 1 - 1 / 2 ^ 340 ≤ (lead hℓ k X₀ b c₀ nb).signs X₀ b c₀ (plain wZero _) 2 1 := by
  refine (shares_signs hℓ hA c₀ h1 h2).trans (pr_mono ?_)
  rintro ⟨M, ω, O⟩ ⟨σ, hσ, hacc, w, hw, -⟩
  have e := (shares_full hℓ k X₀ b c₀ M _ O).2.trans (shares_run hℓ k X₀ b c₀ M ω O)
  obtain rfl : sigOf k X₀ b c₀ O M = σ := Option.some.inj (e.symm.trans hσ)
  refine ⟨_, lead_run hℓ k X₀ b c₀ M ω O, hacc, w, hw, fun F hF ⟨x, hx, hxF, _⟩ => ?_⟩
  have h0 : (0 : Fin 3) ∉ F := fun h => by simpa [lead] using (mem_powersetCard.1 hF).1 h
  rw [lead_tree hℓ k X₀ b c₀ M _ _ (Or.inl rfl)] at hx
  simp only [Tree.tr, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hxF h0

/-- **The forger with guess 0 wins**, unless the two messages agree or SampleInBall runs out of its stream. -/
theorem lead_guess : 1 - (1 / 2 ^ 512 + 1 / 2 ^ 340) ≤ (lead hℓ k X₀ b c₀ nb).guess X₀ b 2 0 := by
  let E : Str 64 × Str 64 × (Fin 5 → Fin 256 → Common.Fq) × (Input ℓ → Answer nb) → Prop := fun x => x.2.1 = x.1 ∨
    sampleInBall ml65 (shake X₀ x.2.2.2) b (points x.2.2.2 (digest (shake X₀ x.2.2.2) k.pk x.2.1) wZero).1 = none
  have c64 : (Fintype.card (Str 64) : ℝ) = 2 ^ 512 := by
    rw [show Fintype.card (Str 64) = 256 ^ 64 by simp [Str, card_vector], Nat.cast_pow, Nat.cast_ofNat,
      show (256 : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
  have bad : pr E ≤ 1 / 2 ^ 512 + 1 / 2 ^ 340 := by
    refine (pr_or_le _ _).trans (add_le_add ?_ ?_)
    · rw [pr_eq, avg_prod]
      refine avg_le fun M => ?_
      rw [avg_fst fun M' : Str 64 => ind (M' = M), ← c64]
      simpa [eq_comm] using (avg_single M fun _ => (1 : ℝ)).le
    · rw [pr_eq, avg_prod]
      refine avg_le fun M => ?_
      rw [avg_prod]
      refine avg_le fun M' => ?_
      rw [avg_prod]
      exact avg_le fun _ => runs_out_point hℓ k.pk h1 h2 _ M'
  refine le_trans (le_of_le_of_eq (sub_le_sub_left bad 1) (pr_not E).symm) (pr_mono ?_)
  rintro ⟨M, M', ω, O⟩ hs
  obtain ⟨hne, hs⟩ := not_or.1 hs
  exact ⟨_, lead_redirect hℓ k X₀ b c₀ (by omega) M M' ω O, hne, List.not_mem_nil,
    accept_of_valid X₀ O hℓ b c₀ k.pk M' _ ⟨_, sigOf_lands hA c₀ O M'⟩ hs⟩

omit hA h1 h2 in
/-- **No birthday forger wins**: its lists are empty, since no signer makes a call. -/
theorem lead_success (F : Finset (Fin 3)) (hF : F ∈ (lead hℓ k X₀ b c₀ nb).sets 1) (m m' : ℕ) :
    (lead hℓ k X₀ b c₀ nb).success X₀ b c₀ (plain wZero _) 2 F m m' = 0 := by
  have h0 : (0 : Fin 3) ∉ F := fun h => by simpa [lead] using (mem_powersetCard.1 hF).1 h
  have empty : ∀ v tr M O, ((lead hℓ k X₀ b c₀ nb).list X₀ b c₀ (plain wZero _) 2 F v tr M).run O = [] := by
    intro v tr M O
    simp only [Signer.list, Tree.run_bind, Tree.run_map, Tree.run_relabel, Tree.run_logged, comp_id]
    refine List.eq_nil_of_length_eq_zero ?_
    rw [List.length_ofFn, List.length_eq_zero_iff, List.filterMap_eq_nil_iff]
    intro e he
    obtain ⟨⟨x, g⟩, hx, rfl⟩ := List.mem_map.1 he
    have hg : g = 0 := by
      by_contra hg
      rw [Signer.session, Tree.tr_map, Network.mem_tr] at hx
      obtain ⟨r, -, hm⟩ := hx
      unfold Network.asks at hm
      split_ifs at hm
      · simp [Signer.net, lead, hg, Tree.tr] at hm
      · simp at hm
    subst hg
    cases asPoint x <;> simp [h0]
  rw [Signer.success, pr_eq]
  refine (congrArg avg (funext fun x => ind_neg ?_)).trans (avg_const 0)
  obtain ⟨Ms, π, ω, O⟩ := x
  rintro ⟨i, u, y, σ, hs, -⟩
  simp [Signer.search, Tree.run_bind, Tree.run_map, Tree.run_all, empty] at hs

set_option exponentiation.threshold 600 in
/-- **The control.** The premises on calls and on signing hold, the first branch of `OneOracle65` holds, and no birthday
forger wins. -/
theorem lead_control :
    let S := lead hℓ k X₀ b c₀ nb
    S.Bounded X₀ (plain wZero _) 2 1 8 8 1 ∧ 0.999 ≤ S.signs X₀ b c₀ (plain wZero _) 2 1 ∧
      (8 + 8 + 4 : ℝ) < 2 ^ 192 * S.guess X₀ b 2 0 ∧
      ∀ F ∈ S.sets 1, ∀ m m', S.success X₀ b c₀ (plain wZero _) 2 F m m' = 0 := by
  refine ⟨lead_bounded hℓ k X₀ b c₀, le_trans (by norm_num) (lead_signs hℓ c₀ hA h1 h2), ?_, lead_success hℓ c₀⟩
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (lead_guess hℓ c₀ hA h1 h2) (by positivity))
  norm_num

end LowerBounds.Rounds.Witness
