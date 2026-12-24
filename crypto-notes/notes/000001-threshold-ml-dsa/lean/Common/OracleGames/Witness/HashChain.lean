import Common.OracleGames.Proof.HashChainTop
import Common.Prog
import Common.Oracle
/-! # A witness and controls for the bound on HashChain

A value is a pair of numbers below 32, and its head is the first. In the game pair, the point none lies in part 0 and
names the heads in N. A witness holds an entry (none, y) and an entry at the point some y whose head lies in S. The
player follow looks at none and then at the point that the answer names. Of the conditions, spread alone reads γ, few
alone reads ν, rare alone reads ε, parts alone reads R, rest alone reads l, and few and linked alone read the names. So a
game that meets Ok at other numbers or names meets the other conditions.

The proof of Counted uses neither one nor rest, and so not l. It uses R only to say that each part has a share of at
most ε. The conditions one and rest, the size l and the number of parts serve the quantum bound that Quantum.Statement.HashChainRules
states, so no control here shows that they are needed. No control covers the first half of last.
Common.OracleGames.Witness.HashChainRelay has the witness and the controls for the rule Resists. -/
noncomputable section
namespace Common.HashChain.Wit
open Classical Function Finset
open scoped ENNReal

abbrev Val := Fin 32 × Fin 32
def pair (S N : Finset (Fin 32)) : Game Unit (Option Val) Val (Fin 32) :=
  ⟨.pure (), Prod.fst, fun _ x => if x = none then some 0 else none, fun _ x => if x = none then N else ∅,
    fun _ D x => x = none ∧ ∃ y y', y'.1 ∈ S ∧ D = {(none, y), (some y, y')}⟩
def follow : Unit → Prog (Probe (Option Val)) (fun _ => Val) Unit := fun _ =>
  .ask (.look none) fun y => .ask (.look (some y)) fun _ => .ret ()
/-- The bound of Counted at two calls, one of them in a part. -/
def bound (ν : ℕ) (γ ε : ℝ) : ℝ := (1 : ℕ) * ε + (ν + 1) * (2 : ℕ) ^ 2 * γ
def small : Sizes := ⟨1, 1, 1, 1 / 32, fun _ => 1 / 32⟩
/-- The game meets Ok with a witness of two entries with unequal heads. follow meets the counts. It wins with a chance
above 1/32, which two equal heads alone give, under a bound of 9/32. -/
def Witness : Prop := (pair {0} {0}).Ok small ∧
  (∃ D, (pair {0} {0}).wit () D none ∧ D.card = 2 ∧ ¬ Clash Prod.fst D) ∧ Law.Calls (fun _ => true) (follow ()) 2 ∧
  Law.Calls (fun c => ((pair {0} {0}).part () c.point).isSome) (follow ()) 1 ∧
  1 / 32 < chance (pair {0} {0}) follow ∧ bound 1 (1 / 32) (1 / 32) = 9 / 32
/-- With all heads in S, the game meets Ok at ν = 32 if none names all heads. The bound at ν = 0 fails for that game,
where few fails, and for the game with no names, where few holds and linked fails. -/
def NeedsNames : Prop := (pair univ univ).Ok ⟨1, 1, 32, 1 / 32, fun _ => 1 / 32⟩ ∧
  bound 0 (1 / 32) (1 / 32) < chance (pair univ univ) follow ∧
  (∀ w x, ((pair univ ∅).names w x).card ≤ 0) ∧ bound 0 (1 / 32) (1 / 32) < chance (pair univ ∅) follow
/-- A game whose head is constant and that has no witness, and a game in which each entry at none is a witness. -/
def flat : Game Unit (Option Val) Val Unit := ⟨.pure (), fun _ => (), fun _ _ => none, fun _ _ => ∅, fun _ _ _ => False⟩
def sure : Game Unit (Option Val) Val (Fin 32) :=
  ⟨.pure (), Prod.fst, fun _ x => if x = none then some 0 else none, fun _ _ => ∅, fun _ D x => x = none ∧ ∃ y, D = {(none, y)}⟩
/-- flat meets Ok at γ = 1 and breaks the bound at γ = 1/32. sure meets Ok at ε = 1 and breaks the bound at ε = 1/32. -/
def NeedsShares : Prop := flat.Ok ⟨1, 0, 0, 1, fun _ => 0⟩ ∧ bound 0 (1 / 32) 0 < chance flat follow ∧
  sure.Ok ⟨1, 0, 0, 1 / 32, fun _ => 1⟩ ∧ bound 0 (1 / 32) (1 / 32) < chance sure follow
/-- At R = 0 no share is capped, so Counted would take ε = 0. sure then fails parts alone, by NeedsShares, and breaks the
bound. With no point in a part, sure breaks the same bound and fails the second half of last alone. The third part gives
the first half of last, rest and linked, the fourth gives spread, few and parts, and one and rare then ask nothing. -/
def NeedsParts : Prop := let loose := { sure with part := fun _ _ => none }
  bound 0 (1 / 32) 0 < chance sure follow ∧ bound 0 (1 / 32) 0 < chance loose follow ∧
    (∀ w D x, loose.wit w D x → (∃ y, (x, y) ∈ D) ∧ D.card ≤ 1 ∧ ∀ a ∈ D, a.1 = x) ∧
    ({ loose with wit := fun _ _ _ => False } : Game ..).Ok ⟨0, 1, 0, 1 / 32, fun _ => 0⟩

theorem share_le (A : Set Val) (s : Finset Val) (h : ∀ y ∈ A, y ∈ s) (hs : s.card ≤ 32) :
    (unif Val).toOuterMeasure A ≤ .ofReal (1 / 32) := by
  refine (MeasureTheory.measure_mono (t := ⋃ y ∈ s, {y}) fun y hy => Set.mem_biUnion (mem_coe.2 (h y hy)) rfl).trans
    ((MeasureTheory.measure_biUnion_finset_le s _).trans ?_)
  simp only [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_left (Nat.cast_le.2 hs) _).trans (le_of_eq ?_)
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), show (Fintype.card Val : ℝ≥0∞) = 32 * 32 by norm_num [Val],
    ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, Nat.cast_ofNat, ENNReal.mul_inv_cancel (by simp) (by simp)]
  simp
theorem heads (t : Fin 32) : (unif Val).toOuterMeasure {y | y.1 = t} ≤ .ofReal (1 / 32) :=
  share_le _ ({t} ×ˢ univ) (fun y hy => mem_product.2 ⟨mem_singleton.2 hy, mem_univ _⟩) (by simp)
theorem pair_ok {S N : Finset (Fin 32)} {ν : ℕ} (hS : S ⊆ N) (hN : N.card ≤ ν) :
    (pair S N).Ok ⟨1, 1, ν, 1 / 32, fun _ => 1 / 32⟩ where
  spread := heads
  few _ x := by
    simp only [pair]
    split_ifs <;> simp [hN]
  parts _ x r h := by
    simp only [pair] at h
    split_ifs at h
    cases h
    exact one_pos
  last := by
    rintro _ _ _ ⟨rfl, y, y', -, rfl⟩
    exact ⟨⟨y, by simp⟩, rfl⟩
  one := by
    rintro _ _ _ ⟨rfl, y, y', -, rfl⟩
    simp [pair]
  rest := by
    rintro _ _ _ ⟨rfl, y, y', -, rfl⟩
    simp [pair, filter_insert, filter_singleton]
  linked := by
    rintro _ _ _ ⟨rfl, y, y', h, rfl⟩
    simpa [pair] using hS h
  rare _ D x r hf hc _ _ := by
    refine share_le _ (D.image fun a => a.1.getD 0) ?_ (card_image_le.trans ?_)
    · rintro y ⟨D', hD, rfl, u, u', -, rfl⟩
      have h1 := hD (mem_insert_self ..)
      have h2 := hD (mem_insert_of_mem (mem_singleton_self _))
      obtain rfl : u = y := by
        rcases (@mem_insert _ (_) _ _ _).1 h1 with e | e
        · exact (Prod.mk.inj e).2
        · exact absurd e (‹∀ y, (none, y) ∉ D› u)
      exact mem_image.2 ⟨_, ((@mem_insert _ (_) _ _ _).1 h2).resolve_left (by simp), rfl⟩
    · refine (card_le_card_of_injOn (t := univ) (fun a => a.2.1) (fun _ _ => mem_coe.2 (mem_univ _))
        fun a ha b hb e => hf a ha b hb (by_contra fun hne => hc ⟨a, ha, b, hb, hne, e⟩)).trans (by simp)
theorem first (s : Finset (Fin 32)) : (unif Val).toOuterMeasure {y | y.1 ∈ s} = .ofReal (s.card / 32) := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, show Fintype.card {y : Val | y.1 ∈ s} = s.card * 32 by
    rw [Fintype.card_of_finset' (s ×ˢ univ) (by simp)]; simp, ENNReal.ofReal_div_of_pos (by norm_num),
    show Fintype.card Val = 32 * 32 by simp, Nat.cast_mul, Nat.cast_mul, ENNReal.mul_div_mul_right _ _ (by simp) (by simp)]
  simp
/-- follow wins at least with the chance of a first value in B times c, if each such value leaves winning second values
of chance c. -/
theorem follow_ge {T : Type} (Γ : Game Unit (Option Val) Val T) (hω : Γ.ω = .pure ()) (B : Set Val) (c : ℝ≥0∞)
    (h : ∀ y ∈ B, c ≤ (unif Val).toOuterMeasure {y' | Γ.Wins () {(some y, y'), (none, y)}}) :
    ((unif Val).toOuterMeasure B * c).toReal ≤ chance Γ follow := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [hω]
  change _ ≤ ((PMF.pure ()).bind fun _ => lazy (V := fun _ => Val) _ (.ask none fun y => .ask (some y) fun y' => .ret
    (decide (Γ.Wins () (Count.noted (.look (some y)) y' (Count.noted (.look none) y ∅))))) fun _ => none) true
  rw [PMF.pure_bind, lazy_none _ rfl, PMF.bind_apply, ← Set.ofPred_mem_eq (s := B), ← mean_ite, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun y => (mul_assoc ..).trans_le (mul_le_mul_right ?_ _)
  split_ifs with hy
  · rw [lazy_none _ (by simp), PMF.bind_apply, one_mul]
    refine (h y hy).trans ((mean_ite (unif Val) _).ge.trans (ENNReal.tsum_le_tsum fun y' => mul_le_mul_right ?_ _))
    split_ifs with hy'
    · have := Count.wins_mono (D' := Count.noted (.look (some y)) y' (Count.noted (.look none) y ∅))
        (by simp [Count.noted, Probe.point, subset_iff]) hy'
      exact le_of_eq (by simp [lazy, this])
    · exact zero_le
  · simp
theorem follow_sure {T : Type} (Γ : Game Unit (Option Val) Val T) (hω : Γ.ω = .pure ())
    (h : ∀ y y', Γ.Wins () {(some y, y'), (none, y)}) : 1 ≤ chance Γ follow := by
  have all := (PMF.toOuterMeasure_apply_eq_one_iff (unif Val) _).2 (Set.subset_univ _)
  simpa [all] using follow_ge Γ hω Set.univ 1 fun y _ => by simpa [h y] using all.ge
theorem pair_wins {S N : Finset (Fin 32)} (y y' : Val) (h : y'.1 ∈ S) : (pair S N).Wins () {(some y, y'), (none, y)} :=
  .inr ⟨_, subset_rfl, none, rfl, y, y', h, pair_comm ..⟩

theorem follow_gt : 1 / 32 < chance (pair {0} {0}) follow := by
  refine lt_of_lt_of_le ?_ (follow_ge _ rfl {y | y.1 ∈ univ.erase 0} (.ofReal ((2 : ℕ) / 32)) fun y hy => ?_)
  · rw [first, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      card_erase_of_mem (mem_univ _)]
    norm_num
  · rw [← card_pair (ne_of_mem_erase (show y.1 ∈ univ.erase 0 from hy)), ← first]
    refine MeasureTheory.measure_mono fun y' h => (mem_insert.1 h).elim (fun e => ?_) (pair_wins y y')
    exact .inl ⟨(some y, y'), by simp, (none, y), by simp, by simp, e⟩
theorem witness : Witness :=
  ⟨pair_ok subset_rfl (by simp), ⟨{(none, (1, 0)), (some (1, 0), (0, 0))}, ⟨rfl, _, _, by simp, rfl⟩, by simp,
    by simp [Clash]⟩, by simp [follow, Law.Calls], by simp [follow, Law.Calls, pair, Probe.point], follow_gt,
    by norm_num [bound]⟩
theorem needsNames : NeedsNames :=
  ⟨pair_ok subset_rfl (by simp), lt_of_lt_of_le (by norm_num [bound]) (follow_sure _ rfl fun y y' => pair_wins y y' (mem_univ _)),
    fun _ _ => by simp [pair], lt_of_lt_of_le (by norm_num [bound]) (follow_sure _ rfl fun y y' => pair_wins y y' (mem_univ _))⟩
theorem needsShares : NeedsShares := by
  have one (A : Set Val) : (unif Val).toOuterMeasure A ≤ .ofReal 1 := by
    rw [ENNReal.ofReal_one, ← (PMF.toOuterMeasure_apply_eq_one_iff (unif Val) _).2 (Set.subset_univ _)]
    exact MeasureTheory.measure_mono (Set.subset_univ _)
  refine ⟨⟨fun _ => one _, by simp [flat], by simp [flat], by simp [flat], by simp [flat], by simp [flat], by simp [flat],
    by simp [flat]⟩, lt_of_lt_of_le (by norm_num [bound]) (follow_sure _ rfl fun y y' => .inl ⟨(some y, y'), by simp,
      (none, y), by simp, by simp, rfl⟩), ⟨heads, by simp [sure], fun _ x r h => ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ _ _ => one _⟩,
    lt_of_lt_of_le (by norm_num [bound]) (follow_sure _ rfl fun y y' => .inr ⟨{(none, y)}, by simp, none, rfl, y, rfl⟩)⟩
  · simp only [sure] at h
    split_ifs at h
    cases h
    exact one_pos
  all_goals
    rintro _ _ _ ⟨rfl, y, rfl⟩
    simp [sure]
theorem needsParts : NeedsParts := by
  refine ⟨lt_of_lt_of_le (by norm_num [bound]) (follow_sure _ rfl fun y y' => .inr ⟨{(none, y)}, by simp, none, rfl, y, rfl⟩),
    lt_of_lt_of_le (by norm_num [bound]) (follow_sure _ rfl fun y y' => .inr ⟨{(none, y)}, by simp, none, rfl, y, rfl⟩), ?_,
    heads, by simp [sure], nofun, nofun, nofun, nofun, nofun, nofun⟩
  rintro _ _ _ ⟨rfl, y, rfl⟩
  simp
end Common.HashChain.Wit
