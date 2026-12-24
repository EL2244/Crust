import EscrowLeaves.PluralityForkMass
set_option linter.unusedVariables false
open Finset Classical ChallengeRewinding
noncomputable section
namespace Fork
variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}

/-- success of ONE rerun from the named fork -/
def adv1 {S : Type*} (w : Ω → ℝ) (use : Ω → Option S) (vis : S → Ω → Prop) (C : S → Ω → Ω → Prop) : ℝ :=
  advB w vis 1 (fun ω _ => use ω) fun s ω x => use ω = some s ∧ use x = some s ∧ C s ω x

/-- At most N cells per fork, heaviest values p, deviation mass <= sqrt(Q N Adv) -/
theorem fork_deviation {S ι α : Type*} [Fintype S] [Nonempty Ω] (hw : ∀ ω, 0 ≤ w ω) (use : Ω → Option S)
    (vis : S → Ω → Prop) (I : S → Finset ι) (t : S → ι → Ω → Prop) (val : S → ι → Ω → α) (N : ℕ) (Q : ℝ)
    (C : S → Ω → Ω → Prop) (hN : ∀ s, (I s).card ≤ N)
    (huv : ∀ s ω, use ω = some s → vis s ω) (hQ : ∑ s, Pr w (vis s) ≤ Q)
    (hC : ∀ s i ω x, t s i ω → t s i x → val s i x ≠ val s i ω → C s ω x) :
    ∃ p : S → ι → α, ∑ s, Pr w (fun ω => use ω = some s ∧ ∃ i ∈ I s, t s i ω ∧ val s i ω ≠ p s i)
      ≤ √(Q * N * adv1 w use vis C) := by
  have ex : ∀ s i, ∃ a : α, ∀ ω, Pr w (fun x => (use x = some s ∧ t s i x) ∧ val s i x = val s i ω) ≤
      Pr w (fun x => (use x = some s ∧ t s i x) ∧ val s i x = a) := by
    intro s i
    obtain ⟨m, _, hm⟩ := exists_max_image univ
      (fun ω => Pr w (fun x => (use x = some s ∧ t s i x) ∧ val s i x = val s i ω)) univ_nonempty
    exact ⟨_, fun ω => hm ω (mem_univ _)⟩
  choose p hp using ex
  refine ⟨p, ?_⟩
  have := df_sum hw vis 1 one_pos (fun ω _ => use ω)
    (fun s ω x => use ω = some s ∧ use x = some s ∧ C s ω x)
    (fun s => Pr w (fun ω => use ω = some s ∧ ∃ i ∈ I s, t s i ω ∧ val s i ω ≠ p s i)) N Q (by positivity)
    (fun s ω x h => ⟨⟨0, h.1⟩, huv s x h.2.1⟩) (fun s => by
      refine (two_run hw (I s) (fun i x => use x = some s ∧ t s i x) (val s) (p s) _
        (fun i ω _ => hp s i ω) (fun ω ⟨h, i, hi, a, b⟩ => ⟨i, hi, ⟨h, a⟩, b⟩)).trans
        (mul_le_mul (by exact_mod_cast hN s) ?_ ?_ (by positivity))
      · exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
          (Pr_mono hw fun x ⟨i, _, a, b, c⟩ => ⟨a.1, b.1, hC s i ω x a.2 b.2 c⟩) (hw ω)
      · exact sum_nonneg fun ω _ => mul_nonneg (hw ω) (Pr_nonneg hw _)) hQ
  simpa [adv1] using this

/-- Forking theorem with one rerun, for ANY lists of at most K preimages -/
theorem forking_one_rerun {S α V A Dg C O : Type*} [Fintype S] [Fintype V] [Nonempty Ω] (hw : ∀ ω, 0 ≤ w ω)
    (Sh : Shape V A Dg) (use : Ω → Option S) (vis : S → Ω → Prop) (pre : Ω → α) (root : α → Dg)
    (op : Ω → V → Option A) (Bad : S → (V → Option A) → Ω → Prop) (Cl : S → (V → Option A) → Finset C)
    (Mt : S → C → Ω → Prop) (orb : S → Ω → O) (K L : ℕ) (ε δ ζ Q : ℝ) (ε0 : 0 ≤ ε) (δ0 : 0 ≤ δ)
    (huv : ∀ s ω, use ω = some s → vis s ω) (hQ : ∑ s, Pr w (vis s) ≤ Q)
    (hval : ∀ s ω, use ω = some s → Sh.Valid (root (pre ω)) (op ω))
    (hbad : ∀ s t, Pr w (fun ω => vis s ω ∧ Bad s t ω) ≤ ε * Pr w (vis s))
    (hL : ∀ s t, (Cl s t).card ≤ L)
    (horb : ∀ s o, Pr w (fun x => vis s x ∧ orb s x = o) ≤ δ * Pr w (vis s))
    (Lst : S → Finset α) (hK : ∀ s, (Lst s).card ≤ K)
    (hZ : ∀ π : S → Dg → V → Option A,
      ∃ Z : Ω → Prop, ∑ s, Pr w (fun ω => use ω = some s ∧ Z ω) ≤ ζ ∧ ∀ s ω, use ω = some s → pre ω ∈ Lst s →
        (¬ ∃ v, op ω v ≠ none ∧ op ω v ≠ π s (root (pre ω)) v) → ¬ Bad s (π s (root (pre ω))) ω → ¬ Z ω →
        ∃ t ∈ Cl s (π s (root (pre ω))), Mt s t ω) :
    ∑ s, Pr w (fun ω => use ω = some s) ≤
      ∑ s, Pr w (fun ω => use ω = some s ∧ pre ω ∉ Lst s)
      + √(Q * (K * Fintype.card V) * adv1 w use vis fun _ ω x => Sh.Coll (op ω) (op x))
      + K * (ε + L * δ) * Q + ζ
      + √(Q * (K * L : ℕ) * adv1 w use vis fun s ω x => ∃ t, Mt s t ω ∧ Mt s t x ∧ orb s x ≠ orb s ω) := by
  choose π hπ using fun s => tree_two_run hw Sh (fun ω => use ω = some s ∧ pre ω ∈ Lst s)
    (fun ω => root (pre ω)) op ((Lst s).image root) (fun ω h => mem_image_of_mem _ h.2) (fun ω h => hval s ω h.1)
  obtain ⟨Z, hζ, hgood⟩ := hZ π
  have hdf := df_sum hw vis 1 one_pos (fun ω _ => use ω)
    (fun s ω x => use ω = some s ∧ use x = some s ∧ Sh.Coll (op ω) (op x))
    (fun s => Pr w (fun ω => (use ω = some s ∧ pre ω ∈ Lst s) ∧ ∃ v, op ω v ≠ none ∧ op ω v ≠ π s (root (pre ω)) v))
    (K * Fintype.card V) Q (by positivity) (fun s ω x h => ⟨⟨0, h.1⟩, huv s x h.2.1⟩) (fun s => by
      refine (hπ s).trans (mul_le_mul ?_ ?_ ?_ (by positivity))
      · have : ((Lst s).image root).card ≤ K := card_image_le.trans (hK s)
        exact_mod_cast Nat.mul_le_mul_right _ this
      · exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (Pr_mono hw fun x h => ⟨h.1.1, h.2.1.1, h.2.2⟩) (hw ω)
      · exact sum_nonneg fun ω _ => mul_nonneg (hw ω) (Pr_nonneg hw _)) hQ
  rw [Nat.cast_one, mul_one] at hdf
  let J : S → Finset C := fun s => (Lst s).biUnion fun a => Cl s (π s (root a))
  have hJ : ∀ s, (J s).card ≤ K * L := fun s =>
    (card_biUnion_le_card_mul _ _ L fun a _ => hL s _).trans (Nat.mul_le_mul_right L (hK s))
  obtain ⟨p, hp⟩ := fork_deviation hw use vis J Mt (fun s _ => orb s) (K * L) Q
    (fun s ω x => ∃ t, Mt s t ω ∧ Mt s t x ∧ orb s x ≠ orb s ω) hJ huv hQ
    fun s i ω x a b c => ⟨i, a, b, c⟩
  have per : ∀ s, Pr w (fun ω => use ω = some s) ≤ Pr w (fun ω => use ω = some s ∧ pre ω ∉ Lst s)
      + Pr w (fun ω => (use ω = some s ∧ pre ω ∈ Lst s) ∧ ∃ v, op ω v ≠ none ∧ op ω v ≠ π s (root (pre ω)) v)
      + K * (ε + L * δ) * Pr w (vis s) + Pr w (fun ω => use ω = some s ∧ Z ω)
      + Pr w (fun ω => use ω = some s ∧ ∃ i ∈ J s, Mt s i ω ∧ orb s ω ≠ p s i) := by
    intro s
    have m0 := Pr_nonneg hw (vis s)
    have f1 : Pr w (fun ω => ∃ a ∈ Lst s, vis s ω ∧ Bad s (π s (root a)) ω) ≤ K * (ε * Pr w (vis s)) := by
      refine (Pr_exists hw _ _).trans ((sum_le_sum fun a _ => hbad s _).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK s) (by positivity)
    have f2 : Pr w (fun ω => ∃ i ∈ J s, vis s ω ∧ orb s ω = p s i) ≤ K * L * (δ * Pr w (vis s)) := by
      refine (Pr_exists hw _ _).trans ((sum_le_sum fun a _ => horb s _).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJ s) (by positivity)
    have u0 := Pr_mono hw (A := fun ω => use ω = some s)
      (B := fun ω => (((use ω = some s ∧ pre ω ∉ Lst s) ∨ ((use ω = some s ∧ pre ω ∈ Lst s) ∧
        ∃ v, op ω v ≠ none ∧ op ω v ≠ π s (root (pre ω)) v)) ∨
        ((∃ a ∈ Lst s, vis s ω ∧ Bad s (π s (root a)) ω) ∨ (use ω = some s ∧ Z ω))) ∨
        ((∃ i ∈ J s, vis s ω ∧ orb s ω = p s i) ∨
          (use ω = some s ∧ ∃ i ∈ J s, Mt s i ω ∧ orb s ω ≠ p s i))) fun ω hu => by
      by_contra hn
      rw [not_or, not_or, not_or, not_or, not_or] at hn
      have hl : pre ω ∈ Lst s := by_contra fun c => hn.1.1.1 ⟨hu, c⟩
      obtain ⟨t, a, b⟩ := hgood s ω hu hl (fun c => hn.1.1.2 ⟨⟨hu, hl⟩, c⟩)
        (fun c => hn.1.2.1 ⟨_, hl, huv s ω hu, c⟩) (fun c => hn.1.2.2 ⟨hu, c⟩)
      have ht : t ∈ J s := mem_biUnion.2 ⟨_, hl, a⟩
      exact hn.2.2 ⟨hu, t, ht, b, fun c => hn.2.1 ⟨t, ht, huv s ω hu, c⟩⟩
    have u1 := u0.trans ((Pr_or hw _ _).trans (add_le_add
      ((Pr_or hw _ _).trans (add_le_add (Pr_or hw _ _) (Pr_or hw _ _))) (Pr_or hw _ _)))
    linarith
  refine (sum_le_sum fun s _ => per s).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl hdf)
    (mul_le_mul_of_nonneg_left hQ (by positivity))) hζ) hp

/-- one listed preimage per fork: the mass of unlisted preimages is bounded by one rerun -/
theorem digest_one {S α : Type*} [Fintype S] [Nonempty Ω] (hw : ∀ ω, 0 ≤ w ω) (use : Ω → Option S)
    (vis : S → Ω → Prop) (pre : Ω → α) (Q : ℝ)
    (huv : ∀ s ω, use ω = some s → vis s ω) (hQ : ∑ s, Pr w (vis s) ≤ Q) :
    ∃ Lst : S → Finset α, (∀ s, (Lst s).card ≤ 1) ∧
      ∑ s, Pr w (fun ω => use ω = some s ∧ pre ω ∉ Lst s)
        ≤ √(Q * adv1 w use vis fun _ ω x => pre x ≠ pre ω) := by
  obtain ⟨p, hp⟩ := fork_deviation hw use vis (fun _ => ({()} : Finset Unit)) (fun _ _ _ => True)
    (fun _ _ => pre) 1 Q (fun _ ω x => pre x ≠ pre ω) (by simp) huv hQ fun _ _ _ _ _ _ h => h
  refine ⟨fun s => {p s ()}, by simp, ?_⟩
  rw [Nat.cast_one, mul_one] at hp
  exact (sum_le_sum fun s _ => Pr_mono hw fun ω h => ⟨h.1, (), by simp, trivial, by simpa using h.2⟩).trans hp

/-- Theorem E1 for mode 1 with K = 1. aD, aT and aK bound the three finders, each of which rewinds once. -/
theorem named_part_one {S α V A Dg C O : Type*} [Fintype S] [Fintype V] [Nonempty Ω] (hw : ∀ ω, 0 ≤ w ω)
    (Sh : Shape V A Dg) (use : Ω → Option S) (vis : S → Ω → Prop) (pre : Ω → α) (root : α → Dg)
    (op : Ω → V → Option A) (Bad : S → (V → Option A) → Ω → Prop) (Cl : S → (V → Option A) → Finset C)
    (Mt : S → C → Ω → Prop) (orb : S → Ω → O) (L : ℕ) (ε δ ζ Q : ℝ) (ε0 : 0 ≤ ε) (δ0 : 0 ≤ δ)
    (huv : ∀ s ω, use ω = some s → vis s ω) (hQ : ∑ s, Pr w (vis s) ≤ Q)
    (hval : ∀ s ω, use ω = some s → Sh.Valid (root (pre ω)) (op ω))
    (hbad : ∀ s t, Pr w (fun ω => vis s ω ∧ Bad s t ω) ≤ ε * Pr w (vis s))
    (hL : ∀ s t, (Cl s t).card ≤ L)
    (horb : ∀ s o, Pr w (fun x => vis s x ∧ orb s x = o) ≤ δ * Pr w (vis s))
    (hZ : ∀ (Lst : S → Finset α) (π : S → Dg → V → Option A),
      ∃ Z : Ω → Prop, ∑ s, Pr w (fun ω => use ω = some s ∧ Z ω) ≤ ζ ∧ ∀ s ω, use ω = some s → pre ω ∈ Lst s →
        (¬ ∃ v, op ω v ≠ none ∧ op ω v ≠ π s (root (pre ω)) v) → ¬ Bad s (π s (root (pre ω))) ω → ¬ Z ω →
        ∃ t ∈ Cl s (π s (root (pre ω))), Mt s t ω)
    (aD aT aK : ℝ) (hD : (adv1 w use vis fun _ ω x => pre x ≠ pre ω) ≤ aD)
    (hT : (adv1 w use vis fun _ ω x => Sh.Coll (op ω) (op x)) ≤ aT)
    (hKey : (adv1 w use vis fun s ω x => ∃ t, Mt s t ω ∧ Mt s t x ∧ orb s x ≠ orb s ω) ≤ aK) :
    ∑ s, Pr w (fun ω => use ω = some s) ≤
      (ε + L * δ) * Q + √(Q * aD) + √(Q * Fintype.card V * aT) + √(Q * L * aK) + ζ := by
  have Q0 : 0 ≤ Q := (sum_nonneg fun s _ => Pr_nonneg hw _).trans hQ
  obtain ⟨Lst, hc, hd⟩ := digest_one hw use vis pre Q huv hQ
  have main := forking_one_rerun hw Sh use vis pre root op Bad Cl Mt orb 1 L ε δ ζ Q ε0 δ0 huv hQ hval hbad hL horb
    Lst hc (hZ Lst)
  simp only [Nat.cast_one, one_mul] at main
  have t0 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hD Q0)
  have t1 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hT (show 0 ≤ Q * Fintype.card V by positivity))
  have t2 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hKey (show 0 ≤ Q * L by positivity))
  linarith

/-- Two forks, each useful half the time, with a fair coin as the value. One rewind sees a clash with probability 1/8,
and whatever values are fixed, a run deviates with probability 1/4. So the square root in fork_deviation is needed. -/
theorem one_rewind_example :
    adv1 (fun _ : Bool × Bool × Bool => (1 / 8 : ℝ)) (fun ω => if ω.2.1 then some ω.1 else none) (fun s ω => ω.1 = s)
      (fun _ ω x => x.2.2 ≠ ω.2.2) = 1 / 8 ∧
    ∀ p : Bool → Bool, ∑ s, Pr (fun _ : Bool × Bool × Bool => (1 / 8 : ℝ))
      (fun ω => (if ω.2.1 then some ω.1 else none) = some s ∧ ω.2.2 ≠ p s) = 1 / 4 := by
  refine ⟨?_, fun p => ?_⟩
  · simp [adv1, advB, Pr, Fintype.sum_prod_type]; norm_num
  · cases h1 : p true <;> cases h2 : p false <;> simp [Pr, Fintype.sum_prod_type, h1, h2] <;> norm_num

#print axioms named_part_one
#print axioms one_rewind_example
#print axioms fork_deviation
#print axioms forking_one_rerun
#print axioms digest_one
end Fork
