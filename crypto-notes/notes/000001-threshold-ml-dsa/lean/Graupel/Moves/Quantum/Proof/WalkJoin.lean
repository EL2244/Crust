import Adaptive.Tables.Main
import Graupel.Moves.Proof.RareBase
import Graupel.Moves.Quantum.Proof.WalkFlat
import Quantum.Lift.Proof.Mixture
/-! # The step on capsules from its parts -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk
open Classical Finset Function Common Common.Threshold Adaptive.Tables
open Adaptive.Tables.Box (Distinct)
open Quantum.Textbook (pr pr_nonneg)
open scoped ENNReal

/-! ## Sizes in the box -/
section
variable {K G α : Type} {RG : G → Type} {M : Box K}
theorem ofReal_mean {β : Type} (p : PMF β) (P : β → Prop) : ENNReal.ofReal (pr p P) = mean p fun b => ind (P b) := ofReal_pr p P
theorem pure_true (P : Prop) [Decidable P] : PMF.pure (decide P) true = ind P := by by_cases o : P <;> simp [o]
theorem twins_le {γ : ℝ} (g : 0 ≤ γ) (h : ∀ sd c, mean (unif M.Cn) (fun u => ind ((M.enc (M.gen sd).1 u).1 = c)) ≤ .ofReal γ) :
    M.twins ≤ (Fintype.card M.E : ℝ) ^ 2 * γ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), Box.twins, ofReal_mean]
  refine (mean_ind_mono _ (E' := fun z => ∃ x ∈ (univ : Finset (M.E × M.E)), x.1 ≠ x.2 ∧ (start z).pub.2 x.1 = (start z).pub.2 x.2)
    fun z _ o => ?_).trans ((mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ (.ofReal γ) fun x _ => ?_).trans_eq ?_))
  · simp only [Distinct, not_forall] at o
    obtain ⟨e, e', a, b⟩ := o
    exact ⟨(e, e'), mem_univ _, b, a⟩
  · by_cases o : x.1 = x.2
    · simp [o]
    rw [mean_unif_prod]
    refine mean_le _ fun sd _ => ?_
    rw [Rare.mean_redraw x.1]
    refine mean_le _ fun f _ => le_trans (mean_ind_mono _ fun u _ z => ?_) (h (sd (M.dest x.1)) (M.enc (M.gen (sd (M.dest x.2))).1 (f x.2)).1)
    simpa [start, Box.deal, Ne.symm o] using z.2
  · rw [card_univ, Fintype.card_prod, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), sq, ← Nat.cast_mul, ENNReal.ofReal_natCast]
/-- The bound on finds for named secrets is at least a sum of chances. -/
theorem named_nonneg [Fintype K] [Nonempty K] {E : Env G RG} {A : M.Player RG α} {a q d h}
    (hA : A.Meets Box.strings (Law.Plain (Box.queried a) · 1) q d h) (hE : Quantum.Tabled E a) {b : ℕ}
    (hb : ∀ pub, Distinct pub → ∀ x j, {e | M.may pub x j e}.ncard ≤ b) :
    let n : ℝ := Fintype.card M.E; let η : ℝ := 8 * (q + h) * M.ν / Fintype.card K; η * (d + 1) < 1 →
    0 ≤ (∑ e, Box.advantage E A e + n * (n - 1) / Fintype.card K + b * η) / (1 - η * (d + 1)) := by
  intro n η hη
  have h0 : 0 ≤ η := by positivity
  have s (c) : 0 ≤ ∑ e, accepts E A e c := sum_nonneg fun e _ => accepts_nonneg e c
  have nn : 0 ≤ n * (n - 1) / Fintype.card K := div_nonneg (by
    rcases Nat.eq_zero_or_pos (Fintype.card M.E) with u | u
    · simp [n, u]
    · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (Nat.one_le_cast.2 u))) (Nat.cast_nonneg _)
  have := (sum_le_sum fun e (_ : e ∈ univ) => accepts_false hA hE e).trans ((sum_add_distrib.trans_le (add_le_add le_rfl (blindly_sum hA hE hb))))
  rw [sum_const, nsmul_eq_mul, card_univ, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_div_assoc,
    ← ENNReal.ofReal_sum_of_nonneg fun e _ => accepts_nonneg e _, ← ENNReal.ofReal_sum_of_nonneg fun e _ => accepts_nonneg e _,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (mul_nonneg (by positivity) (s _)) (by positivity),
    ← ENNReal.ofReal_add nn (add_nonneg (mul_nonneg (by positivity) (s _)) (by positivity)),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg nn (add_nonneg (mul_nonneg (by positivity) (s _)) (by positivity)))] at this
  refine div_nonneg ?_ (sub_pos.2 hη).le
  simp only [advantage_eq, sum_sub_distrib]
  nlinarith [s true, mul_nonneg (s true) (sub_pos.2 hη).le]
end
variable {E : Evaluator} {L : Line} {kem : Kem} (σ : Seeded kem) (n : L.Place → ℕ) {δ γ : ℝ}
theorem card_slots : (Fintype.card (box L σ n).E : ℝ) = slots n := by
  rw [show Fintype.card (box L σ n).E = ∑ s : Seat L, if s.2.val < L.n s.1 then n s.1 else 0 by
    convert Fintype.card_sigma using 2; exact (Fintype.card_fin _).symm, slots, sum_filter]
  push_cast; rfl
theorem slots_le : slots n ≤ 128 * ∑ r, (n r : ℝ) := by
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _).trans_eq ?_
  rw [Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun r _ => by simp
theorem card_key : (Fintype.card Key : ℝ) = 2 ^ 256 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
theorem fails_le (a : kem.Fails δ) : (box L σ n).fails ≤ δ := by
  refine le_trans (le_of_eq ?_) a
  rw [Box.fails, Quantum.Textbook.pr_eq, odds]
  refine congrArg _ ((mean_unif_prod _).trans (Eq.symm ((Hop.bind_true ..).trans ?_)))
  rw [σ.law]
  refine (mean_map ..).trans (congrArg _ (funext fun sd => (Hop.bind_true ..).trans (congrArg _ (funext fun u => ?_))))
  exact pure_true _
theorem spread_le (a : kem.Spread γ) (sd c) : 0 ≤ γ ∧ mean (unif Key) (fun u => ind ((kem.encaps (σ.gen sd).1 u).1 = c)) ≤ .ofReal γ := by
  have := a (σ.gen sd) (σ.law ▸ (PMF.mem_support_map_iff ..).2 ⟨sd, PMF.mem_support_uniformOfFintype sd, rfl⟩) c
  refine ⟨le_trans ENNReal.toReal_nonneg this, le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal this)⟩
  rw [odds, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  exact Eq.symm ((Hop.bind_true ..).trans (congrArg _ (funext fun u => pure_true _)))
theorem one_slot (pub : (box L σ n).Public) (o : Distinct pub) (x j) : {e | (box L σ n).may pub x j e}.ncard ≤ 1 :=
  (Set.ncard_le_one (Set.toFinite _)).2 fun e a e' b => o e e' (Option.some.inj (Eq.trans (Eq.symm a) b))
theorem rings_sent : ∀ k ∈ (ringsLaw L kem).support, ∀ i, (k.2 i).sent = fun _ _ => none := fun k m => by
  rw [ringsLaw, fixed_eq_lawWith] at m
  obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  refine lawWith_leaves (P := fun k : _ × (Seat L → Ring kem) => ∀ i, (k.2 i).sent = fun _ _ => none) (p := rings L kem) ?_ _ r ‹_›
  unfold rings
  generalize each (M := Closed) (L.last + 1) _ = p
  exact Quantum.Live.bind_iff.2 (Quantum.Live.all p fun _ _ _ _ => rfl)

/-! ## The chain -/
theorem joined : Joined := fun played eager points entries flat counts unread S E L kem F B q d h M n u sized cap σ rel δ γ fails spread => by
  intro N A small
  have tame := (played S E L kem F B q d h M n u sized cap rel).2.2.2
  have hA := counts S E L kem F B q d h M n u sized cap σ rel
  have hE : Quantum.Tabled (around L kem) fun _ => true := (Quantum.Lifting.mixtures.1 _ _ _).2 _
  have η1 : 8 * ((q : ℝ) + (h + 2 ^ 10 * ∑ r, n r : ℕ)) * ((box L σ n).ν : ℕ) / Fintype.card Key * (d + 1) < 1 := by
    rw [card_key, div_mul_eq_mul_div, div_lt_one (by positivity), Nat.cast_one, mul_one]; exact_mod_cast small
  have T (b) : (∑ e, Box.advantage (around L kem) (prover F n σ S rel b B) e + (Fintype.card (box L σ n).E : ℝ) *
      (Fintype.card (box L σ n).E - 1) / Fintype.card Key + (1 : ℕ) * (8 * ((q : ℝ) + (h + 2 ^ 10 * ∑ r, n r : ℕ)) * ((box L σ n).ν : ℕ) / Fintype.card Key)) /
      (1 - 8 * ((q : ℝ) + (h + 2 ^ 10 * ∑ r, n r : ℕ)) * ((box L σ n).ν : ℕ) / Fintype.card Key * (d + 1)) = finds F σ n b B q d h := by
    rw [unread S E L kem F B q d h M n u sized cap σ rel b, card_slots, card_key, finds]; simp only [Nat.cast_one, mul_one, one_mul]
  have pos (b) : 0 ≤ finds F σ n b B q d h := T b ▸ named_nonneg (hA b) hE (one_slot σ n) η1
  have gap (b) : Quantum.Textbook.Close (Box.chance Box.State.point (around L kem) (prover F n σ S rel b B) id)
      (Box.chance Box.State.entry (around L kem) (prover F n σ S rel b B) id) (2 * √(d * finds F σ n b B q d h))
      (finds F σ n b B q d h + slots n * (box L σ n).fails + (box L σ n).twins) := by
    have := main.2.1 _ _ _ _ _ _ _ _ q d _ (hA b) hE 1 (one_slot σ n) η1 id
    rwa [T, card_slots] at this
  refine ⟨pos, ?_⟩
  let p {Z : Type} (pt : (box L σ n).State → (Fin 1 → (box L σ n).Place) → Twin kem → Z) (b) := Box.chance pt (around L kem) (prover F n σ S rel b B) id
  have p0 {Z : Type} (pt : _ → _ → _ → Z) (b) : 0 ≤ p pt b := pr_nonneg _ _
  have fl {Z : Type} (pt : _ → _ → _ → Z) (b) := flat S E L kem F B q d h M n u sized cap σ rel b Z pt
  have tw0 : 0 ≤ (box L σ n).twins := pr_nonneg _ _
  have f0 : 0 ≤ (box L σ n).fails := pr_nonneg _ _
  have s0 : 0 ≤ slots n := card_slots σ n ▸ Nat.cast_nonneg _
  have one : (level F 2 (Won F true)).chance A ≤ p Box.State.point false := by
    rw [← ENNReal.ofReal_le_ofReal_iff (p0 ..), eager E L kem F σ A _ n u tame 2 true le_rfl, fl]
    refine mean_mono _ fun z _ => ?_
    split
    exacts [mean_mono _ fun k m => (points E L kem F σ A _ n u tame z k.2 (rings_sent k m) ‹_›).1, mean_le_one _ fun _ => mean_ind_le_one ..]
  have two : p Box.State.entry false ≤ p Box.State.entry true := by
    rw [← ENNReal.ofReal_le_ofReal_iff (p0 ..), fl, fl]
    refine mean_mono _ fun z _ => ?_
    split
    exacts [mean_mono _ fun k _ => entries E L kem F σ A _ n u tame z k.2 ‹_›, le_rfl]
  have three : p Box.State.point true ≤ (level F 3 (Won F false)).chance A + (box L σ n).twins := by
    have e : ENNReal.ofReal (box L σ n).twins = mean (unif (box L σ n).Coins) fun z => ind (¬ Distinct (shown σ z)) :=
      (ofReal_mean ..).trans (congrArg (mean · _) (unif_eq ..))
    rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (Hop.chance_nonneg ..) tw0), ENNReal.ofReal_add (Hop.chance_nonneg ..) tw0,
      eager E L kem F σ A _ n u tame 3 false (by omega), fl, e, ← mean_add]
    refine mean_mono _ fun z _ => ?_
    split
    exacts [le_add_right (mean_mono _ fun k m => (points E L kem F σ A _ n u tame z k.2 (rings_sent k m) ‹_›).2), le_add_left (ind_pos ‹_›).ge]
  have g0 := (spread_le σ spread (Classical.arbitrary _) (Classical.arbitrary _)).1
  have tw : (box L σ n).twins ≤ N ^ 2 * γ / 4 := by
    refine (twins_le g0 fun sd c => (spread_le σ spread sd c).2).trans ?_
    rw [card_slots]
    have := slots_le n
    have : slots n ^ 2 ≤ N ^ 2 / 4 := by simp only [N]; push_cast; nlinarith
    nlinarith
  have fa := mul_le_mul_of_nonneg_left (fails_le σ n fails) s0
  have n₁ : Near ((level F 2 (Won F true)).chance A) (p Box.State.entry true) (2 * √(d * finds F σ n false B q d h))
      (finds F σ n false B q d h + slots n * (box L σ n).fails + (box L σ n).twins) :=
    chains.2.2.1 _ (p Box.State.entry false) _ _ _ _ _ (add_le_add two le_rfl) le_rfl ((Real.sqrt_le_sqrt one).trans (gap false).2.1)
  have n₂ : Near (p Box.State.entry true) (p Box.State.point true) (2 * √(d * finds F σ n true B q d h))
      (finds F σ n true B q d h + slots n * (box L σ n).fails + (box L σ n).twins) := (gap true).2.2
  have e0 (b) : 0 ≤ finds F σ n b B q d h + slots n * (box L σ n).fails + (box L σ n).twins := add_nonneg (add_nonneg (pos b) (mul_nonneg s0 f0)) tw0
  refine chains.2.2.1 _ _ _ _ _ _ _ ?_ ?_ (chains.2.1 _ _ _ _ _ _ _ (p0 ..) (add_nonneg (p0 ..) (e0 _)) (e0 _)
    (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) n₁ n₂) <;> rw [Fintype.sum_bool]
  · have : 0 ≤ N ^ 2 * γ := mul_nonneg (sq_nonneg _) g0
    linarith
  · exact (add_comm ..).le
end Graupel.Reshare.Moves.Steady.Walk
