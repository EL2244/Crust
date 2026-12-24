import LowerBounds.Reductions.Proof.GuessRing
import Common.Tools.Law
import Common.Tools.Norm
import Common.Tools.StatDistBind
/-! # The loss on one token -/
noncomputable section
namespace LowerBounds.Reductions.Guess
open Common Common.Negacyclic Classical Finset Function
open scoped ENNReal
variable {m n Q : ℕ} {X α β : Type} {Y : X → Type}
set_option maxRecDepth 20000

theorem oneOpening : OneOpening := fun m b key tok hker R k R' k' h h' => by
  have one : ∀ x y : Pair, Short b x → Short b y → image key.A x = image key.A y → x = y := fun x y hx hy e =>
    sub_eq_zero.1 (hker _ ⟨(size_sub_le _ _).trans (by have := hx.1; have := hy.1; omega),
      (size_sub_le _ _).trans (by have := hx.2; have := hy.2; omega)⟩ (by rw [image_sub, e, sub_self]))
  exact ⟨funext fun j => one _ _ (h.1 j).1 (h'.1 j).1 ((h.1 j).2.trans (h'.1 j).2.symm),
    one _ _ h.2.1 h'.2.1 (h.2.2.trans h'.2.2.symm)⟩

/-! ## Solving -/

theorem cast_combine (o : Offer m) (r : Vec n ℤ) (R : Fin m → Vec n ℤ) (k : Vec n ℤ) :
    (fun i => ((combine o r R k i : ℤ) : ℚ)) = combine o (fun i => (r i : ℚ)) (fun j i => (R j i : ℚ)) fun i => (k i : ℚ) := by
  funext i
  simp only [combine, Pi.add_apply, Finset.sum_apply, Int.cast_add, Int.cast_sum, cast_scale]

theorem combine_sub {S : Type} [CommRing S] (o : Offer m) (r r' : Vec n S) (R R' : Fin m → Vec n S) (k k' : Vec n S) :
    combine o (r - r') (R - R') (k - k') = combine o r R k - combine o r' R' k' := by
  simp only [combine, Pi.sub_apply, scale_sub, sum_sub_distrib]
  abel

/-- Element `l` of a vector, as a vector of one element. -/
def row (v : Vec n ℚ) (l : Fin n) : Vec 1 ℚ := fun i => v (finProdFinEquiv (l, i.modNat))
theorem elt_row (v : Vec n ℚ) (l : Fin n) : elt (row v l) 0 = elt v l := funext fun e => by
  simp only [elt, row, modNat_pair]

/-- Equations at more than `ν` points that crowd on no hyperplane have only the solution zero. -/
theorem zero_of_not_crowded {ν : ℕ} {o : Fin Q → Offer m} (hc : ¬ Crowded ν o) {J : Finset (Fin Q)} (hJ : ν < #J)
    {r : Vec n ℚ} {R : Fin m → Vec n ℚ} {k : Vec n ℚ} (h : ∀ i ∈ J, combine (o i) r R k = 0) : R = 0 ∧ k = 0 := by
  have rows : ∀ l, ((row r l, fun j => row (R j) l, row k l) : Vec 1 ℚ × (Fin m → Vec 1 ℚ) × Vec 1 ℚ) = 0 := fun l => by
    by_contra h0
    refine hc ⟨_, h0, hJ.trans_le (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, eq_zero_of_ev ?_⟩)⟩
    simp only [ev_combine, elt_row]
    rw [← ev_combine, h i hi]
    exact ev_zero
  have zero : ∀ v : Vec n ℚ, (∀ l, row v l = 0) → v = 0 := fun v hv => ext_ev fun l => by rw [← elt_row, hv l]; rfl
  exact ⟨funext fun j => zero _ fun l => congrFun (congrArg (·.2.1) (rows l)) j, zero _ fun l => congrArg (·.2.2) (rows l)⟩

namespace Host
variable (B : Host m Y) {solve : Finset (Offer m × Pair) → Unknowns m ℚ} {bx bk ν : ℕ}

/-- With many valid answers on one nonce and points on no hyperplane, the solver finds what the search finds. -/
theorem extract_eq (hs : IsSolver solve) {v : View m Q} {s : B.σ} (hc : ¬ Crowded ν v.offer) (h1 : B.OneNonce bx bk v s)
    (hJ : ν < #(B.answered bx v s)) : B.extract solve bx bk v s = search bk v.key v.tok := by
  unfold extract search
  by_cases h : ∃ k R, Opens bk v.key v.tok R k
  · obtain ⟨R, hR⟩ := h.choose_spec
    obtain ⟨r, hr⟩ := h1 R _ hR
    generalize hk : h.choose = k at hR hr
    let up : Pair → Vec 5 ℚ × Vec 6 ℚ := fun x => (fun i => (x.1 i : ℚ), fun i => (x.2 i : ℚ))
    have down : ∀ x, toInt (up x) = x := fun x => by simp [toInt, up]
    set E := (B.answered bx v s).image fun i => (v.offer i, B.answer v s i)
    have h0 : Solves ⟨up r, fun j => up (R j), up k⟩ E := fun e he => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 he
      simp only [hr i hi, Unknowns.at, cast_combine, up]
    have hz := hs E ⟨_, h0⟩
    have same : ∀ i ∈ B.answered bx v s, (solve E).at (v.offer i) =
        (⟨up r, fun j => up (R j), up k⟩ : Unknowns m ℚ).at (v.offer i) := fun i hi =>
      (hz _ (mem_image_of_mem _ hi)).trans (h0 _ (mem_image_of_mem _ hi)).symm
    have e1 := zero_of_not_crowded hc hJ fun i hi => (combine_sub ..).trans (sub_eq_zero.2 (congrArg Prod.fst (same i hi)))
    have e2 := zero_of_not_crowded hc hJ fun i hi => (combine_sub ..).trans (sub_eq_zero.2 (congrArg Prod.snd (same i hi)))
    have eR : (fun j => toInt ((solve E).R j)) = R := funext fun j => by
      rw [← down (R j)]
      exact congrArg toInt (Prod.ext (congrFun (sub_eq_zero.1 e1.1) j) (congrFun (sub_eq_zero.1 e2.1) j))
    have ek : toInt (solve E).k = k := by
      rw [← down k]
      exact congrArg toInt (Prod.ext (sub_eq_zero.1 e1.2) (sub_eq_zero.1 e2.2))
    simp only [eR, ek, if_pos hR, dif_pos h, hk]
  · simp only [dif_neg h]
    exact if_neg fun ho => h ⟨_, _, ho⟩

theorem run_seq (p : Adversary m Y α) (f : α → Adversary m Y β) (s : B.σ) :
    B.run (p >>= f) s = (B.run p s).bind fun r => B.run (f r.1) r.2 := lawWith_seq _ p f s
theorem law_seq (p : Adversary m Y α) (f : α → Adversary m Y β) :
    B.law (p >>= f) = (B.law p).bind fun r => B.run (f r.1) r.2 := by
  simp only [law, PMF.bind_bind, ← run_seq]
theorem run_sample (p : PMF α) (f : α → Adversary m Y β) (s : B.σ) :
    B.run (sample p >>= f) s = p.bind fun a => B.run (f a) s := rfl
theorem run_request (a i : ℕ) (f : Pair → Adversary m Y β) (s : B.σ) :
    B.run (request a i >>= f) s = B.run (f (B.step (.request a i) s).1) (B.step (.request a i) s).2 := PMF.pure_bind _ _

theorem mem_answered {v : View m Q} {s : B.σ} {j : Fin Q} :
    j ∈ B.answered bx v s ↔ v.Valid bx j (B.step (.request v.a j) s).1 := mem_filter.trans (and_iff_right (mem_univ _))

variable [NeZero Q] (rest : Key → Option Pair → Adversary m Y α)

theorem law_guesser : B.law (guesser Q bx bk rest) = (B.law (opening Q)).bind fun r => (unif (Fin Q)).bind fun j =>
    B.run (rest r.1.key (if j ∈ B.answered bx r.1 r.2 then search bk r.1.key r.1.tok else none))
      (B.step (.request r.1.a j) r.2).2 := by
  simp only [guesser, law_seq, run_sample, run_request, mem_answered]

end Host

theorem excess_le_ind {γ : Type} (f : β → PMF γ) (a b : β) : excess (f a) (f b) ≤ ind (a ≠ b) := by
  by_cases h : a = b
  · simp [h]
  · exact (excess_le_one _ _).trans (ind_pos h).ge

theorem few_hit [NeZero Q] (J : Finset (Fin Q)) (ν : ℕ) :
    mean (unif (Fin Q)) (fun j => ind (j ∈ J ∧ #J ≤ ν)) ≤ ν / Q := by
  by_cases h : #J ≤ ν
  · have := mean_unif_set (J : Set (Fin Q)) ν (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast h)
    simpa [h] using this
  · simp [h, ind]

theorem chance_ne_top (p : PMF α) (E : α → Prop) : chance p E ≠ ⊤ := event_ne_top _ _

theorem standsIn : StandsIn := fun m Q bx bk ν _ X α Y B rest solve hs => by
  have h : excess (B.law (guesser Q bx bk rest)) (B.standIn Q bx bk solve ν rest) ≤ ν / Q +
      chance (B.law (opening Q)) (fun r => Crowded ν r.1.offer) +
      chance (B.law (opening Q)) fun r => ¬ B.OneNonce bx bk r.1 r.2 := by
    rw [B.law_guesser, chance_eq, chance_eq, ← mean_const (B.law (opening Q)) (ν / Q : ℝ≥0∞), ← mean_add, ← mean_add]
    refine (excess_bind_right _ _ _).trans (mean_mono _ fun r _ => (excess_bind_right _ _ _).trans ?_)
    calc _ ≤ mean (unif (Fin Q)) fun j => ind (j ∈ B.answered bx r.1 r.2 ∧ #(B.answered bx r.1 r.2) ≤ ν) +
          (ind (Crowded ν r.1.offer) + ind (¬ B.OneNonce bx bk r.1 r.2)) := mean_mono _ fun j _ => by
          refine (excess_le_ind (fun o => B.run (rest r.1.key o) (B.step (.request r.1.a j) r.2).2) _ _).trans
            ((ind_mono fun hne => ?_).trans ((ind_or_le _ _).trans (add_le_add le_rfl (ind_or_le _ _))))
          by_contra hn
          push Not at hn
          refine hne ?_
          by_cases hj : j ∈ B.answered bx r.1 r.2
          · rw [if_pos hj, if_pos ⟨hj, hn.1 hj⟩, B.extract_eq hs hn.2.1 hn.2.2 (hn.1 hj)]
          · rw [if_neg hj, if_neg fun h => hj h.1]
      _ ≤ _ := by rw [mean_add, mean_const, add_assoc]; exact add_le_add (few_hit _ _) le_rfl
  have hQ : (ν / Q : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp [NeZero.ne Q])
  refine (statDist_le_toReal (by simp [hQ, chance_ne_top]) h).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (by simp [hQ, chance_ne_top]) (chance_ne_top _ _), ENNReal.toReal_add hQ (chance_ne_top _ _),
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Host.twoNonces]

/-- Offers near the ideal ones crowd on a hyperplane with a chance near that of the ideal ones. -/
theorem crowded_le (p : PMF (Fin Q → Offer m)) (hm : 1 ≤ m) (hQ : Q ≤ 2 ^ 199) :
    (chance p (Crowded (5 * m + 10))).toReal ≤ statDist p (ideal m Q) + 1 / 2 ^ 200 := by
  have h := event_le_add_statDist p (ideal m Q) {o | Crowded (5 * m + 10) o}
  have h2 : (chance (ideal m Q) (Crowded (5 * m + 10))).toReal ≤ 1 / 2 ^ 200 := by
    simpa using ENNReal.toReal_mono (by simp) (ideal_crowded hm hQ)
  unfold chance at *
  linarith

theorem lossOnToken : LossOnToken := fun m Q bx bk _ X α Y B rest solve hs hm hQ => by
  have h1 := standsIn m Q bx bk (5 * m + 10) X α Y B rest solve hs
  have h2 := crowded_le ((B.law (opening Q)).map (·.1.offer)) hm (hQ.trans (Nat.pow_le_pow_right two_pos (by norm_num)))
  rw [chance_eq, mean_map, ← chance_eq] at h2
  unfold Host.nearUniform
  push_cast at h1
  linarith

theorem guesserForges : GuesserForges := fun m Q bx bk _ X α Y H rest forged ε h => by
  rw [H.law_guesser, chance_eq, mean_bind]
  simp only [mean_bind]
  calc _ ≤ mean (H.law (opening Q)) fun r => mean (unif (Fin Q)) fun j => ind (j ∉ H.answered bx r.1 r.2) :=
        mean_mono _ fun r hr => mean_mono _ fun j _ => by
          by_cases hj : j ∈ H.answered bx r.1 r.2
          · obtain ⟨R, hR⟩ := (h.1 r hr).1.choose_spec
            rw [if_pos hj, search, dif_pos (h.1 r hr).1]
            exact mean_le _ fun out ho => by rw [ind_neg (not_not.2 ((h.1 r hr).2 j R _ hR out ho))]; exact zero_le
          · rw [ind_pos hj]; exact mean_ind_le_one _ _
    _ ≤ ε := by rw [mean_comm]; exact mean_le _ fun j _ => (chance_eq _ _).symm.trans_le (h.2 j)

/-- Two distributions at distance at most `δ` give advantages that differ by at most `δ`. -/
theorem advantage_le {β : Type} {p p' : PMF β} {δ : ℝ} (h : statDist p p' ≤ δ) (E : β → Prop) (b : ℝ) :
    |(chance p E).toReal - b| ≤ |(chance p' E).toReal - b| + δ := by
  have h1 := (abs_event_sub_le p p' {a | E a}).trans h
  have h2 := abs_sub_le (chance p E).toReal (chance p' E).toReal b
  unfold chance at *
  linarith

theorem lossFactor : LossFactor := fun m Q bx bk _ X α ι _ Y H B rest solve forged wins base F ε ε₀ hs hm hQ hε hF hH hB => by
  have h3 := ENNReal.toReal_le_of_le_ofReal hε (guesserForges m Q bx bk X α Y H rest forged _ hH)
  have h4 := congrArg ENNReal.toReal (event_compl (H.law (guesser Q bx bk rest)) {a | forged a})
  rw [ENNReal.toReal_add (event_ne_top _ _) (event_ne_top _ _), ENNReal.toReal_one] at h4
  have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left
    (advantage_le (lossOnToken m Q bx bk X α Y (B i) rest solve hs hm hQ) (wins i) (base i)) (hF i)
  refine le_trans ?_ h5
  unfold chance at *
  rw [Set.compl_ofPred] at h4
  linarith
end LowerBounds.Reductions.Guess
