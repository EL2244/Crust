import Ml87.Glaze.Centred.JointTest.Proof.Weights
-- A copy of `Glaze.Centred.JointTest.Proof.RealMass` at the constants of ML-DSA-87.
/-! # Bounds on the weights of the game -/
noncomputable section
namespace JointTest.Test.View
open Common Common.KeyOnly Common.Ladder.Inter Function Classical Proof
open Finset hiding image
open scoped ENNReal
variable {T : Test} {good : T.Known → Key → Prop} {n : Figures} {κ : T.Known} {k : Key} {ball : Dig → Out} {v : T.View}

variable (κ k v) in
/-- The mass of the image of one signer. -/
def mass (i : T.Member) : ℝ≥0∞ := ∑' l, v.loc κ k i l
/-- Before the value is shown, the signers are independent. -/
theorem real_one (h : v.Ok k ball) (hs : v.shown = none) {i} (hi : i ∈ T.crew v.team) (ψ : T.Loc → ℝ≥0∞) :
    v.real κ k (fun s => ψ (s.drawn i, s.scores i)) =
      v.tossMass * v.values * (∏ j ∈ (T.crew v.team).erase i, v.mass κ k j) * ∑' l, v.loc κ k i l * ψ l := by
  have hl : v.last = none := by
    by_contra c
    obtain ⟨-, _, _, _, _, -, -, -, e⟩ := h.last c
    rw [hs] at e; cases e
  have e (l : T.crew v.team → T.Loc) : (∏ j : T.crew v.team, v.loc κ k j (l j)) * ∑' b, v.coin l b *
      ind (∀ e, v.last = some e → (v.slot l b).extra = e) * ψ ((v.slot l b).drawn i, (v.slot l b).scores i) =
      ∏ j : T.crew v.team, v.loc κ k j (l j) * if (j : T.Member) = i then ψ (l j) else 1 := by
    rw [prod_mul_distrib, tsum_eq_single false fun b hb => by rw [coin, hs, Option.elim_none, ind_neg hb, zero_mul, zero_mul],
      prod_eq_single ⟨i, hi⟩ (fun j _ hj => if_neg fun c => hj (Subtype.ext c)) (by simp), if_pos rfl, coin, hs, Option.elim_none,
      ind_pos rfl, ind_pos (by simp [hl]), one_mul, one_mul]
    simp only [slot, dif_pos hi]
  rw [real, tsum_congr e, tsum_prod_pi (fun _ => (none, none))
    fun (j : T.crew v.team) l => v.loc κ k j l * if (j : T.Member) = i then ψ l else 1,
    prod_coe_sort (T.crew v.team) fun j => ∑' l, v.loc κ k j l * if j = i then ψ l else 1, ← mul_prod_erase _ _ hi,
    mul_assoc (_ * _), mul_comm (∏ _ ∈ _, _)]
  simp only [if_true]
  congr 2
  exact prod_congr rfl fun j hj => by simp only [if_neg (ne_of_mem_erase hj), mul_one, mass]
/-- The mass of an image reads no score. -/
theorem mass_eq (h : v.Ok k ball) (i) : v.mass κ k i = (v.twists i).elim 1 fun tw =>
    (T.draw κ k v.team i tw).map (image k.1.2 ·.2) ((v.images i).getD 0) := by
  have e : v.mass κ k i = mean (T.locLaw κ k v.team i (v.twists i) (v.scored i))
    fun l => ind (l.1.map (image k.1.2 ·.2.2) = v.images i) := rfl
  rw [e]
  cases a : v.twists i with
  | none => rw [(h.twist i).1 a, locLaw]; exact (mean_pure ..).trans (ind_pos rfl)
  | some tw =>
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (mt (h.twist i).2 (by simp [a]))
    rw [hw, Option.elim_some, Option.getD_some, ← mean_ind_eq, mean_map]
    cases v.scored i with
    | none => rw [locLaw, mean_map]; simp
    | some c => rw [locLaw, mean_bind]; simp only [mean_map, Option.map_some, Option.some.injEq, mean_const]
/-- The values that the last score can show share the weight of the view that shows none. -/
theorem real_shown (hs : v.shown = none) (hl : v.last = none) {g : T.Slot → ℝ≥0∞}
    (hg : ∀ s o b, g { s with shown := o, plain := b } = g s) :
    ∑' s, real κ k { v with shown := some s } g = v.real κ k g := by
  have one (m : ℤ) : ∑' s, ∑' b, (T.coin v.team) (s - m, b) = 1 := by
    exact ((Equiv.subRight m).tsum_eq fun s => ∑' b, (T.coin v.team) (s, b)).trans (ENNReal.tsum_prod'.symm.trans (T.coin v.team).tsum_coe)
  have e (s) : real κ k { v with shown := some s } g = v.tossMass * v.values * ∑' l : T.crew v.team → T.Loc,
      (∏ i : T.crew v.team, v.loc κ k i (l i)) * ((∑' b, (T.coin v.team) (s - ∑ i, (l i).2.elim 0 (·.1), b)) * g (v.slot l false)) := by
    refine congrArg _ (tsum_congr fun l => congrArg _ ?_)
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun b => ?_
    rw [ind_pos (by simp [hl]), mul_one, ← hg (v.slot l false) (some s) b]; rfl
  rw [tsum_congr e, ENNReal.tsum_mul_left, ENNReal.tsum_comm, real]
  refine congrArg _ (tsum_congr fun l => ?_)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, one, one_mul,
    tsum_eq_single false fun b hb => by rw [coin, hs, Option.elim_none, ind_neg hb, zero_mul, zero_mul],
    coin, hs, Option.elim_none, ind_pos rfl, ind_pos (by simp [hl]), one_mul, one_mul]
theorem mean_indep_map {ι β γ : Type} [Fintype ι] [Nonempty β] (p : ι → PMF β) (f : β → γ) (g : (ι → γ) → ℝ≥0∞) :
    mean (indep fun i => (p i).map f) g = ∑' l : ι → β, (∏ i, p i (l i)) * g fun i => f (l i) := by
  have e (d : ι → γ) : (indep fun i => (p i).map f) d = ∑' l : ι → β, (∏ i, p i (l i)) * point (fun i => f (l i)) d := by
    rw [indep_apply]
    simp only [← prod_point, ← prod_mul_distrib]
    rw [tsum_prod_pi (fun _ => Classical.arbitrary β) fun i b => p i b * point (f b) (d i)]
    refine prod_congr rfl fun i _ => ?_
    rw [← mean_ind_eq, mean_map]
    exact tsum_congr fun b => congrArg _ (by simp only [ind, point, eq_comm])
  simp only [mean, e, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun l => by simp only [mul_assoc, ENNReal.tsum_mul_left, tsum_point]
/-- Once the value is shown, the weights are masses of the joint distribution. -/
theorem real_joint {s} (hs : v.shown = some s) {tw : T.crew v.team → T.Twist} {c : T.crew v.team → Chal}
    {w : T.crew v.team → Common.Vec 8 Fq} (htw : ∀ i : T.crew v.team, v.twists i = some (tw i))
    (hc : ∀ i : T.crew v.team, v.scored i = some (c i)) (hw : ∀ i : T.crew v.team, v.images i = some (w i)) {g : T.Slot → ℝ≥0∞}
    (Γ : (T.crew v.team → Pair) → Bool → ℝ≥0∞) (hg : ∀ l b, ind (∀ e, v.last = some e → (v.slot l b).extra = e) * g (v.slot l b) ≤
      Γ (fun i => (l i).1.elim 0 (·.2.2)) b) :
    v.real κ k g ≤ v.tossMass * v.values * mean (T.joint κ k v.team tw c) fun x =>
      ind ((fun i => image k.1.2 (x.1 i)) = w ∧ x.2.1 = s) * Γ x.1 x.2.2 := by
  let f : T.Loc → Pair × ℤ := fun l => (l.1.elim 0 (·.2.2), l.2.elim 0 (·.1))
  have e (i : T.crew v.team) : (do let d ← T.draw κ k v.team i (tw i); pure (d.2, (← T.score κ k v.team i d.1 (c i)).1) : PMF _) =
      (T.locLaw κ k v.team i (some (tw i)) (some (c i))).map f := by
    rw [locLaw, PMF.map_bind]
    exact congrArg _ (funext fun d => by rw [PMF.map_comp]; rfl)
  rw [real, joint, mean_bind', funext e, mean_indep_map]
  refine mul_le_mul_right (ENNReal.tsum_le_tsum fun l => ?_) _
  simp only [loc, htw, hc, hw, prod_mul_distrib, mul_assoc]
  refine mul_le_mul_right ?_ _
  by_cases a : ∀ i, (l i).1.map (image k.1.2 ·.2.2) = some (w i)
  swap
  · push Not at a
    obtain ⟨i, hi⟩ := a
    rw [prod_eq_zero (mem_univ i) (ind_neg hi), zero_mul]; exact zero_le
  have im : (fun i => image k.1.2 (f (l i)).1) = w := funext fun i => by
    have := a i
    cases b : (l i).1 with
    | none => rw [b] at this; cases this
    | some d => rw [b] at this; simp only [f, b]; exact Option.some.inj this
  rw [prod_eq_one fun i _ => ind_pos (a i), one_mul, mean_bind', mean, ENNReal.tsum_prod']
  refine le_trans (ENNReal.tsum_le_tsum fun b => ?_) (le_of_eq_of_le (by rfl) (ENNReal.le_tsum (s - ∑ i, (f (l i)).2)))
  rw [coin, hs, Option.elim_some]
  refine mul_le_mul' le_rfl ((hg l b).trans (le_of_eq ?_))
  refine Eq.symm ((mean_pure ..).trans ?_)
  rw [ind_pos ⟨im, sub_add_cancel ..⟩, one_mul]
theorem Ok.full (h : v.Ok k ball) (hs : v.shown ≠ none) : ∃ (tw : T.crew v.team → T.Twist) (c : T.crew v.team → Chal)
    (w : T.crew v.team → Common.Vec 8 Fq), (∀ i : T.crew v.team, v.twists i = some (tw i)) ∧
    (∀ i : T.crew v.team, v.scored i = some (c i)) ∧ ∀ i : T.crew v.team, v.images i = some (w i) := by
  have a (i : T.crew v.team) := Option.ne_none_iff_exists'.1 (h.shown hs i i.2)
  choose c hc using a
  have b (i : T.crew v.team) := Option.ne_none_iff_exists'.1 (h.score i _ (hc i)).1
  have d (i : T.crew v.team) := Option.ne_none_iff_exists'.1 (mt (h.twist i).1 (h.score i _ (hc i)).1)
  choose w hw using b
  choose tw ht using d
  exact ⟨tw, c, w, ht, hc, hw⟩
theorem flat_eq {w : T.crew v.team → Common.Vec 8 Fq} (hw : ∀ i : T.crew v.team, v.images i = some (w i)) :
    v.flat = ∏ i, inside (w i) := by
  rw [flat, ← prod_coe_sort]
  exact prod_congr rfl fun i _ => by rw [hw]; rfl
variable (meets : T.Meets good n) (hk : good κ k)
include meets in
theorem pow_crew (A : T.Team) : ENNReal.ofReal n.k ^ #(T.crew A) ≤ .ofReal n.k ^ n.h :=
  pow_le_pow_right₀ (ENNReal.one_le_ofReal.2 meets.ranges.1) (meets.crews A).2
include meets hk
theorem mass_le (h : v.Ok k ball) {i} (hi : i ∈ T.crew v.team) : v.mass κ k i ≤ .ofReal n.k * (v.images i).elim 1 inside := by
  rw [mass_eq h]
  cases a : v.twists i with
  | none => rw [(h.twist i).1 a]; simpa using meets.ranges.1
  | some tw =>
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (mt (h.twist i).2 (by simp [a]))
    rw [hw]; exact meets.flat κ k hk _ i hi tw w
theorem real_hidden (h : v.Ok k ball) (hs : v.shown = none) :
    (v.real κ k fun _ => 1) ≤ .ofReal n.k ^ n.h * v.flat * v.values * v.tossMass := by
  obtain ⟨i, hi⟩ := (meets.crews v.team).1
  rw [real_one h hs hi fun _ => 1]
  simp only [mul_one]
  rw [mul_assoc, ← mass, prod_erase_mul _ _ hi]
  calc _ ≤ v.tossMass * v.values * (.ofReal n.k ^ n.h * v.flat) := by
        refine mul_le_mul_right ((prod_le_prod' fun j hj => mass_le meets hk h hj).trans ?_) _
        rw [prod_mul_distrib, prod_const]; exact mul_le_mul_left (pow_crew meets _) _
    _ = _ := by ring
theorem real_plain (h : v.Ok k ball) {s} (hs : v.shown = some s) (hl : v.last = none) (g : Bool → ℝ≥0∞) :
    (v.real κ k fun t => g t.plain) ≤ .ofReal n.k ^ n.h * v.flat * v.values * v.tossMass * ∑' b, T.total v.team (s, b) * g b := by
  obtain ⟨tw, c, w, ht, hc, hw⟩ := h.full (by simp [hs])
  refine (real_joint hs ht hc hw (fun _ b => g b) fun l b => mul_le_of_le_one_left' (ind_le_one _)).trans ?_
  have e := mean_map (T.joint κ k v.team tw c) (fun x => (fun i => image k.1.2 (x.1 i), x.2))
    fun z => ind (z.1 = w ∧ z.2.1 = s) * g z.2.2
  rw [← e, mean, ENNReal.tsum_prod', tsum_eq_single w fun w' ne => by simp [ind, ne], ENNReal.tsum_prod',
    tsum_eq_single s fun s' ne => by simp [ind, ne]]
  calc _ ≤ v.tossMass * v.values * ∑' b, .ofReal n.k ^ n.h * v.flat * (T.total v.team (s, b) * g b) := by
        refine mul_le_mul_right (ENNReal.tsum_le_tsum fun b => ?_) _
        rw [ind_pos ⟨rfl, rfl⟩, one_mul, ← mul_assoc, flat_eq hw]
        refine mul_le_mul_left ((meets.shown κ k hk _ tw c (fun i => (h.score i _ (hc i)).2) w (s, b)).trans ?_) _
        gcongr ?_ * _ * _; exact pow_crew meets _
    _ = _ := by rw [ENNReal.tsum_mul_left]; ring
/-- A release with no mark, for a weight `Ξ` as in the premise on releases. -/
theorem real_released (h : v.Ok k ball) {s e t} (hs : v.shown = some s) (hl : v.last = some e) (he : ¬ e.2) (ht : v.tossed = some t)
    {tw : T.crew v.team → T.Twist} (htw : ∀ i : T.crew v.team, v.twists i = some (tw i)) {Ξ : (T.crew v.team → Pair) → ℤ → ℝ≥0∞}
    (hΞ : ∀ y s, let w i := image k.1.2 (y i)
      T.joint κ k v.team tw (fun _ => v.chal) (y, s, true) ≤ .ofReal n.k ^ #(T.crew v.team) * (∏ i, inside (w i)) *
        T.top v.team s * T.onCosets κ k v.team v.chal w y * Ξ y s) :
    (v.real κ k fun _ => 1) ≤ .ofReal n.k ^ n.h * v.flat * v.values * v.tossMass * T.top v.team s *
      ind (T.safe v.team t.1 t.2 v.chal s) * v.nonces κ k * Ξ (fun i => e.1 i) s := by
  obtain ⟨-, _, w, -, -, hw⟩ := h.full (by simp [hs])
  obtain ⟨-, e', ω, c, s', a, b, hc, -⟩ := h.last (by simp [hl])
  have ch : v.chal = c := by rw [chal, b]; rfl
  let y : T.crew v.team → Pair := fun i => e.1 i
  let P := T.safe v.team t.1 t.2 v.chal s ∧ ∀ j ∉ T.crew v.team, e.1 j = 0
  refine (real_joint hs htw (c := fun _ => v.chal) (fun i => ch ▸ hc i i.2) hw (fun x b => ind (x = y ∧ b = true) * ind P)
    fun l p => ?_).trans ?_
  · rw [mul_one, ← ind_and]
    refine ind_mono fun q => ?_
    have q := q e hl
    have m : ¬ (v.slot l p).Marked := fun m => he (q ▸ m)
    have ok : p ∧ T.safe v.team t.1 t.2 v.chal s := by
      by_contra z
      exact m ⟨t.1, t.2, c, True, s, ht, b, hs, ch ▸ z⟩
    refine ⟨⟨funext fun i => ?_, ok.1⟩, ok.2, fun j hj => ?_⟩
    · simp only [y, ← q, Slot.extra, slot, i.2, if_true, dif_pos]
    · rw [← q]; exact if_neg hj
  have one : mean (T.joint κ k v.team tw fun _ => v.chal) (fun x => ind ((fun i => image k.1.2 (x.1 i)) = w ∧ x.2.1 = s) *
      (ind (x.1 = y ∧ x.2.2 = true) * ind P)) ≤
      ind ((fun i => image k.1.2 (y i)) = w ∧ P) * T.joint κ k v.team tw (fun _ => v.chal) (y, s, true) := by
    rw [← mean_ind_eq, ← mean_mul]
    refine mean_mono _ fun x _ => ?_
    simp only [← ind_and]
    exact ind_mono fun ⟨⟨a, b⟩, ⟨c, d⟩, e⟩ => ⟨⟨c ▸ a, e⟩, Prod.ext c (Prod.ext b d)⟩
  refine (mul_le_mul_right one _).trans ?_
  by_cases z : (fun i => image k.1.2 (y i)) = w ∧ P
  swap
  · rw [ind_neg z, zero_mul, mul_zero]; exact zero_le
  have cs : v.cosets κ k = T.onCosets κ k v.team v.chal w := by simp only [cosets, hw, Option.getD_some]
  have := hΞ y s
  simp only [z.1, fun i => congrFun z.1 i] at this
  rw [ind_pos z, one_mul, ind_pos z.2.1, nonces, hl, Option.elim_some, ind_pos ⟨he, z.2.2⟩, cs, flat_eq hw]
  calc _ ≤ v.tossMass * v.values * (.ofReal n.k ^ n.h * (∏ i, inside (w i)) * T.top v.team s *
        T.onCosets κ k v.team v.chal w y * Ξ y s) := by
        refine mul_le_mul_right (this.trans ?_) _
        gcongr ?_ * _ * _ * _ * _; exact pow_crew meets _
    _ = _ := by ring
end JointTest.Test.View
