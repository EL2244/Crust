import Ml87.Glaze.Joined.Proof.Core.View
import Ml87.Glaze.Centred.JointTest.Proof.RealMass
-- A copy of `Glaze.Joined.Proof.Core.RealMass` at the constants of ML-DSA-87.
/-! # Bounds on the weights of the game -/
noncomputable section
namespace Glaze.Game.Joined.Test.View
open Common Common.KeyOnly Common.Ladder.Inter Function Classical JointTest Core Units
open JointTest.Test.View (mean_indep_map)
open Finset hiding image
open scoped ENNReal
variable {T : Test} {κ : T.Known} {k : Key} {ball : Dig → Out} {A : T.Team} {mk : T.Slot → Prop} {v : T.View} {p : T.Head} {n : ℕ} {done : Prop}
variable (κ k A v) in
/-- The mass of the image of one signer. -/
def mass (i : T.Member) : ℝ≥0∞ := ∑' l, v.loc κ k A i l
/-- Before the value is shown, the signers are independent. -/
theorem real_one (h : v.Ok k ball A done) (hs : v.shown = none) {i} (hi : i ∈ T.crew A) (ψ : T.Loc → ℝ≥0∞) :
    v.real κ k A mk (fun s => ψ (s.drawn i, s.scores i)) =
      v.values * (∏ j ∈ (T.crew A).erase i, v.mass κ k A j) * ∑' l, v.loc κ k A i l * ψ l := by
  have hl : v.last = none := by
    by_contra c
    obtain ⟨-, _, _, -, -, e⟩ := h.last c
    rw [hs] at e; cases e
  have e (l : T.crew A → T.Loc) : (∏ j : T.crew A, v.loc κ k A j (l j)) * ∑' b, v.coin A l b *
      ind (∀ e, v.last = some e → (v.slot A l b).aside A mk = e) * ψ ((v.slot A l b).drawn i, (v.slot A l b).scores i) =
      ∏ j : T.crew A, v.loc κ k A j (l j) * if (j : T.Member) = i then ψ (l j) else 1 := by
    rw [prod_mul_distrib, tsum_eq_single false fun b hb => by rw [coin, hs, Option.elim_none, ind_neg hb, zero_mul, zero_mul],
      prod_eq_single ⟨i, hi⟩ (fun j _ hj => if_neg fun c => hj (Subtype.ext c)) (by simp), if_pos rfl, coin, hs, Option.elim_none,
      ind_pos rfl, ind_pos (by simp [hl]), one_mul, one_mul]
    simp only [slot, dif_pos hi]
  rw [real, tsum_congr e, tsum_prod_pi (fun _ => (none, none))
    fun (j : T.crew A) l => v.loc κ k A j l * if (j : T.Member) = i then ψ l else 1,
    prod_coe_sort (T.crew A) fun j => ∑' l, v.loc κ k A j l * if j = i then ψ l else 1, ← mul_prod_erase _ _ hi,
    mul_assoc v.values, mul_comm (∏ _ ∈ _, _)]
  simp only [if_true]
  congr 2
  exact prod_congr rfl fun j hj => by simp only [if_neg (ne_of_mem_erase hj), mul_one, mass]
/-- The mass of an image reads no score. -/
theorem mass_eq (h : v.Ok k ball A done) (i) : v.mass κ k A i = (v.twists i).elim 1 fun tw =>
    (T.draw κ k A i tw).map (image k.1.2 ·.2) ((v.images i).getD 0) := by
  have e : v.mass κ k A i = mean (T.locLaw κ k A i (v.twists i) (v.scored i))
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
    ∑' s, real κ k A mk { v with shown := some s } g = v.real κ k A mk g := by
  have one (m : ℤ) : ∑' s, ∑' b, (T.coin A) (s - m, b) = 1 := by
    exact ((Equiv.subRight m).tsum_eq fun s => ∑' b, (T.coin A) (s, b)).trans (ENNReal.tsum_prod'.symm.trans (T.coin A).tsum_coe)
  have e (s) : real κ k A mk { v with shown := some s } g = v.values * ∑' l : T.crew A → T.Loc,
      (∏ i : T.crew A, v.loc κ k A i (l i)) * ((∑' b, (T.coin A) (s - ∑ i, (l i).2.elim 0 (·.1), b)) * g (v.slot A l false)) := by
    refine congrArg _ (tsum_congr fun l => congrArg _ ?_)
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun b => ?_
    rw [ind_pos (by simp [hl]), mul_one, ← hg (v.slot A l false) (some s) b]; rfl
  rw [tsum_congr e, ENNReal.tsum_mul_left, ENNReal.tsum_comm, real]
  refine congrArg _ (tsum_congr fun l => ?_)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, one, one_mul,
    tsum_eq_single false fun b hb => by rw [coin, hs, Option.elim_none, ind_neg hb, zero_mul, zero_mul],
    coin, hs, Option.elim_none, ind_pos rfl, ind_pos (by simp [hl]), one_mul, one_mul]
/-- Once the value is shown, the weights are masses of the joint distribution. -/
theorem real_joint {s} (hs : v.shown = some s) {tw : T.crew A → T.Twist} {c : T.crew A → Chal}
    {w : T.crew A → Common.Vec 8 Fq} (htw : ∀ i : T.crew A, v.twists i = some (tw i))
    (hc : ∀ i : T.crew A, v.scored i = some (c i)) (hw : ∀ i : T.crew A, v.images i = some (w i)) {g : T.Slot → ℝ≥0∞}
    (Γ : (T.crew A → Pair) → Bool → ℝ≥0∞) (hg : ∀ l b, (∀ i : T.crew A, ∃ d, (l i).1 = some (tw i, d)) → ind (∀ e, v.last = some e → (v.slot A l b).aside A mk = e) * g (v.slot A l b) ≤
      Γ (fun i => (l i).1.elim 0 (·.2.2)) b) :
    v.real κ k A mk g ≤ v.values * mean (T.joint κ k A tw c) fun x =>
      ind ((fun i => image k.1.2 (x.1 i)) = w ∧ x.2.1 = s) * Γ x.1 x.2.2 := by
  let f : T.Loc → Pair × ℤ := fun l => (l.1.elim 0 (·.2.2), l.2.elim 0 (·.1))
  have e (i : T.crew A) : (do let d ← T.draw κ k A i (tw i); pure (d.2, (← T.score κ k A i d.1 (c i)).1) : PMF _) =
      (T.locLaw κ k A i (some (tw i)) (some (c i))).map f := by
    rw [locLaw, PMF.map_bind]
    exact congrArg _ (funext fun d => by rw [PMF.map_comp]; rfl)
  rw [real, joint, mean_bind', funext e, mean_indep_map]
  refine mul_le_mul_right (ENNReal.tsum_le_tsum fun l => ?_) _
  simp only [loc, htw, hc, hw, prod_mul_distrib, mul_assoc]
  by_cases t : ∀ i : T.crew A, ∃ d, (l i).1 = some (tw i, d)
  swap
  · obtain ⟨i, hi⟩ := not_forall.1 t
    rw [prod_eq_zero (mem_univ i) (by_contra fun z => hi ?_), zero_mul]
    · exact zero_le
    obtain ⟨d, -, m⟩ := (PMF.mem_support_bind_iff ..).1 z
    obtain ⟨_, -, m⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨d, m ▸ rfl⟩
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
  refine mul_le_mul' le_rfl ((hg l b t).trans (le_of_eq ?_))
  refine Eq.symm ((mean_pure ..).trans ?_)
  rw [ind_pos ⟨im, sub_add_cancel ..⟩, one_mul]
theorem Ok.full (h : v.Ok k ball A done) (hs : v.shown ≠ none) : ∃ (tw : T.crew A → T.Twist) (c : T.crew A → Chal)
    (w : T.crew A → Common.Vec 8 Fq), (∀ i : T.crew A, v.twists i = some (tw i)) ∧
    (∀ i : T.crew A, v.scored i = some (c i)) ∧ ∀ i : T.crew A, v.images i = some (w i) := by
  have a (i : T.crew A) := Option.ne_none_iff_exists'.1 (h.shown hs i i.2)
  choose c hc using a
  have b (i : T.crew A) := Option.ne_none_iff_exists'.1 (h.score i _ (hc i)).1
  have d (i : T.crew A) := Option.ne_none_iff_exists'.1 (mt (h.twist i).1 (h.score i _ (hc i)).1)
  choose w hw using b
  choose tw ht using d
  exact ⟨tw, c, w, ht, hc, hw⟩
theorem flat_eq {w : T.crew A → Common.Vec 8 Fq} (hw : ∀ i : T.crew A, v.images i = some (w i)) :
    v.flat A = ∏ i, inside (w i) := by
  rw [flat, ← prod_coe_sort]
  exact prod_congr rfl fun i _ => by rw [hw]; rfl
variable {good : T.Known → Key → Prop} {F : Figures} (meets : T.Meets good F) (hk : good κ k)
include meets in
theorem pow_crew (A : T.Team) : ENNReal.ofReal F.k ^ #(T.crew A) ≤ .ofReal F.k ^ F.h :=
  pow_le_pow_right₀ (ENNReal.one_le_ofReal.2 meets.ranges.1) (meets.crews A).2
include meets hk
theorem mass_le (h : v.Ok k ball A done) {i} (hi : i ∈ T.crew A) : v.mass κ k A i ≤ .ofReal F.k * (v.images i).elim 1 inside := by
  rw [mass_eq h]
  cases a : v.twists i with
  | none => rw [(h.twist i).1 a]; simpa using meets.ranges.1
  | some tw =>
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (mt (h.twist i).2 (by simp [a]))
    rw [hw]; exact meets.flat κ k hk _ i hi tw w
theorem real_hidden (h : v.Ok k ball A done) (hs : v.shown = none) :
    (v.real κ k A mk fun _ => 1) ≤ .ofReal F.k ^ F.h * v.flat A * v.values := by
  obtain ⟨i, hi⟩ := (meets.crews A).1
  rw [real_one h hs hi fun _ => 1]
  simp only [mul_one]
  rw [mul_assoc, ← mass, prod_erase_mul _ _ hi]
  calc _ ≤ v.values * (.ofReal F.k ^ F.h * v.flat A) := by
        refine mul_le_mul_right ((prod_le_prod' fun j hj => mass_le meets hk h hj).trans ?_) _
        rw [prod_mul_distrib, prod_const]; exact mul_le_mul_left (pow_crew meets _) _
    _ = _ := by ring
theorem real_plain (h : v.Ok k ball A done) {s} (hs : v.shown = some s) (hl : v.last = none) (g : Bool → ℝ≥0∞) :
    (v.real κ k A mk fun t => g t.plain) ≤ .ofReal F.k ^ F.h * v.flat A * v.values * ∑' b, T.total A (s, b) * g b := by
  obtain ⟨tw, c, w, ht, hc, hw⟩ := h.full (by simp [hs])
  refine (real_joint hs ht hc hw (fun _ b => g b) fun l b _ => mul_le_of_le_one_left' (ind_le_one _)).trans ?_
  have e := mean_map (T.joint κ k A tw c) (fun x => (fun i => image k.1.2 (x.1 i), x.2))
    fun z => ind (z.1 = w ∧ z.2.1 = s) * g z.2.2
  rw [← e, mean, ENNReal.tsum_prod', tsum_eq_single w fun w' ne => by simp [ind, ne], ENNReal.tsum_prod',
    tsum_eq_single s fun s' ne => by simp [ind, ne]]
  calc _ ≤ v.values * ∑' b, .ofReal F.k ^ F.h * v.flat A * (T.total A (s, b) * g b) := by
        refine mul_le_mul_right (ENNReal.tsum_le_tsum fun b => ?_) _
        rw [ind_pos ⟨rfl, rfl⟩, one_mul, ← mul_assoc, flat_eq hw]
        refine mul_le_mul_left ((meets.shown κ k hk _ tw c (fun i => (h.score i _ (hc i)).2) w (s, b)).trans ?_) _
        gcongr ?_ * _ * _; exact pow_crew meets _
    _ = _ := by rw [ENNReal.tsum_mul_left]; ring
/-- A release with no mark, where no mark means that the coin is plain, that `S` holds and that the nonces lie outside `B`, for a weight `Ξ` as in the premise on releases. -/
theorem real_released (h : v.Ok k ball A done) {s e} (hs : v.shown = some s) (hl : v.last = some e) (he : ¬ e.2)
    {tw : T.crew A → T.Twist} (htw : ∀ i : T.crew A, v.twists i = some (tw i)) {Ξ : (T.crew A → Pair) → ℤ → ℝ≥0∞} {B : (T.crew A → Pair) → Prop} {S : Prop}
    (hm : ∀ l b, (∀ i : T.crew A, ∃ d, (l i).1 = some (tw i, d)) → ¬ mk (v.slot A l b) → b = true ∧ S ∧ ¬ B fun i => (l i).1.elim 0 (·.2.2))
    (hΞ : ∀ y s, ¬ B y → let w i := image k.1.2 (y i)
      T.joint κ k A tw (fun _ => v.chal) (y, s, true) ≤ .ofReal F.k ^ #(T.crew A) * (∏ i, inside (w i)) * T.top A s * T.onCosets κ k A v.chal w y * Ξ y s) :
    (v.real κ k A mk fun _ => 1) ≤ .ofReal F.k ^ F.h * v.flat A * v.values * T.top A s * ind S * v.nonces κ k A * Ξ (fun i => e.1 i) s := by
  obtain ⟨-, _, w, -, -, hw⟩ := h.full (by simp [hs])
  obtain ⟨-, c, s', b, hc, -⟩ := h.last (by simp [hl])
  have ch : v.chal = c := by rw [chal, b]; rfl
  let y : T.crew A → Pair := fun i => e.1 i
  let P := (S ∧ ¬ B y) ∧ ∀ j ∉ T.crew A, e.1 j = 0
  refine (real_joint hs htw (c := fun _ => v.chal) (fun i => ch ▸ hc i i.2) hw (fun x b => ind (x = y ∧ b = true) * ind P)
    fun l p t => ?_).trans ?_
  · rw [mul_one, ← ind_and]
    refine ind_mono fun q => ?_
    have q := q e hl
    have ok := hm l p t fun m => he (q ▸ m)
    have ey : (fun i => (l i).1.elim 0 (·.2.2)) = y := funext fun i => by simp only [y, ← q, Slot.aside, slot, i.2, if_true, dif_pos]
    refine ⟨⟨ey, ok.1⟩, ⟨ok.2.1, ey ▸ ok.2.2⟩, fun j hj => ?_⟩
    rw [← q]; exact if_neg hj
  have one : mean (T.joint κ k A tw fun _ => v.chal) (fun x => ind ((fun i => image k.1.2 (x.1 i)) = w ∧ x.2.1 = s) *
      (ind (x.1 = y ∧ x.2.2 = true) * ind P)) ≤
      ind ((fun i => image k.1.2 (y i)) = w ∧ P) * T.joint κ k A tw (fun _ => v.chal) (y, s, true) := by
    rw [← mean_ind_eq, ← mean_mul]
    refine mean_mono _ fun x _ => ?_
    simp only [← ind_and]
    exact ind_mono fun ⟨⟨a, b⟩, ⟨c, d⟩, e⟩ => ⟨⟨c ▸ a, e⟩, Prod.ext c (Prod.ext b d)⟩
  refine (mul_le_mul_right one _).trans ?_
  by_cases z : (fun i => image k.1.2 (y i)) = w ∧ P
  swap
  · rw [ind_neg z, zero_mul, mul_zero]; exact zero_le
  have cs : v.cosets κ k A = T.onCosets κ k A v.chal w := by simp only [cosets, hw, Option.getD_some]
  have := hΞ y s z.2.1.2
  simp only [z.1, fun i => congrFun z.1 i] at this
  rw [ind_pos z, one_mul, ind_pos z.2.1.1, nonces, hl, Option.elim_some, ind_pos ⟨he, z.2.2⟩, cs, flat_eq hw]
  calc _ ≤ v.values * (.ofReal F.k ^ F.h * (∏ i, inside (w i)) * T.top A s * T.onCosets κ k A v.chal w y * Ξ y s) := by
        refine mul_le_mul_right (this.trans ?_) _
        gcongr ?_ * _ * _ * _ * _; exact pow_crew meets _
    _ = _ := by ring
end Glaze.Game.Joined.Test.View
