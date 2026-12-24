import MoulinHelped.Adaptive.Proof.LiesBase
/-! # The price of a first miss in the static game, from the parts -/
open Common.Hop MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Liar
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Brief (Call Trail Caller Fits boxL boxR boxI stage)
open MoulinHelped.Adaptive.Gap (blank)
open MoulinHelped.Adaptive.Queue (caller bleached)
open scoped ENNReal
variable {G : Setup} {α : Type} {g : Oracles}

/-! ## Numbers -/
omit [Bad] in
theorem rates_le : rateP ≤ (2 ^ 175)⁻¹ ∧ rateQ ≤ (2 ^ 183)⁻¹ := by
  have c4 : 2 ^ 175 ≤ Fintype.card MacField.K := by rw [MacField.card_F4]; decide +kernel
  have c8 : 2 ^ 183 ≤ Fintype.card MacField.Kq := by rw [MacField.card_F8]; norm_num [q]
  exact ⟨ENNReal.inv_le_inv.2 (by exact_mod_cast c4), ENNReal.inv_le_inv.2 (by exact_mod_cast c8)⟩
omit [Bad] in
theorem inv_pow (n k : ℕ) : ((2 : ℝ≥0∞) ^ n)⁻¹ = 2 ^ k * (2 ^ (k + n))⁻¹ := by
  rw [pow_add, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
omit [Bad] in
theorem prices_le : 32 * (2 * rateQ + 2 * (rateP + 2 * rateQ)) + (2 ^ 183)⁻¹ ≤ (2 ^ 168)⁻¹ := by
  obtain ⟨h1, h2⟩ := rates_le
  rw [inv_pow 175 8] at h1
  rw [inv_pow 168 15]
  generalize rateP = a, rateQ = b, ((2 : ℝ≥0∞) ^ 183)⁻¹ = x at h1 h2 ⊢
  calc _ ≤ 32 * (2 * x + 2 * (2 ^ 8 * x + 2 * x)) + x := by gcongr
    _ = 16577 * x := by ring
    _ ≤ 2 ^ 15 * x := mul_le_mul_left (by norm_num) _
omit [Bad] in
theorem price_le (x : Step) : price x ≤ 1 := by
  have s (v) : (served v : ℝ≥0∞) ≤ 32 := by exact_mod_cast (card_filter_le _ _).trans_eq (card_range 32)
  have top : 32 * (2 * rateQ + 2 * (rateP + 2 * rateQ)) ≤ 1 :=
    (le_self_add.trans prices_le).trans (ENNReal.inv_le_one.2 (one_le_pow₀ one_le_two))
  cases x with
  | accept v => exact (mul_le_mul' (s v) le_self_add).trans top
  | release v => exact (mul_le_mul' (s v) le_add_self).trans top
  | _ => exact zero_le
omit [Bad] in
theorem weighs_le (s : State G) (c r) : weighs g s c r ≤ 1 := by
  unfold weighs; cases upcoming g s c r
  exacts [zero_le, price_le _]

/-! ## The box -/
theorem fits_watch {veil bad} {l : Trail G} {x z} (o : Brief.Ok l x) : ∀ r ∈ (watch (Brief.lazy veil) bad x z).support, Fits x r.1 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases x with no | c
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; rfl
  · intro k
    rw [Brief.lazy, if_pos (by rw [o.1.holds, if_pos k]; trivial)] at hy
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; rfl
theorem live_served {c : Call G} (F : c.Formed) {v} (e : ∀ τ, Brief.names c.step τ → v τ ≠ none) : c.live.length ≤ served v := by
  rw [← List.toFinset_card_of_nodup (Brief.live_nodup F)]
  exact card_le_card fun τ h => have h := List.mem_toFinset.1 h
    mem_filter.2 ⟨mem_range.2 (Brief.live_lt F h), e τ (of_decide_eq_true (List.mem_filter.1 h).2)⟩
theorem fee_le {c : Call G} (F : c.Formed) : 2 * (fee c + if stage c.step = 3 ∧ c.live ≠ [] then 2 * rateQ else 0) ≤ price c.step := by
  rcases F.steps with ⟨A, i, e⟩ | ⟨x, e⟩ | ⟨v, e⟩ | ⟨v, e⟩
  · simp [fee, e, stage]
  · simp [fee, e, stage]
  · have : (c.live.length : ℝ≥0∞) ≤ served v := by exact_mod_cast live_served F fun τ h => by rwa [e] at h
    simp only [fee, e, stage, price, if_true, Nat.reduceEqDiff, false_and, if_false, add_zero]
    rw [mul_left_comm]; exact mul_le_mul_left this _
  · have n : (c.live.length : ℝ≥0∞) ≤ served v := by exact_mod_cast live_served F fun τ h => by rwa [e] at h
    simp only [fee, e, stage, price, if_true, Nat.reduceEqDiff, true_and, if_false]
    refine le_trans ?_ (mul_le_mul_left n _)
    rw [mul_left_comm, mul_add (c.live.length : ℝ≥0∞)]
    refine mul_le_mul_right (add_le_add_right ?_ _) _
    split_ifs with h
    · exact le_mul_of_one_le_left zero_le (by exact_mod_cast List.length_pos_iff.2 h)
    · exact zero_le
omit [Bad] in
theorem clean_add (h bad) (f f' : α → Brief.Box G → Truth G → ℝ≥0∞) (A : Caller G α) :
    clean h bad (fun a b t => f a b t + f' a b t) A = clean h bad f A + clean h bad f' A := by
  unfold clean; rw [← val_plus]
  exact congrArg (Hop.val _ · A _) (funext₂ fun a z => by split_ifs <;> simp)
theorem ratio_of (masks : MasksBoth) (verdicts : Verdicts) : Ratio := by
  intro G α A fc small names
  obtain ⟨m1, m2⟩ := masks G α A fc small names
  let v (c : Call G) : ℝ≥0∞ := if stage c.step = 3 ∧ c.live ≠ [] then 2 * rateQ else 0
  have split : clean boxI Passes (fun a b t => (fc a).elim 0 fun c => fee c + if Passes b t (.inr c) then 1 else 0) A =
      clean boxI Passes (fun a _ _ => (fc a).elim 0 fee) A + clean boxI Passes (fun a b t => if ∃ c ∈ fc a, Passes b t (.inr c) then 1 else 0) A := by
    rw [← clean_add]
    exact congrArg (clean _ _ · A) (funext₃ fun a b t => by cases fc a <;> simp)
  have join : clean boxI Passes (fun a _ _ => (fc a).elim 0 fee) A + clean boxI Passes (fun a _ _ => (fc a).elim 0 v) A =
      clean boxI Passes (fun a _ _ => (fc a).elim 0 fun c => fee c + v c) A := by
    rw [← clean_add]
    exact congrArg (clean _ _ · A) (funext₃ fun a b t => by cases fc a <;> simp)
  refine (m1.trans_eq split).trans (((add_le_add_right (verdicts G α A fc small names) _).trans_eq join).trans ((m2 _).trans ?_))
  rw [clean, ← val_mul]
  refine val_obeys_le (fun _ _ => True) (fun l t x _ o r hr => ⟨fits_watch o.1 r hr, trivial⟩) (fun a l t _ e => ?_) A [] _ names trivial
  rcases h : fc a with _ | c
  · simp
  · split_ifs
    · simp
    · exact fee_le (e c h).1.1

/-! ## The game -/
omit [Bad] in
theorem marked_blank (s : State G) : (blank s).Marked = s.Marked := funext₂ fun j d => by
  simp only [State.Marked, blank, List.map_map]; rfl
theorem told_blank (s : State G) : Told g (blank s) ↔ Told g s := by unfold Told; rw [marked_blank]; rfl
theorem nice_blank (s : State G) : Nice g (blank s) ↔ Nice g s := by
  have e := marked_blank s
  constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩
  · rw [Queue.lied_blank, told_blank] at h1; rw [e] at h2 h3 h5; exact ⟨h1, h2, h3, h4, h5⟩
  · rw [← Queue.lied_blank, ← told_blank] at h1; rw [← e] at h2 h3 h5; exact ⟨h1, h2, h3, h4, h5⟩
theorem Bound.nice (nices : Nices) (hG : G.Ok) {y y'} (B : Bound (G := G) g y y') (d : ¬ Dark y.1) :
    Nice g y.1.2.s ∧ (y'.2.2.2 = true → Told g y.1.2.s) := by
  obtain ⟨ds, p, γ, -, -, W, -, -, -, K⟩ := B
  have n := nices G g _ _ ds hG W K.logged K.logs fun t => d (.inr t)
  exact ⟨n, fun e => n.norm (Queue.shows G g _ _ ds hG W (K.flag e))⟩
theorem static_of (factors : Factors) (named : Named) (couples : Couples) (meets : Meets) (nices : Nices) (ratio : Ratio) : Static := by
  intro G α g B hG
  refine ⟨?_, fun aim small => ?_⟩
  · refine (factors G α g (fun _ h => if h.lost = false ∧ ¬ h.s.Torn ∧ ¬ Nice g h.s then 1 else 0)
      (fun _ y _ => if y.2.lost = false ∧ ¬ y.2.s.Torn ∧ ¬ Nice g y.2.s then 1 else 0) B hG
      (fun _ _ e => if_neg fun c => by simp [e] at c) (fun _ _ _ e => if_neg fun c => by simp [e] at c)
      fun _ _ h _ _ => if_congr (and_congr Iff.rfl (and_congr Iff.rfl (not_congr (nice_blank h.s).symm))) rfl rfl).trans ?_
    refine le_antisymm ((couples G α g B 0 (fun _ y => if y.1.2.lost = false ∧ ¬ y.1.2.s.Torn ∧ ¬ Nice g y.1.2.s then 1 else 0) (fun _ _ => 0) hG
      (fun _ y d => if_neg fun c => d.elim (fun e => by simp [e] at c) c.2.1) (fun _ _ _ => rfl)
      fun _ y y' b d _ => (if_neg fun c => c.2.2 (b.nice nices hG d).1).le).trans_eq (Up.mean_const ..)) zero_le
  let fc (r : α × Queue.Stage G) := (aim r.1).bind (callAt g r.2)
  have dark {a y} (d : Dark y) : fc (a, y) = none := by
    show (aim a).bind (callAt g y) = none
    cases aim a
    exacts [rfl, if_pos d]
  let W (a : α) (y : Queue.Stage G) : ℝ≥0∞ := if Dark y then 0 else (aim a).elim 0 fun p => weighs g y.2.s p.1 p.2
  have one (a y) : W a y ≤ 1 := by
    unfold W; split_ifs
    · exact zero_le
    · cases aim a
      exacts [zero_le, weighs_le ..]
  refine (factors G α g (fun o h => if h.lost = false ∧ ¬ h.s.Torn ∧ ¬ Told g h.s ∧ ∃ p ∈ aim o, Strikes g h.s (marksOf h.s) p.1 p.2 then 1 else 0)
    (fun o y m => if y.2.lost = false ∧ ¬ y.2.s.Torn ∧ ¬ Told g y.2.s ∧ ∃ p ∈ aim o, Strikes g y.2.s m p.1 p.2 then 1 else 0) B hG
    (fun _ _ e => if_neg fun c => by simp [e] at c) (fun _ _ _ e => if_neg fun c => by simp [e] at c)
    fun _ _ h _ _ => if_congr (and_congr Iff.rfl (and_congr Iff.rfl (and_congr (not_congr (told_blank h.s).symm) Iff.rfl))) rfl rfl).trans_le ?_
  refine (couples G α g B 0 (fun o y => if y.1.2.lost = false ∧ ¬ y.1.2.s.Torn ∧ ¬ Told g y.1.2.s ∧
      ∃ p ∈ aim o, Strikes g y.1.2.s y.2.marks p.1 p.2 then 1 else 0)
    (fun o y => if y.2.2.2 then 0 else if ∃ c ∈ fc (o, y.1), Beats y.2.1 y.2.2.1 c then 1 else 0) hG
    (fun _ y d => if_neg fun c => d.elim (fun e => by simp [e] at c) c.2.1) (fun _ y d => by simp [dark d]) fun o y y' b d d' => ?_).trans
    ((ratio G _ _ fc small (named G α g B aim hG)).trans ?_)
  · by_cases c : y.1.2.lost = false ∧ ¬ y.1.2.s.Torn ∧ ¬ Told g y.1.2.s ∧ ∃ p ∈ aim o, Strikes g y.1.2.s y.2.marks p.1 p.2
    swap
    · rw [if_neg c]; exact zero_le
    obtain ⟨p, hp, st⟩ := c.2.2.2
    obtain ⟨x, hx, be⟩ := (meets G g y y' hG b d d' p).2 st
    rw [if_pos c, if_neg fun e => c.2.2.1 ((b.nice nices hG d).2 e), if_pos ⟨x, by show (aim o).bind _ = _; rw [hp]; exact hx, be⟩]
  refine (val_turn (fin := fun (r : α × Queue.Stage G) _ => W r.1 r.2) (fun _ _ => one ..) (fun r _ => ?_)
    (couples G α g B 1 (fun o y => 1 - W o y.1) (fun o y => 1 - (fc (o, y.1)).elim 0 (price ·.step)) hG
      (fun _ y d => by simp [W, d]) (fun _ y d => by simp [dark d]) fun o y y' b d d' => le_of_eq (congrArg _ ?_))).trans ?_
  · cases fc r
    exacts [zero_le, price_le _]
  · show (if Dark y.1 then _ else _) = ((aim o).bind _).elim _ _
    rw [if_neg d]
    rcases aim o with _ | p
    exacts [rfl, (meets G g y y' hG b d d' p).1.symm]
  refine (factors G α g (fun o h => W o (.empty, h)) (fun o y _ => W o y) B hG (fun _ _ e => if_pos (.inl e)) (fun _ _ _ e => if_pos (.inl e))
    fun _ _ _ _ _ => rfl).ge.trans (val_mono (fun o z => ?_) ..)
  show W o (.empty, z.2) ≤ if z.2.lost then _ else _
  unfold W
  split_ifs with d e e
  exacts [le_rfl, zero_le, absurd (.inl e) d, le_rfl]
end MoulinHelped.Adaptive.Liar
