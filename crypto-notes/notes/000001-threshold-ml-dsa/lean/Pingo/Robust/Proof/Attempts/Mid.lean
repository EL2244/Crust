import Pingo.Robust.Proof.Attempts.Rules
/-! # One attempt of the game against the middle host, and a release outside the safe case -/
noncomputable section
namespace Pingo.Robust.Proof
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest JointTest.Test JointTest.Proof Units
open Finset hiding image
open scoped ENNReal
open JointTest.Test.View
variable {T : Test} {a : Turn T} {good : T.Known → Key → Prop} {n : Figures} {κ : T.Known} {k : Key} {ball : Seed → Out}
  (meets : Meets T good n) (hk : good κ k)
include meets hk

omit hk in
/-- A release with no mark, for a weight `Ξ` as in the premise on releases. -/
theorem real_released {v : T.View} (h : Fine a k ball v) {s e t} (hs : v.shown = some s) (hl : v.last = some e) (he : ¬ e.2)
    (ht : v.tossed = some t) {tw : T.crew v.team → T.Twist} (htw : ∀ i : T.crew v.team, v.twists i = some (tw i))
    {Ξ : (T.crew v.team → Pair) → ℤ → ℝ≥0∞} (hΞ : ∀ y s, let w i := image k.1.2 (y i); let c (i : T.crew v.team) := back (a v.team i) v.chal
      T.joint κ k v.team tw c (y, s, true) ≤ .ofReal n.k ^ #(T.crew v.team) * (∏ i, inside (w i)) *
        T.top v.team s * onCosets T κ k v.team c w y * Ξ y s) :
    (v.real κ k fun _ => 1) ≤ .ofReal n.k ^ n.h * v.flat * v.values * v.tossMass * T.top v.team s *
      ind (T.safe v.team t.1 t.2 v.chal s) * noncesT a κ k v * Ξ (fun i => e.1 i) s := by
  obtain ⟨-, _, w, -, -, hw⟩ := h.ok.full (by simp [hs])
  replace hw : ∀ i : T.crew v.team, v.images i = some (w i) := hw
  obtain ⟨-, e', ω, c, s', h1, b, hc, -⟩ := h.last (by simp [hl])
  have ch : v.chal = c := by rw [chal, b]; rfl
  let y : T.crew v.team → Pair := fun i => e.1 i
  let P := T.safe v.team t.1 t.2 v.chal s ∧ ∀ j ∉ T.crew v.team, e.1 j = 0
  refine (real_joint hs htw (c := fun i => back (a v.team i) v.chal) (fun i => ch ▸ hc i i.2) hw
    (fun x b => ind (x = y ∧ b = true) * ind P) fun l p => ?_).trans ?_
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
  have one : mean (T.joint κ k v.team tw fun i => back (a v.team i) v.chal) (fun x => ind ((fun i => image k.1.2 (x.1 i)) = w ∧ x.2.1 = s) *
      (ind (x.1 = y ∧ x.2.2 = true) * ind P)) ≤
      ind ((fun i => image k.1.2 (y i)) = w ∧ P) * T.joint κ k v.team tw (fun i => back (a v.team i) v.chal) (y, s, true) := by
    rw [← mean_ind_eq, ← mean_mul]
    refine mean_mono _ fun x _ => ?_
    simp only [← ind_and]
    exact ind_mono fun ⟨⟨a, b⟩, ⟨c, d⟩, e⟩ => ⟨⟨c ▸ a, e⟩, Prod.ext c (Prod.ext b d)⟩
  refine (mul_le_mul_right one _).trans ?_
  by_cases z : (fun i => image k.1.2 (y i)) = w ∧ P
  swap
  · rw [ind_neg z, zero_mul, mul_zero]; exact zero_le
  have cs : cosetsT a κ k v = onCosets T κ k v.team (fun i => back (a v.team i) v.chal) w := by simp only [cosetsT, hw, Option.getD_some]
  have := hΞ y s
  simp only [fun i => congrFun z.1 i] at this
  rw [ind_pos z, one_mul, ind_pos z.2.1, noncesT, hl, Option.elim_some, ind_pos ⟨he, z.2.2⟩, cs, flat_eq hw]
  calc _ ≤ v.tossMass * v.values * (.ofReal n.k ^ n.h * (∏ i, inside (w i)) * T.top v.team s *
        onCosets T κ k v.team (fun i => back (a v.team i) v.chal) w y * Ξ y s) := by
        refine mul_le_mul_right (this.trans ?_) _
        gcongr ?_ * _ * _ * _ * _; exact pow_crew meets.toMeets _
    _ = _ := by ring
variable (a) in
/-- The weight of the premise on releases, at the twists and the pick of a view. -/
def xi (v : T.View) : (T.crew v.team → Pair) → ℤ → ℝ≥0∞ :=
  if h : v.Ready then (meets.apart κ k hk v.team (fun i => (h.2 i).choose) (fun i => back (a v.team i) v.chal)
    fun _ => fit_back _ h.1).choose else 1
variable (a) in
def extra (v : T.View) : ℝ≥0∞ := v.last.elim 1 fun e => xi a meets hk v (fun i => e.1 i) (v.shown.getD 0)
omit meets hk in
/-- Once the value is shown, no signer is audited. -/
theorem none_audited {s : Sight T} (h : s.Ok a k ball) (hs : s.v.shown ≠ none) : s.paid κ k = 1 ∧ s.free k = 1 := by
  have e (i) (hi : i ∈ T.crew s.v.team) : s.aud i = none := by_contra fun c => h.fine.ok.opened hs hi (h.aud i c).2
  exact ⟨prod_eq_one fun i hi => by rw [e i hi]; rfl, prod_eq_one fun i hi => by rw [e i hi]; rfl⟩
/-- Before the value is shown, each signer pays one factor, for its image or for its audited nonce. -/
theorem real_hiddenS {s : Sight T} (h : s.Ok a k ball) (hl : s.v.last = none) (hs : s.v.shown = none) :
    (s.real κ k fun _ => 1) ≤ .ofReal n.k ^ n.h * s.free k * s.v.flat * s.v.values * s.v.tossMass := by
  have o := h.fine.base hl
  obtain ⟨i, hi⟩ := (meets.crews s.v.team).1
  rw [Sight.real, real_one o hs hi fun _ => 1]
  simp only [mul_one]
  rw [mul_assoc, ← View.mass, prod_erase_mul _ _ hi, mul_left_comm, Sight.paid, ← prod_mul_distrib]
  calc _ ≤ s.v.tossMass * s.v.values * (.ofReal n.k ^ n.h * (s.free k * s.v.flat)) := by
        refine mul_le_mul_right ((prod_le_prod' (g := fun j => .ofReal n.k * ((s.aud j).elim 1 (fun p => audited T k.1.2 p.2) *
          (s.v.images j).elim 1 inside)) fun j hj => ?_).trans ?_) _
        · cases e : s.aud j with
          | none => simpa using mass_le meets.toMeets hk o hj
          | some p =>
            have im := (h.aud j (by simp [e])).2
            rw [mass_eq o, (o.twist j).2 im, im]
            simpa using meets.audit κ k hk _ j hj p.1 p.2
        · rw [prod_mul_distrib, prod_const, prod_mul_distrib]; exact mul_le_mul_left (pow_crew meets.toMeets _) _
    _ = _ := by ring
theorem real_le_midS {s : Sight T} (h : s.Ok a k ball) (hm : ∀ e, s.v.last = some e → ¬ e.2) :
    (s.real κ k fun _ => 1) ≤ .ofReal (n.Z * n.k ^ n.h) * extra a meets hk s.v * s.mid a κ k fun _ => 1 := by
  have k0 : 0 ≤ n.k := zero_le_one.trans meets.ranges.1
  cases l : s.v.last with
  | none =>
    have o := h.fine.base l
    rw [extra, l, Option.elim_none, mul_one, Sight.mid, mid_eq l]
    by_cases hs : s.v.shown = none
    · have := cover meets.toMeets o
      rw [hs, Option.elim_none, mul_one] at this
      refine (real_hiddenS meets hk h l hs).trans ((mul_le_mul_right this _).trans_eq ?_)
      rw [ENNReal.ofReal_mul (zero_le_one.trans meets.ranges.2.1), ENNReal.ofReal_pow k0, mid, nonces_none l]; ring
    · rw [Sight.real, (none_audited h hs).1, (none_audited (κ := κ) h hs).2, one_mul, one_mul]
      simpa only [View.extra, l, Option.elim_none, mul_one] using real_le_mid meets.toMeets hk o (by simp [l])
  | some e =>
    obtain ⟨-, e', ω, c, x, h1, h2, h3, h4⟩ := h.fine.last (l ▸ Option.some_ne_none _)
    have hs : s.v.shown ≠ none := h4 ▸ Option.some_ne_none _
    have r : s.v.Ready := h.fine.ok.ready h2 hs
    rw [Sight.real, Sight.mid, (none_audited h hs).1, (none_audited (κ := κ) h hs).2, one_mul, one_mul,
      ENNReal.ofReal_mul (zero_le_one.trans meets.ranges.2.1), ENNReal.ofReal_pow k0, midT]
    refine (real_released meets h.fine h4 l (hm e l) h1 (fun i => (r.2 i).choose_spec)
      (meets.apart κ k hk s.v.team (fun i => (r.2 i).choose) _ fun _ => fit_back _ r.1).choose_spec.2).trans ?_
    have : s.v.tossMass * T.top s.v.team x * ind (T.safe s.v.team e' ω s.v.chal x) ≤ .ofReal n.Z * s.v.ahead fun _ => 1 :=
      cover_top meets.toMeets h.fine.ok h1 h2 h4
    simp only [extra, xi, dif_pos r, l, h4, Option.elim, Option.getD]
    generalize (meets.apart κ k hk s.v.team (fun i => (r.2 i).choose) _ fun _ => fit_back _ r.1).choose (fun i => e.1 i) x = X
    calc _ = .ofReal n.k ^ n.h * s.v.flat * s.v.values * noncesT a κ k s.v * X * (s.v.tossMass * T.top s.v.team x *
          ind (T.safe s.v.team e' ω s.v.chal x)) := by ring
      _ ≤ _ := mul_le_mul_right this _
      _ = _ := by ring

/-- The moment on replies with no mark, with the charge `M` at a release. -/
theorem real_mid (u : Prog (Act T) Full Unit) :
    value (realUnit a κ k ball) (midUnit a κ k ball) (fun _ r => ¬ r.2.2) (fun x r => Released x r.1) n.α (.ofReal n.M) u
      (point none) (point none) ≤ .ofReal (n.Z * n.k ^ n.h) ^ n.α := by
  obtain ⟨hk1, hZ, ha, hM, -⟩ := meets.ranges
  have a0 : 0 ≤ n.α := by linarith
  set K := ENNReal.ofReal (n.Z * n.k ^ n.h)
  refine value_view (fun s => if ∃ e, s.v.last = some e ∧ e.2 then ⊤ else (K * extra a meets hk s.v) ^ n.α * s.mid a κ k fun _ => 1) ha
    (ENNReal.one_le_rpow (ENNReal.one_le_ofReal.2 (one_le_mul_of_one_le_of_one_le hZ (one_le_pow₀ hk1))) (by linarith))
    (fun A => by simp [Sight.mid_new, extra, K]) (fun s h => ?_) (fun s x h hx => ?_) u
  · split_ifs with m
    · exact le_top
    · exact div_le_of_le ha (real_le_midS meets hk h fun e a b => m ⟨e, a, b⟩)
  have l := h.last_none hx
  have top : (if ∃ e, s.v.last = some e ∧ e.2 then ⊤ else (K * extra a meets hk s.v) ^ n.α * s.mid a κ k fun _ => 1) =
      K ^ n.α * s.mid a κ k fun _ => 1 := by simp [l, extra]
  rw [top]
  have mul (c) (F : Full x → Sight T → ℝ≥0∞) : s.after a k ball x (fun r w => c * F r w) = c * s.after a k ball x F := by
    simp only [Sight.after, ← ENNReal.tsum_mul_left, mul_ite, mul_zero]
  have plain (hr : ∀ r, (s.move a k ball x r).v.last = s.v.last ∧ ¬ Released x (s.reply a k x r).1) : s.after a k ball x (fun r w =>
      if r.2.2 then 0 else (if Released x r.1 then (ENNReal.ofReal n.M)⁻¹ else 1) *
        if ∃ e, w.v.last = some e ∧ e.2 then ⊤ else (K * extra a meets hk w.v) ^ n.α * w.mid a κ k fun _ => 1) ≤
      K ^ n.α * s.mid a κ k fun _ => 1 := by
    refine (Sight.after_mono (G := fun _ w => K ^ n.α * w.mid a κ k fun _ => 1) fun r _ => ?_).trans ?_
    · split_ifs with a b c <;> simp_all [extra]
    · rw [mul]
      exact mul_le_mul_right ((Sight.mid_step h hx fun _ => 1).trans_eq (by simp only [mean_const])) _
  rcases x with x | x
  swap; · exact plain fun _ => ⟨rfl, not_false⟩
  cases x with
  | release π =>
    obtain ⟨-, e', ω, c, v, h1, h2, h3, h4, -⟩ := id hx
    have r : s.v.Ready := h.fine.ok.ready h2 (h4 ▸ Option.some_ne_none _)
    refine (Sight.after_mono (G := fun y w => (ENNReal.ofReal n.M)⁻¹ * K ^ n.α *
      w.mid a κ k fun _ => xi a meets hk s.v (fun i => y.2.1 i) v ^ n.α) fun e _ => ?_).trans ?_
    · split_ifs with a b c d
      · exact zero_le
      · obtain ⟨_, ⟨⟩, c⟩ := c; exact absurd c a
      · rw [ENNReal.mul_rpow_of_nonneg _ _ a0, mul_assoc, mul_assoc, ← Sight.mid_weighs.mul]
        simp only [extra, Sight.move, moveT, move, h4, Option.elim, Option.getD, mul_one]; rfl
      all_goals exact absurd (Option.some_ne_none _) b
    rw [mul, mul_comm _ (K ^ _), mul_assoc]
    refine mul_le_mul_right ?_ _
    refine (mul_le_mul_right ((Sight.mid_step h hx fun y => xi a meets hk s.v (fun i => y.1.2.1 i) v ^ n.α).trans
      (Sight.mid_weighs.mono (g' := fun _ => .ofReal n.M * 1) ?_)) _).trans ?_
    · rintro ⟨z, ahead, sum⟩ (rfl : z = _)
      rw [midStep, stepM_release, KeyOnly.mean_map', mul_one, xi, dif_pos r]
      simpa [chal] using (meets.apart κ k hk s.v.team (fun i => (r.2 i).choose) _ fun _ => fit_back _ r.1).choose_spec.1
        (fun i => (s.v.images i).getD 0) v
    · rw [Sight.mid_weighs.mul, ← mul_assoc]
      exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)
  | _ => exact plain fun _ => ⟨rfl, not_false⟩

/-- The potential falls at each call of the base. -/
theorem tail_fallT {v : T.View} (h : Fine a k ball v) {x : T.Act} (hx : Lets a v.toSeen x) :
    afterT a k ball v x (fun r w => if r.2.2 then w.real κ k fun _ => 1 else tailPot k ball (.ofReal n.k ^ n.h) (.ofReal n.tail) w) ≤
      tailPot k ball (.ofReal n.k ^ n.h) (.ofReal n.tail) v := by
  have hl := h.last_none hx
  have o := h.base hl
  set K := ENNReal.ofReal n.k ^ n.h
  set ε := ENNReal.ofReal n.tail
  have now : tailPot k ball K ε v = K * v.flat * v.values * v.tossMass * ahead' k ball ε v := if_pos hl
  cases x with
  | start => exact hx.elim
  | toss e => exact tail_fall meets.toMeets hk v (.toss e) o hx
  | draw i tw => exact tail_fall meets.toMeets hk v (.draw i tw) o hx.1
  | score i c => exact tail_fall meets.toMeets hk v (.score i c) o hx
  | last i tw msg shift =>
    replace hx := hx.1
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hx.2.2.1
    have hs := o.last_shown hx
    have next (w y) : tailPot k ball K ε (moveT a k ball v (.last i tw msg shift) (w, y)) = K * v.flat * v.tossMass *
        (inside w * (Fintype.card (Fin 64 → Out) : ℝ≥0∞)⁻¹ *
          ((T.picked ball k.pub (opened a v.team i shift w) y).map (·.2)).elim 0 (risk v.team t none)) := by
      rw [tailPot, if_pos (by exact hl),
        flat_update (v' := moveT a k ball v (.last i tw msg shift) (w, y)) hx.1 hx.2.1 w rfl rfl, values, if_neg (by exact Option.some_ne_none _)]
      have : ahead' k ball ε (moveT a k ball v (.last i tw msg shift) (w, y)) =
          ((T.picked ball k.pub (opened a v.team i shift w) y).map (·.2)).elim 0 (risk v.team t none) := by
        rw [move_last]; simp only [ahead', move, ht, hs, Option.elim_some, add_sub_cancel]
      rw [this, show (moveT a k ball v (.last i tw msg shift) (w, y)).tossMass = v.tossMass from rfl]
      ring
    rw [now, afterT_last, tsum_congr fun w => tsum_congr fun y => (if_neg (by exact id)).trans (next w y)]
    simp only [ENNReal.tsum_mul_left (a := K * v.flat * v.tossMass)]
    rw [← mean_opening fun r => ((T.picked ball k.pub (opened a v.team i shift r.1) r.2).map (·.2)).elim 0 (risk v.team t none),
      ← picks_turned v.team i shift fun p => (p.1.map (·.2)).elim 0 (risk v.team t none), values, if_pos hx.2.2.2, ahead', hx.2.2.2, ht,
      Option.elim_none, if_pos hs, Option.elim_some, mul_one]
  | release π =>
    obtain ⟨-, e, ω, c, s, ht, hc, -, hs, pass⟩ := id hx
    have step := real_stepT (κ := κ) h hx fun r => ind r.1.2.2
    rw [now]
    refine le_trans (afterT_mono fun r _ => ?_) (step.ge.trans ?_)
    · by_cases m : r.2
      · rw [if_pos (by exact m)]
        exact (real_weighs κ k _).mono fun _ _ => (ind_pos m).ge
      · rw [if_neg (by exact m), tailPot, if_neg (by exact Option.some_ne_none _)]; exact zero_le
    refine ((real_weighs κ k v).mono (g' := fun t => ind (Risky v.team (e, ω) c (s, t.plain))) fun t same => ?_).trans
      ((real_plain meets.toMeets hk o hs hl fun b => ind (Risky v.team (e, ω) c (s, b))).trans (mul_le_mul_right ?_ _))
    · refine (mean_pure ..).trans_le (ind_mono fun ⟨e', ω', c', b, s', a₁, a₂, a₃, a₄⟩ => ⟨⟨π, pass⟩, ?_⟩)
      have same : t.toSeen = v.toSeen := same
      rw [same, ht] at a₁; rw [same, hc] at a₂; rw [same, hs] at a₃; rw [same] at a₄
      cases a₁; cases a₂; cases a₃
      exact a₄
    · rw [ahead', hc, ht, hs]; exact risk_some ..
/-- A release outside the safe case is rare. An attempt with an audit has no release. -/
theorem real_tail (u : Prog (Act T) Full Unit) :
    faulty (realUnit a κ k ball) (fun _ r => ¬ r.2.2) u none ≤ .ofReal (n.k ^ n.h * n.tail) := by
  have k0 : 0 ≤ n.k := zero_le_one.trans meets.ranges.1
  have e : ENNReal.ofReal n.k ^ n.h * .ofReal n.tail = .ofReal (n.k ^ n.h * n.tail) := by
    rw [ENNReal.ofReal_mul (pow_nonneg k0 _), ENNReal.ofReal_pow k0]
  refine faulty_view (fun s => if ∀ i, s.aud i = none then tailPot k ball (.ofReal n.k ^ n.h) (.ofReal n.tail) s.v else 0)
    (fun A => (if_pos fun _ => rfl).trans_le ((tail_start ..).trans e).le) (fun s x h hx => ?_) u
  rcases x with x | ⟨i, tw⟩
  swap
  · refine le_trans (le_of_eq (ENNReal.tsum_eq_zero.2 fun y => (if_pos trivial).trans ((if_neg not_false).trans (if_neg fun c => ?_)))) zero_le
    simpa [Sight.move] using c i
  by_cases c : ∀ i, s.aud i = none
  · rw [if_pos c]
    refine le_trans (ENNReal.tsum_le_tsum fun r => le_of_eq (congrArg (ite _ · _) ?_)) (tail_fallT meets hk h.fine (lets_of hx))
    simp only [Sight.move, Sight.real, Sight.paid, c, Option.elim_none, prod_const_one, one_mul, implies_true, if_true]; rfl
  · rw [if_neg c]
    refine le_of_eq (ENNReal.tsum_eq_zero.2 fun r => ?_)
    have : ¬ (s.reply a k (.inl x) r).2.2 := by
      cases x with
      | release π =>
        obtain ⟨-, _, _, _, _, -, -, h3, -⟩ := hx
        exact absurd (fun i => by_contra fun z => (h.fine.ok.score i _ (h3 i (h.aud i z).1)).1 (h.aud i z).2) c
      | _ => exact id
    split_ifs
    exacts [(if_neg this).trans (if_neg c), rfl]

end Pingo.Robust.Proof
