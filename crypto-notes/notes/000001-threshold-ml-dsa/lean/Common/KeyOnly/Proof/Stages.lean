import Common.KeyOnly.Statement.Stages
import Common.KeyOnly.Proof.Swap
import Common.Ladder.Proof.Interleave
/-! # Stages between hosts: proofs -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Ladder
open scoped ENNReal
variable {Q α β τ τ' υ σ : Type} {R : Q → Type}

theorem chain_append (l l' : List Stage) (x : ℝ) : chain (l ++ l') x = chain l (chain l' x) := by
  induction l with
  | nil => rfl
  | cons s l ih => simp only [List.cons_append, chain, ih]
theorem chain_mono {l : List Stage} (ok : ∀ s ∈ l, s.Ok) {x y : ℝ} (hx : 0 ≤ x) (le : x ≤ y) :
    0 ≤ chain l x ∧ chain l x ≤ chain l y := by
  induction l with
  | nil => exact ⟨hx, le⟩
  | cons s l ih =>
    obtain ⟨h0, h1⟩ := ih fun s hs => ok s (List.mem_cons_of_mem _ hs)
    obtain ⟨hF, hp, -, he⟩ := ok s List.mem_cons_self
    refine ⟨by rw [chain]; positivity, ?_⟩
    rw [chain, chain]; gcongr
theorem stacked : Stacks :=
  ⟨fun _ _ _ _ => ⟨fun h ball k hk D => h ball k D hk, fun h ball k D hk => h ball k hk D⟩,
    fun _ _ _ _ _ _ => ⟨fun h ball k hk D => h ball k D hk, fun h ball k D hk => h ball k hk D⟩,
    fun _ _ _ _ _ _ l l' ok h h' D => (h D).trans ((chain_mono ok ENNReal.toReal_nonneg (h' D)).2.trans
      (chain_append l l' _).ge)⟩

/-! ## Hidden verdicts -/
theorem defer_le {G : (x : Q) → υ → PMF (R x × υ)} {H : (x : Q) → τ → PMF (R x × τ)} {κ : υ → PMF τ} {c : υ → ℝ≥0∞}
    (h : Defers G H κ c) (φ : α × τ → ℝ≥0∞) (D : Prog Q R α) (u : υ) :
    mean (lawWith G D u) (fun r => mean (κ r.2) fun t => φ (r.1, t)) ≤ c u * mean (κ u) fun t => mean (lawWith H D t) φ := by
  induction D generalizing u with
  | ret a => simp only [lawWith, mean_pure]; exact le_mul_of_one_le_left' (h.1 u)
  | draw p k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm (κ u) p, ← mean_mul]
    exact mean_mono _ fun b _ => ih b u
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    exact (mean_mono _ fun r _ => ih r.1 r.2).trans (h.2 x u fun y => mean (lawWith H (k y.1) y.2) φ)
theorem hidden : Hidden := by
  intro Q α R G H κ c clash π₀ c₀ δ hπ hc hδ defer start weight likely rare stage
  refine ⟨⟨by positivity, one_pos, le_rfl, hδ⟩, fun D => ?_⟩
  have a := defer_le defer (fun r => ind (H.event r)) D G.start
  rw [start, show mean (pure H.start) _ = _ from mean_pure .., mean_ind] at a
  have b : .ofReal π₀ * (lawWith G.host D G.start).toOuterMeasure {r | G.event r} ≤
      mean (lawWith G.host D G.start) (fun r => mean (κ r.2) fun t => ind (H.event (r.1, t))) + .ofReal π₀ * .ofReal δ := by
    refine le_trans ?_ (add_le_add_right (mul_le_mul_right (rare D) _) _)
    rw [← mean_ind, ← mean_ind (E := fun r : α × G.τ => clash r.2), ← mean_mul, ← mean_mul, ← mean_add]
    refine mean_mono _ fun r _ => ?_
    by_cases e : G.event r
    · by_cases n : clash r.2
      · rw [ind_pos e, ind_pos n]; exact le_add_self
      · rw [ind_pos e, mul_one, mean_ind (E := fun t => H.event (r.1, t))]
        exact (likely r.1 r.2 e n).trans le_self_add
    · rw [ind_neg e, mul_zero]; exact zero_le
  have top {γ : Type} (p : PMF γ) (E : Set γ) := ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one p E)
  have t1 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c₀)) (top (lawWith H.host D H.start) {r | H.event r})
  have t2 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := π₀)) (ENNReal.ofReal_ne_top (r := δ))
  have d := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t1, t2⟩)
    (b.trans (add_le_add_left (a.trans (mul_le_mul_left weight _)) _))
  rw [ENNReal.toReal_add t1 t2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hπ.le,
    ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal hδ] at d
  show G.odds D ≤ c₀ / π₀ * H.odds D ^ (1 : ℝ) + δ
  rw [Real.rpow_one, div_mul_eq_mul_div, div_add' _ _ _ hπ.ne', le_div_iff₀ hπ]
  unfold Run.odds; linarith
theorem pending : Pending := by
  intro P n point coin π₀ e one low once
  rw [← mean_ind]
  by_cases h : ∃ i, point i = e
  · obtain ⟨i, hi⟩ := h
    rw [mean_each_update coin i]
    refine (low i).trans ((mean_ind_eq (coin i) false).ge.trans (mean_mono _ fun a _ => ?_))
    cases a with
    | true => rw [ind_neg (by simp)]; exact zero_le
    | false =>
      refine (ind_le_one _).trans (le_mean _ fun v _ => (ind_pos fun j hj same => ?_).ge)
      rw [once j i same hi, update_self] at hj; exact Bool.false_ne_true hj
  · exact one.trans (le_mean _ fun v _ => (ind_pos fun j _ same => h ⟨j, same⟩).ge)

/-! ## Replies that are not fine -/
/-- The probability that some reply fails the test. -/
def faulty (h : (x : Q) → σ → PMF (R x × σ)) (fine : (x : Q) → R x → Prop) : Prog Q R α → σ → ℝ≥0∞
  | .ret _, _ => 0
  | .draw p k, s => mean p fun b => faulty h fine (k b) s
  | .ask x k, s => mean (h x s) fun r => if fine x r.1 then faulty h fine (k r.1) r.2 else 1
theorem faulty_logged (h : (x : Q) → σ → PMF (R x × σ)) (fine : (x : Q) → R x → Prop) (p : Prog Q R α) (s : σ) (l) :
    mean (lawWith h (p.serve (fun x l => (fun r => (r, ⟨x, r⟩ :: l)) <$> call x) l) s)
      (fun y => ind (∃ e ∈ (y.1.2 : List (Σ x, R x)), ¬ fine e.1 e.2)) =
      if ∃ e ∈ l, ¬ fine e.1 e.2 then 1 else faulty h fine p s := by
  induction p generalizing s l with
  | ret a => simp only [Prog.serve, lawWith, mean_pure, ind, faulty]; congr
  | draw p k ih =>
    simp only [Prog.serve, lawWith, mean_bind, ih, faulty]
    split_ifs
    · exact mean_const ..
    · rfl
  | ask x k ih =>
    refine (mean_bind (h x s) _ _).trans ((mean_congr _ fun r _ => ih r.1 r.2 (⟨x, r.1⟩ :: l)).trans ?_)
    simp only [List.mem_cons, exists_eq_or_imp, faulty]
    split_ifs with e
    · simp only [e, or_true, if_true]; exact mean_const ..
    · simp only [e, or_false, ite_not]
theorem law_logged (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) (l : List (Σ x, R x)) (φ : α → ℝ≥0∞) :
    mean (lawWith h (p.serve (fun x l => (fun r => (r, ⟨x, r⟩ :: l)) <$> call x) l) s) (fun y => φ y.1.1) =
      mean (lawWith h p s) fun y => φ y.1 := by
  induction p generalizing s l with
  | ret a => simp only [Prog.serve, lawWith, mean_pure]
  | draw p k ih => simp only [Prog.serve, lawWith, mean_bind, ih]
  | ask x k ih => exact (mean_bind (h x s) _ _).trans ((mean_congr _ fun r _ => ih r.1 r.2 _).trans (mean_bind ..).symm)
section Units
variable {ι : Type} {U σ : ι → Type} {V : (i : ι) → U i → Type} (h : (i : ι) → (y : U i) → σ i → PMF (V i y × σ i))
  (fine : (i : ι) → (y : U i) → V i y → Prop)
/-- The environment of unit `i`, with the other units inside. -/
def alone (i : ι) : Prog (Σ i, U i) (fun y => V y.1 y.2) α → ((i : ι) → σ i) → Prog (U i) (V i) Unit
  | .ret _, _ => .ret ()
  | .draw p k, s => .draw p fun b => alone i (k b) s
  | .ask ⟨j, y⟩ k, s => if e : j = i then .ask (e ▸ y) fun r => alone i (k (by subst e; exact r)) s
      else .draw (h j y (s j)) fun r => alone i (k r.1) (update s j r.2)
theorem faulty_alone (i : ι) (p : Prog (Σ i, U i) (fun y => V y.1 y.2) α) (s s' : (i : ι) → σ i) (same : ∀ j ≠ i, s j = s' j) :
    faulty (joint h) (fun y r => y.1 = i → fine y.1 y.2 r) p s = faulty (h i) (fine i) (alone h i p s') (s i) := by
  induction p generalizing s s' with
  | ret a => rfl
  | draw p k ih => exact mean_congr _ fun b _ => ih b s s' same
  | ask y k ih =>
    obtain ⟨j, y⟩ := y
    rw [faulty, alone, joint, PMF.monad_map_eq_map, KeyOnly.mean_map']
    by_cases e : j = i
    · subst e
      rw [dif_pos rfl, faulty]
      refine mean_congr _ fun r _ => ?_
      rw [ih r.1 (update s j r.2) s' fun m hm => by rw [update_of_ne hm, same m hm], update_self]
      by_cases f : fine j y r.1
      · rw [if_pos f, if_pos fun _ => f]
      · rw [if_neg f, if_neg fun a => f (a rfl)]
    · rw [dif_neg e, faulty, same j e]
      refine mean_congr _ fun r _ => ?_
      rw [if_pos fun a => absurd a e]
      refine (ih r.1 (update s j r.2) (update s' j r.2) fun m hm => ?_).trans (by rw [update_of_ne (Ne.symm e)])
      by_cases q : m = j
      · subst q; rw [update_self, update_self]
      · rw [update_of_ne q, update_of_ne q, same m hm]
theorem faulty_sum [Fintype ι] (p : Prog (Σ i, U i) (fun y => V y.1 y.2) α) (s : (i : ι) → σ i) :
    faulty (joint h) (fun y r => fine y.1 y.2 r) p s ≤ ∑ i, faulty (joint h) (fun y r => y.1 = i → fine y.1 y.2 r) p s := by
  induction p generalizing s with
  | ret a => exact zero_le
  | draw p k ih => simp only [faulty, ← mean_sum]; exact mean_mono _ fun b _ => ih b s
  | ask y k ih =>
    simp only [faulty, ← mean_sum]
    refine mean_mono _ fun r _ => ?_
    split_ifs with e
    · exact (ih r.1 r.2).trans (le_of_eq (Finset.sum_congr rfl fun i _ => (if_pos fun _ => e).symm))
    · refine le_trans (le_of_eq (if_neg fun a => e (a rfl)).symm) (Finset.single_le_sum (f := fun i =>
        if y.1 = i → fine y.1 y.2 r.1 then faulty (joint h) (fun y r => y.1 = i → fine y.1 y.2 r) (k r.1) r.2 else 1)
        (fun _ _ => zero_le) (Finset.mem_univ y.1))
theorem odds_routed {ρ : Type} (route : (x : Q) → ρ → Prog (Σ i, U i) (fun y => V y.1 y.2) (R x × ρ)) (t s) (E : α × ρ → Prop)
    (D : Prog Q R α) : (lawWith (routed route h) D (t, s)).toOuterMeasure {y | E (y.1, y.2.1)} =
      (lawWith (joint h) (D.serve route t) s).toOuterMeasure {y | y.1 ∈ {z | E z}} := by
  rw [Ladder.lawWith_serve, PMF.toOuterMeasure_map_apply]; rfl
end Units
theorem units : Units := by
  intro Q α ι ρ R _ U σ σ' V route h h' t s s' E fine a r ε ha hr hε near rare stage
  have a0 : 0 < a := by linarith
  have pos : 0 < ∏ i, r i := Finset.prod_pos fun i _ => hr i
  have sum : 0 ≤ ∑ i, ε i := Finset.sum_nonneg fun i _ => hε i
  have lt : 1 / a < 1 := by rw [div_lt_one a0]; exact ha
  refine ⟨⟨Real.rpow_pos_of_pos pos _, sub_pos.2 lt, sub_le_self _ (by positivity), sum⟩, fun D => ?_⟩
  have main := (interleaved ι U σ σ' V h h' s s' a (fun i => .ofReal (r i)) _ (D.serve route t) {z | E z} ha
    fun _ => ENNReal.ofReal_ne_top).1 fine near
  have cut : faulty (joint h) (fun y r => fine y.1 y.2 r) (D.serve route t) s ≤ .ofReal (∑ i, ε i) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hε i]
    refine (faulty_sum h fine _ s).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [faulty_alone h fine i _ s s fun _ _ => rfl]
    refine le_trans (le_of_eq ?_) (rare i (alone h i (D.serve route t) s))
    rw [← mean_ind, transcript, KeyOnly.mean_map']
    exact ((faulty_logged ..).trans (if_neg (by simp))).symm
  simp only [Run.odds, chain, stage, odds_routed]
  set x := (lawWith (joint h) (logged (D.serve route t)) s).toOuterMeasure
    {y | y.1.1 ∈ {z | E z} ∧ ∀ e ∈ y.1.2, fine e.1.1 e.1.2 e.2} with hx
  set y := (lawWith (joint h') (D.serve route t) s').toOuterMeasure {y | y.1 ∈ {z | E z}}
  have tx : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one ..)
  have ty : y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one ..)
  have split : (lawWith (joint h) (D.serve route t) s).toOuterMeasure {y | y.1 ∈ {z | E z}} ≤ x + .ofReal (∑ i, ε i) := by
    refine le_trans ?_ (add_le_add_right (le_trans (le_of_eq ((faulty_logged _ _ _ s []).trans (if_neg (by simp)))) cut) x)
    rw [hx, ← mean_ind, ← mean_ind, ← law_logged _ _ s [] fun z => ind (z ∈ {z | E z}), logged, ← mean_add]
    refine mean_mono _ fun y _ => le_trans (ind_mono fun e => ?_) (ind_or_le ..)
    by_cases b : ∀ e ∈ y.1.2, fine e.1.1 e.1.2 e.2
    · exact .inl ⟨e, b⟩
    · push Not at b; exact .inr b
  refine (toReal_le_add_ofReal tx sum split).trans (add_le_add_left ?_ _)
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ty)) main
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← ENNReal.ofReal_prod_of_nonneg fun i _ => (hr i).le,
    ENNReal.toReal_ofReal pos.le] at real
  have := Real.rpow_le_rpow (by positivity) real (show 0 ≤ 1 / a by positivity)
  rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel a0.ne', Real.rpow_one, Real.mul_rpow pos.le (by positivity),
    ← Real.rpow_mul ENNReal.toReal_nonneg] at this
  rwa [show 1 - 1 / a = (a - 1) * (1 / a) by field_simp]
end Common.KeyOnly
