import Graupel.Keygen.Joins.Proof.Engine.Unread
import Graupel.Keygen.Whole.Proof.Forms
/-! # Key generation before any later game: false forms cancel under the weights of the last coin with small chance -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins.Runs
open Classical Finset Function Common _root_.Graupel.Keygen.Joins _root_.Graupel.Keygen.Whole.Order Late Unread Forms
open Checks (P')
open scoped ENNReal
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {D α : Type} {F : After D α} {w : Held} {lift : Party → RQ}
theorem forms_calls (x : Call F ⊕ Names) (u : Stage F) : (fixed T N C loads F w lift x u).Calls isForms 1 := by
  obtain ⟨n, s, f, o, g⟩ := u
  rcases x with (m | z | ⟨i, x, d⟩) | σ
  · rw [fixed_move]
    refine .map (.map ?_)
    exact (Prog.Calls.via (k := 0) (fun _ => .call_zero rfl _) (.none _ 0)).mono zero_le_one
  · rw [fixed_stream]
    exact .map (.map (.call_one _))
  · rw [fixed_post]
    exact .ite (.pure ..) (.map (step_calls ..))
  · rw [fixed_name]
    exact .pure ..
/-- One answer reads the weights at one new coin at most. -/
theorem asked_step (x : Call F ⊕ Names) (u : Stage F × Answers) :
    ∀ r ∈ (served T N C loads F w lift x u).support, (asked r.2.2).ncard ≤ (asked u.2).ncard + 1 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have := lawWith_grows (μ := fun t => (asked t).encard) asked_ro (forms_calls x u.1).law u.2 y hy
  rw [← (Set.toFinite _).cast_ncard_eq, ← (Set.toFinite _).cast_ncard_eq] at this
  exact_mod_cast this

variable (L : Lead) (ω : Fin 4 → Coin) (R : Others)
theorem good_grows {s : Stage F} {t t' : Answers} (h : Good T N C loads w (s, t)) (g : Grows t t') :
    Good T N C loads w (s, t') :=
  ⟨{ h.1 with next := fun j ι v' a b => let ⟨v, c, d, e⟩ := h.1.next j ι v' a b; ⟨v, c, next_mono g d, e⟩ }, h.2⟩
/-- After the last message of round 29, on a coin at which the weights have not been read. -/
theorem opened_le (H : Orders) (fit : Fit T N C) {β : Type} (p : Prog _ _ β) (u : Stage F × Answers)
    (hu : Good T N C loads (L.whole ω R) u) (op : Sent N C 29 u.1.2.1) (new : ω 3 ∉ asked u.2) :
    mean (lawWith (served T N C loads F (L.whole ω R) lift) p u)
      (fun r => ind (FalseForm N C L ω R (r.2.1.2.1.holding N C r.2.1.1 (L.whole ω R)))) ≤ (Fintype.card Moulin.F : ℝ≥0∞)⁻¹ := by
  obtain ⟨s, t⟩ := u
  have new : t (.inr (.forms (ω 3))) = none := not_not.1 new
  rw [served, under_early dist _ p s new fun s => ind (FalseForm N C L ω R (s.2.1.holding N C s.1 (L.whole ω R)))]
  refine le_trans (mean_mono _ fun a _ => mean_le _ fun r hr => ind_mono fun e => ?_) (rare (gap L ω R (s.2.1.at N C 29)))
  have start := good_grows hu (plant_keeps new a)
  obtain ⟨good, later⟩ := later_run H fit p start r hr
  obtain ⟨stored, coin, row, false⟩ := e
  have S := settled H fit good stored
  obtain ⟨k₁, k₂, k₃, -, k₄, k₅, -⟩ := S.kept 29 (by omega)
  have view : gap L ω R (s.2.1.at N C 29) = gap L ω R (r.2.1.2.1.at N C 31) := (later.fixed fit start op).2 ▸
    gap_congr L ω R (k₁ (by omega)).1 (k₂ (by omega)) (k₃ (by omega)).2 (k₄ (by omega)).2 (k₅ le_rfl)
  have factors : (r.2.1.2.1.at N C 31).factors = a := by
    have := S.answers.2.2.2.2.2
    rw [show (r.2.1.2.1.at N C 31).coin = ω from coin, later.2.2 _ a (plant_self a)] at this
    exact (Option.some.inj this).symm
  rw [view, ← factors]
  exact ⟨row, false⟩
/-- Before the last message of round 29 no message reads the last coin. -/
theorem forms_agree {s : Stage F} {t : Answers} {c c' : Coin} (hu : Good T N C loads w (s, t)) (shut : ¬ Sent N C 29 s.2.1) :
    Agree T N C (L.whole (update ω 3 c) R) (L.whole (update ω 3 c') R) 29 s.1 s.2.1 := by
  intro i hi ne all j v
  refine holding_share _ _ j v (fun last => shut fun k hk => ?_) rfl fun k hk => ?_
  · have back : ∀ ι, 23 ≤ ι → (s.2.1.sent k (ι + 1)).isSome → (s.2.1.sent k ι).isSome := fun ι a b => by
      obtain ⟨v', e⟩ := Option.isSome_iff_exists.1 b
      obtain ⟨v, e', -⟩ := hu.1.next k ι v' a e
      exact Option.isSome_iff_exists.2 ⟨v, e'⟩
    refine back 29 (by omega) ?_
    by_cases e : k = i
    · have round : s.2.1.round k = 30 := by subst e; omega
      have := (hu.1.now k hk (le_of_le_of_eq (by omega) round.symm)).2
      rwa [show (s.2.1.holding N C s.1 w).round k = 30 from round] at this
    · exact back 30 (by omega) (by have := all k hk e; rwa [last] at this)
  · have : k ≠ 3 := fun e => by subst e; exact ne hk
    exact (update_of_ne this ..).trans (update_of_ne this ..).symm
theorem forms_run (H : Orders) (fit : Fit T N C) (A : Adversary T N C loads F) {n : ℕ} (hA : Within T N C loads F A n) :
    (mean (unif Coin) fun c => mean (outcome T N C loads F A (fun _ => none) L (update ω 3 c) R lift)
      fun r => ind (FalseForm N C L (update ω 3 c) R r.2)) ≤ (Fintype.card Moulin.F : ℝ≥0∞)⁻¹ + n / Fintype.card Coin := by
  simp only [fun c => mean_outcome (lift := lift) A (fun _ => none) L (update ω 3 c) R
    fun s => ind (FalseForm N C L (update ω 3 c) R s)]
  refine le_trans (late_seen (h := fun c => served T N C loads F (L.whole (update ω 3 c) R) lift) (o := fun _ => true)
    (Inv := fun c => Good T N C loads (L.whole (update ω 3 c) R)) (Op := fun u => Sent N C 29 u.1.2.1)
    (π := fun u => (known u.1, u.2))
    (Φ := fun m u => (Fintype.card Moulin.F : ℝ≥0∞)⁻¹ + ((asked u.2).ncard + m : ℕ) / Fintype.card Coin)
    (Ψ := fun c _ y => (Fintype.card Moulin.F : ℝ≥0∞)⁻¹ + ind (c ∈ asked y.2)) (fun c => good_step H fit) ?_ ?_ ?_ ?_ ?_
    hA (fun c => good_start H fit L R _) (not_sent_start fit L R 29)) ?_
  · exact fun x u hu shut c c' => served_seen x u (forms_agree L ω R (hu c) shut)
  · intro c x u m hm _
    refine mean_le _ fun r hr => ?_
    have := asked_step x u r hr
    simp only [Bool.toNat_true] at hm ⊢
    exact add_le_add le_rfl (ENNReal.div_le_div_right (Nat.cast_le.2 (by omega)) _)
  · intro m u _
    rw [mean_add, mean_const]
    refine add_le_add le_rfl (mean_unif_set _ _ ?_)
    rw [← (Set.toFinite _).cast_ncard_eq]
    exact Nat.cast_le.2 (Nat.le_add_right ..)
  · intro c p _ u _ hu op
    by_cases old : c ∈ asked u.2
    · exact (mean_ind_le_one ..).trans (ind_pos old ▸ le_add_self)
    · exact (opened_le L _ R H fit p u hu op (by rwa [update_self])).trans le_self_add
  · intro a _ u hu op
    refine mean_le _ fun c _ => (ind_neg fun e => op ?_).le.trans zero_le
    exact sent_of_settled (settled H fit (hu c) e.1) (by omega) (by omega)
  · rw [show asked (fun _ => none) = ∅ from Set.eq_empty_of_forall_notMem fun _ h => h rfl, Set.ncard_empty, zero_add]
theorem formCheck (H : Orders) : FormCheck := fun T N C loads D α F A n fit hA => by
  refine mean_le _ fun κ _ => mean_le _ fun f _ => ?_
  rw [Moulin.Streams.mean_update 3, mean_comm, ENNReal.ofReal_add (by positivity) (by positivity), ← Mac.inv_card,
    ← Forms.div_card]
  refine mean_le _ fun ω _ => ?_
  rw [mean_comm]
  exact mean_le _ fun R _ => forms_run _ ω R H fit A hA
end Graupel.Keygen.Whole.Joins.Runs
