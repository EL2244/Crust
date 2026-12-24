import Graupel.Keygen.Whole.Proof.Mac
import Moulin.Proof.StreamsTools
/-! # Key generation: false forms cancel under the weights of the last coin with small chance -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Threshold _root_.Graupel.Keygen.Whole.Order
open Moulin (Fp)
open Checks (P')
open Late Unread
open scoped ENNReal
namespace Forms
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {w : Held} {lift : Party → RQ}

/-! ## Tables of random oracles -/
section
variable {Z Q α σ : Type} {V : Z → Type} {R : Q → Type} (ν : (z : Z) → PMF (V z)) {t : Tab V} {z : Z}
theorem ro_off {y : Z} {r : V z × Tab V} (hr : r ∈ (ro ν z t).support) (ne : y ≠ z) : r.2 y = t y := by
  rw [(mem_ro ν hr).1, update_of_ne ne]
/-- The table t with the answer a at z. -/
def plant (t : Tab V) (z : Z) (a : V z) : Tab V := update t z (some a)
theorem plant_self (a : V z) : plant t z a z = some a := update_self ..
theorem plant_keeps (h : t z = none) (a : V z) (y : Z) (b : V y) (e : t y = some b) : plant t z a y = some b := by
  rwa [plant, update_of_ne fun e' => by subst e'; simp [h] at e]
theorem under_early (k : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) (h : t z = none) (ψ : σ → ℝ≥0∞) :
    mean (lawWith (under (ro ν) k) p (s, t)) (fun r => ψ r.2.1) =
      mean (ν z) fun a => mean (lawWith (under (ro ν) k) p (s, plant t z a)) fun r => ψ r.2.1 := by
  simp only [fun t => (mean_lawWith_serve (ro ν) k p s t fun y => ψ y.1.2).symm]
  exact ro_early ν z _ t h fun _ _ _ => rfl
end

/-! ## The coins at which the weights have been read -/
def isForms : Oracle ⊕ Stream → Bool | .inr (.forms _) => true | _ => false
def asked (t : Answers) : Set Coin := {c | t (.inr (.forms c)) ≠ none}
theorem asked_ro (z : Oracle ⊕ Stream) (t : Answers) : ∀ r ∈ (ro dist z t).support,
    (asked r.2).encard ≤ (asked t).encard + (1 * (isForms z).toNat : ℕ) := by
  intro r hr
  by_cases h : ∃ c, z = .inr (.forms c)
  · obtain ⟨c, rfl⟩ := h
    refine (Set.encard_le_encard fun c' hc => ?_).trans (Set.encard_insert_le (asked t) c)
    by_cases e : c' = c
    · exact .inl e
    · exact .inr fun none => hc ((ro_off dist hr fun e' => e (Stream.forms.inj (Sum.inr.inj e'))).trans none)
  · refine le_trans (Set.encard_le_encard (t := asked t) fun c hc none => ?_) le_self_add
    exact hc ((ro_off dist hr fun e => h ⟨c, e.symm⟩).trans none)
theorem take_calls {v : View} {ι : ℕ} {x : Reply} {p : Code View} (h : v.take ι x = some p) : p.Calls isForms 1 := by
  unfold View.take at h
  split at h <;> cases h <;> first
    | trivial
    | exact ⟨Bool.toNat_le _, fun _ => trivial⟩
    | exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩
theorem step_calls (s : Run) (i : Party) (x : Reply) : (s.step T N C loads i x).Calls isForms 1 := by
  rcases e : (s.view i).take (s.round i) x with _ | p
  · rw [step_none e]; trivial
  · rw [step_some e]
    exact (take_calls e).bind (b := 0) fun _ => .ite (.pure ..) (.ite (.pure ..) (.map (.sample _ _)))
theorem fixed_calls (x : Call T N F ⊕ Names) (u : Stage T N F) : (fixed T N C loads F w lift x u).Calls isForms 1 := by
  obtain ⟨n, s, g, l⟩ := u
  rcases x with (m | z | ⟨i, x⟩) | σ
  · rw [fixed_move]
    refine .map (.ite (.map ?_) (.pure ..))
    exact (Prog.Calls.via (k := 0) (fun _ => .call_zero rfl _) (.none _ 0)).mono zero_le_one
  · rw [fixed_stream]
    exact .map (.map (.call_one _))
  · rw [fixed_post]
    exact .ite (.pure ..) (.map (step_calls ..))
  · rw [fixed_name]
    exact .pure ..
/-- One answer reads the weights at one new coin at most. -/
theorem asked_step (x : Call T N F ⊕ Names) (u : Stage T N F × Answers) :
    ∀ r ∈ (served T N C loads F w lift x u).support, (asked r.2.2).ncard ≤ (asked u.2).ncard + 1 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have := lawWith_grows (μ := fun t => (asked t).encard) asked_ro (fixed_calls x u.1).law u.2 y hy
  rw [← (Set.toFinite _).cast_ncard_eq, ← (Set.toFinite _).cast_ncard_eq] at this
  exact_mod_cast this

/-! ## Weights that are drawn after the forms are fixed -/
theorem rare {ι : Type} [Fintype ι] {_ : Fintype (ι → Moulin.F)} (g : ι → Fp) :
    mean (unif (ι → Moulin.F)) (fun a => ind (∑ f, g f • a f = 0 ∧ ∃ f, g f ≠ 0)) ≤ (Fintype.card Moulin.F : ℝ≥0∞)⁻¹ := by
  by_cases h : ∃ f, g f ≠ 0
  · obtain ⟨f, hf⟩ := h
    refine (mean_ind_mono _ fun a _ e => e.1).trans (mean_shift (fun a : ι → Moulin.F => ∑ f, g f • a f) (fun d => ?_) 0).le
    refine ⟨Pi.single f ((g f)⁻¹ • d), fun x => ?_⟩
    simp only [Pi.add_apply, smul_add, sum_add_distrib]
    rw [sum_eq_single f (fun f' _ ne => by rw [Pi.single_eq_of_ne ne, smul_zero]) (fun e => absurd (mem_univ f) e),
      Pi.single_eq_same, smul_inv_smul₀ hf]
  · simp only [h, and_false, ind_false, mean_const, zero_le]
variable (L : Lead) (ω : Fin 4 → Coin) (R : Others)
theorem gap_congr {u v : View} (a : u.came = v.came) (b : u.table = v.table) (c : u.bits = v.bits) (d : u.weights = v.weights)
    (e : u.forms = v.forms) : gap L ω R u = gap L ω R v := by
  have opened : u.opened = v.opened := funext fun p => by rw [View.opened, View.opened, a]
  have shift : u.shift = v.shift := funext fun x => by unfold View.shift View.gamma; rw [opened, a]
  funext f
  rw [gap, gap, values, values, View.form, View.form, shift, b, c, d, e]
theorem good_grows {s : Stage T N F} {t t' : Answers} (h : Good T N C loads w (s, t)) (g : Grows t t') :
    Good T N C loads w (s, t') :=
  ⟨{ h.1 with next := fun j ι v' a b => let ⟨v, c, d, e⟩ := h.1.next j ι v' a b; ⟨v, c, next_mono g d, e⟩ }, h.2⟩
/-- After the last message of round 29, on a coin at which the weights have not been read. -/
theorem opened_le (H : Orders) (fit : Fit T N C) {α : Type} (p : Prog _ _ α) (u : Stage T N F × Answers)
    (hu : Good T N C loads (L.whole ω R) u) (op : Sent N C 29 u.1.2.1) (new : ω 3 ∉ asked u.2) :
    mean (lawWith (served T N C loads F (L.whole ω R) lift) p u)
      (fun r => ind (FalseForm N C L ω R (r.2.1.2.1.holding N C r.2.1.1 (L.whole ω R)))) ≤ (Fintype.card Moulin.F : ℝ≥0∞)⁻¹ := by
  obtain ⟨s, t⟩ := u
  have new : t (.inr (.forms (ω 3))) = none := not_not.1 new
  rw [Unread.served, under_early dist _ p s new fun s => ind (FalseForm N C L ω R (s.2.1.holding N C s.1 (L.whole ω R)))]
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
theorem agree {s : Stage T N F} {t : Answers} {c c' : Coin} (hu : Good T N C loads w (s, t)) (shut : ¬ Sent N C 29 s.2.1) :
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
theorem run_le (H : Orders) (fit : Fit T N C) (A : Adversary T N C loads F) {n : ℕ} (hA : Within T N C loads F A n) :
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
  · exact fun x u hu shut c c' => served_seen x u (agree L ω R (hu c) shut)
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
theorem div_card (n : ℕ) : (n / Fintype.card Coin : ℝ≥0∞) = .ofReal (n / P' ^ 12) := by
  have : Fintype.card Coin = P' ^ 12 := by
    have e {p : ℕ} : (p ^ 3) ^ 4 = p ^ 12 := (pow_mul p 3 4).symm
    rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_fin]
    exact e
  rw [this, ENNReal.ofReal_div_of_pos (by unfold P'; positivity), ← Nat.cast_pow, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
end Forms

theorem formCheck (H : Orders) : FormCheck := fun T N C loads E F A n fit hA => by
  refine mean_le _ fun κ _ => mean_le _ fun f _ => ?_
  rw [Moulin.Streams.mean_update 3, mean_comm, ENNReal.ofReal_add (by positivity) (by positivity), ← Mac.inv_card,
    ← Forms.div_card]
  refine mean_le _ fun ω _ => ?_
  rw [mean_comm]
  exact mean_le _ fun R _ => Forms.run_le _ ω R H fit A hA
end Graupel.Keygen.Whole
