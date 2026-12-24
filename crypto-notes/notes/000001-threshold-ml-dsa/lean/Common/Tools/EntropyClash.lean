import Common.Tools.RingSlots
import Common.Tools.Rounding
import Common.Tools.Mean
import Common.Laws
/-! # For a uniform matrix, the images of two draws seldom differ by a short vector -/
noncomputable section
namespace Common.Entropy
open Classical Finset Function Slots
open Negacyclic (modNat_pair pair_div_mod)
open scoped ENNReal
variable {α β : Type} {n : ℕ}

/-- Each place of Q must meet an event that the places outside Q choose, and that has chance at most c. -/
theorem each_events (p : Fin n → PMF α) (Q : Finset (Fin n)) (E : (Fin n → α) → Fin n → α → Prop) (c : ℝ≥0∞)
    (hE : ∀ v v', (∀ k ∉ Q, v k = v' k) → E v = E v') (hc : ∀ v k, mean (p k) (fun a => ind (E v k a)) ≤ c) :
    mean (each n p) (fun v => ind (∀ k ∈ Q, E v k (v k))) ≤ c ^ #Q := by
  suffices h : ∀ Q' : Finset (Fin n), Q' ⊆ Q → mean (each n p) (fun v => ind (∀ k ∈ Q', E v k (v k))) ≤ c ^ #Q' from
    h Q Subset.rfl
  intro Q'
  induction Q' using Finset.induction_on with
  | empty => intro _; simp
  | insert i Q' hi ih =>
    intro hs
    have hiQ : i ∈ Q := hs (mem_insert_self _ _)
    rw [mean_each_update p i, mean_comm, card_insert_of_notMem hi, pow_succ']
    refine le_trans (mean_mono _ (g' := fun v => c * ind (∀ k ∈ Q', E v k (v k))) fun v _ => ?_) ?_
    · have e : ∀ a, E (update v i a) = E v := fun a =>
        hE _ _ fun k hk => update_of_ne (by rintro rfl; exact hk hiQ) _ _
      have e2 : ∀ a, ind (∀ k ∈ insert i Q', E (update v i a) k (update v i a k)) =
          ind (∀ k ∈ Q', E v k (v k)) * ind (E v i a) := by
        intro a
        rw [← ind_and, e, forall_mem_insert, update_self, and_comm]
        congr 2
        exact propext (forall₂_congr fun k hk => by rw [update_of_ne (by rintro rfl; exact hi hk)])
      simp only [e2, mean_mul]
      rw [mul_comm]
      exact mul_le_mul_left (hc v i) _
    · rw [mean_mul]
      exact mul_le_mul_right (ih ((subset_insert _ _).trans hs)) _

/-- A chance whose square is at most K is at most e + K/e. -/
theorem le_of_sq {x K e : ℝ≥0∞} (h : x * x ≤ K) (h0 : e ≠ 0) (h1 : e ≠ ⊤) : x ≤ e + e⁻¹ * K := by
  rcases le_total x e with hx | hx
  · exact hx.trans le_self_add
  · refine le_trans ?_ le_add_self
    calc x = e⁻¹ * (e * x) := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 h1, one_mul]
      _ ≤ e⁻¹ * K := by gcongr; exact (mul_le_mul_left hx x).trans h

/-- The square of the chance of an event is at most the chance of a relation that any two of its points meet. -/
theorem sq_le_pair (l : PMF α) (E : α → Prop) (T : α → α → Prop) (h : ∀ a b, E a → E b → T a b) :
    mean l (fun a => ind (E a)) * mean l (fun a => ind (E a)) ≤ mean l fun b => mean l fun a => ind (T a b) := by
  rw [← mean_mul]
  refine mean_mono _ fun b _ => ?_
  rw [mul_comm, ← mean_mul]
  refine mean_mono _ fun a _ => ?_
  rw [← ind_and]
  exact ind_mono fun hh => h _ _ hh.2 hh.1

/-- Each value of u is the residue of an integer of size at most 600,000. -/
def Short (u : Vec 6 Fq) : Prop := ∀ k, ∃ z : ℤ, |z| ≤ 600000 ∧ u k = z

theorem short_of_high {t t' : Vec 6 Fq} (h : high t = high t') : Short (t - t') := by
  intro k
  have h1 := congrArg Fin.val (congrFun h k)
  have a : (t k).val < 8380417 := ZMod.val_lt _
  have a' : (t' k).val < 8380417 := ZMod.val_lt _
  refine ⟨(t k).val - (t' k).val, ?_, by simp⟩
  simp only [high_form, modpm, Fin.val_ofNat] at h1
  rw [abs_le]
  split_ifs at h1 <;> omega

theorem short_of_highBits {w w' : Vec 6 Fq} (h : highBits w = highBits w') : Short (w - w') := fun k => by
  obtain ⟨z, hz, e⟩ := same_high (congrFun h k)
  exact ⟨z, hz.trans (by norm_num), e⟩

theorem card_places (n : ℕ) (p : Fin 256 → Prop) [DecidablePred p] :
    #{k : Fin (n * 256) | p k.modNat} = n * #{k : Fin 256 | p k} := by
  have : ({k : Fin (n * 256) | p k.modNat} : Finset _) =
      ((univ : Finset (Fin n)) ×ˢ ({k : Fin 256 | p k} : Finset _)).map finProdFinEquiv.toEmbedding := by
    ext k
    rw [mem_map_equiv]
    simp [finProdFinEquiv]
  rw [this, card_map, card_product, card_univ, Fintype.card_fin]

theorem card_low {j : ℕ} (hj : j ≤ 256) : #{k : Fin 256 | k.val < j} = j := by
  rw [Fin.card_filter_val_lt]; omega

theorem card_high {j : ℕ} (hj : j ≤ 256) : #{k : Fin 256 | j ≤ k.val} = 256 - j := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin 256))) fun k => k.val < j
  simp only [not_lt, card_low hj, card_univ, Fintype.card_fin] at h
  omega

theorem window (a : Fq) : mean (unif Fq) (fun x => ind (∃ z : ℤ, |z| ≤ 600000 ∧ a + x = z)) ≤ 1 / 4 := by
  have h := mean_unif_set (α := Fq) ((fun z : ℤ => (z : Fq) - a) '' (Finset.Icc (-600000) 600000 : Finset ℤ)) 1200001
    ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard]; simp))
  refine le_trans (mean_mono _ fun x _ => ind_mono ?_) (h.trans ?_)
  · rintro ⟨z, hz, e⟩
    exact ⟨z, by simpa [abs_le] using hz, by simp [← e]⟩
  · rw [ZMod.card, ENNReal.div_le_iff (by simp [q]) (by simp), one_div, mul_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num [q]

/-- For a uniform A, the image of v is short with a chance that falls with the roots at which v does not vanish. -/
theorem short_image (v : Vec 5 Fq) :
    mean (unif Mat) (fun A => ind (Short (A.app v))) ≤ ((1 / 4) ^ 6) ^ (256 - #(zeros v)) := by
  choose B hB using reach v
  have hJ : #(zeros v) ≤ 256 := by simpa using card_le_univ (zeros v)
  calc _ = mean (unif (Vec 6 Fq)) fun x => mean (unif Mat) fun A => ind (Short (Mat.app (A + B x) v)) := by
        rw [← mean_const (unif (Vec 6 Fq)) (mean (unif Mat) _)]
        exact mean_congr _ fun x _ =>
          (mean_unif_equiv (Equiv.addRight (B x)) fun A : Mat => ind (Short (A.app v))).symm
    _ ≤ _ := by
      rw [mean_comm]
      refine mean_le _ fun A _ => ?_
      have h := each_events (fun _ : Fin (6 * 256) => unif Fq) {k | #(zeros v) ≤ k.modNat.val}
        (fun _ k x => ∃ z : ℤ, |z| ≤ 600000 ∧ A.app v k + x = z) (1 / 4) (fun _ _ _ => rfl) fun _ k => window _
      rw [card_places 6 fun k => #(zeros v) ≤ k.val, card_high hJ, pow_mul, ← unif_pi] at h
      refine le_trans (mean_mono _ fun x _ => ind_mono fun hs k hk => ?_) h
      obtain ⟨z, hz, e⟩ := hs k
      exact ⟨z, hz, by rw [← e, add_app, Pi.add_apply, hB x k (mem_filter.1 hk).2]⟩

/-- A draw with little mass on each residue seldom differs from y by a vector that vanishes at the roots in J. -/
theorem vanish (p : PMF α) (ρ : α → Fq) {δ : ℝ≥0∞} (hp : ∀ c, mean p (fun a => ind (ρ a = c)) ≤ δ) (y : Vec 5 Fq)
    (J : Finset (Fin 256)) :
    mean (each (5 * 256) fun _ => p) (fun v => ind (J ⊆ zeros ((fun k => ρ (v k)) - y))) ≤ (δ ^ 5) ^ #J := by
  have hJ : #J ≤ 256 := by simpa using card_le_univ J
  let Q : Finset (Fin (5 * 256)) := {k | k.modNat.val < #J}
  let W (v : Vec 5 α) (w : Vec 5 Fq) : Prop := J ⊆ zeros (w - y) ∧ ∀ k ∉ Q, w k = ρ (v k)
  have h := each_events (fun _ : Fin (5 * 256) => p) Q (fun v k a => ρ a = epsilon (W v) k) δ
    (fun v v' hv => by
      have : W v = W v' := funext fun w => propext (and_congr_right fun _ => forall₂_congr fun k hk => by rw [hv k hk])
      rw [this]) fun _ _ => hp _
  rw [card_places 5 fun k => k.val < #J, card_low hJ, pow_mul] at h
  refine le_trans (mean_mono _ fun v _ => ind_mono fun hv k _ => ?_) h
  have hw : W v (epsilon (W v)) := epsilon_spec ⟨fun k => ρ (v k), hv, fun _ _ => rfl⟩
  have hz := zero_of_roots J (elt (fun k => ρ (v k)) k.divNat - elt (epsilon (W v)) k.divNat) (fun i hi => by
      have h1 := (mem_filter.1 (hv hi)).2 k.divNat
      have h2 := (mem_filter.1 (hw.1 hi)).2 k.divNat
      have e : ∀ w : Vec 5 Fq, elt (w - y) k.divNat = elt w k.divNat - elt y k.divNat := fun _ => rfl
      rw [e, ev_sub] at h1 h2
      rw [ev_sub]; linear_combination h1 - h2)
    fun e he => by
      simp only [Pi.sub_apply, elt]
      rw [hw.2 _ (by simp only [Q, mem_filter, mem_univ, true_and, modNat_pair]; omega), sub_self]
  have := congrFun hz k.modNat
  simpa only [Pi.sub_apply, elt, pair_div_mod, Pi.zero_apply, sub_eq_zero] using this

/-- The chance that the images of two draws differ by a short vector. -/
def clash (p : PMF α) (ρ : α → Fq) (A : Mat) : ℝ≥0∞ := mean (each (5 * 256) fun _ => p) fun v' =>
  mean (each (5 * 256) fun _ => p) fun v => ind (Short (A.app ((fun k => ρ (v k)) - fun k => ρ (v' k))))

theorem mean_clash (p : PMF α) (ρ : α → Fq) {δ : ℝ≥0∞} (hp : ∀ c, mean p (fun a => ind (ρ a = c)) ≤ δ) :
    mean (unif Mat) (clash p ρ) ≤ (δ ^ 5 + (1 / 4) ^ 6) ^ 256 := by
  unfold clash
  rw [mean_comm]
  refine mean_le _ fun v' _ => ?_
  rw [mean_comm]
  set y : Vec 5 Fq := fun k => ρ (v' k)
  calc _ ≤ mean (each (5 * 256) fun _ => p) fun v => ∑ J : Finset (Fin 256),
        ((1 / 4 : ℝ≥0∞) ^ 6) ^ (256 - #J) * ind (J ⊆ zeros ((fun k => ρ (v k)) - y)) := by
        refine mean_mono _ fun v _ => (short_image _).trans ?_
        refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_univ (zeros ((fun k => ρ (v k)) - y))))
        simp [ind]
    _ ≤ ∑ J : Finset (Fin 256), (δ ^ 5) ^ #J * ((1 / 4) ^ 6) ^ (256 - #J) := by
        rw [mean_sum]
        refine sum_le_sum fun J _ => ?_
        rw [mean_mul, mul_comm]
        exact mul_le_mul_left (vanish p ρ hp y J) _
    _ = _ := by simpa using Fintype.sum_pow_mul_eq_add_pow (Fin 256) (δ ^ 5) ((1 / 4) ^ 6)

end Common.Entropy
