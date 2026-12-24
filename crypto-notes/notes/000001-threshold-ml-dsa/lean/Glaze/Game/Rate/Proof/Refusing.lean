import Glaze.Game.Rate.Proof.Faults
import Glaze.Game.Rate.Proof.Joined
/-! # The rate of a dealer that keeps most of the served deals -/
noncomputable section
namespace Glaze.Game.Rate
open Common hiding Vec
open Classical Finset Function
open scoped ENNReal
variable {ρ : Row} {Δ : Dealer ρ} {x : ℝ}

/-- Each rest of each set that may sign is served. -/
def Good (ρ : Row) (d : Deal ρ) : Prop := ∀ S : Finset (Party ρ), #S = ρ.T → ∀ i ∈ S,
  Served ρ ρ.rules ((d.heldBy i).share S i - ρ.cut S i (d.heldBy i).estimate)
theorem but_ge {pass : Deal ρ → Prop} {E : Set (Deal ρ)} (hE : (deal ρ).toOuterMeasure E ≤ 2⁻¹ ^ 100) (x0 : 0 < x) (x2 : x ≤ 3)
    (k : 1 ≤ x * ((deal ρ).toOuterMeasure {d | pass d ∨ d ∈ E}).toReal) :
    1 ≤ (1 + 2⁻¹ ^ 98) * x * ((deal ρ).toOuterMeasure {d | pass d}).toReal := by
  have a : (deal ρ).toOuterMeasure {d | pass d ∨ d ∈ E} ≤ (deal ρ).toOuterMeasure {d | pass d} + .ofReal (2⁻¹ ^ 100) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    exact (MeasureTheory.measure_union_le {d | pass d} E).trans (add_le_add le_rfl hE)
  have b := toReal_le_add_ofReal (by rw [← mean_ind]; exact mean_ind_ne_top _ _) (by positivity) a
  generalize ((deal ρ).toOuterMeasure {d | pass d}).toReal = y at b ⊢
  have c : 1 - 3 * 2⁻¹ ^ 100 ≤ x * y := by
    have := k.trans (mul_le_mul_of_nonneg_left b x0.le)
    have := mul_le_mul_of_nonneg_right x2 (show (0 : ℝ) ≤ 2⁻¹ ^ 100 by positivity)
    linarith
  rw [mul_assoc]
  exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left c (by positivity))
/-- A test that keeps the good deals passes with the chance `1/x` at least. -/
def Serves (Δ : Dealer ρ) (x : ℝ) : Prop := (0 < x ∧ x ≤ 2) ∧ ∀ pass : Deal ρ → Prop, (∀ d, Good ρ d → pass d) →
  1 ≤ x * ((deal ρ).toOuterMeasure {d | pass d}).toReal
theorem Serves.most (h : Serves Δ x) (k : Δ.KeepsMost) : 1 ≤ (1 + 2⁻¹ ^ 98) * x * ((deal ρ).toOuterMeasure {d | Δ.pass d}).toReal := by
  obtain ⟨cut, E, hE, keep⟩ := k
  refine but_ge hE h.1.1 (h.1.2.trans (by norm_num)) (h.2 _ fun d hd => or_iff_not_imp_right.2 fun e => keep d e fun S hS i hi => ?_)
  rw [Dealer.rest, cut]; exact hd S hS i hi
theorem Serves.rate_le (h : Serves Δ x) (k : Δ.KeepsMost) (R : ℝ) (s : Δ.Sound R) : R ≤ (1 + 2⁻¹ ^ 98) * x := by
  have m := h.most k
  have e := s.rate
  have p0 := (mul_pos_iff_of_pos_left (mul_pos (by positivity) h.1.1)).1 (zero_lt_one.trans_le m)
  exact le_of_mul_le_mul_left (by linarith) p0
theorem refusing_most (h : ρ ∈ rows) (k : Δ.Keeps) : Δ.refusing.KeepsMost :=
  ⟨k.1, _, faultsRare ρ h Δ k.1, fun d e g => ⟨k.2 d g, e⟩⟩
theorem refusing_sound {r : ℝ} (s : Δ.Sound r) (h : Serves Δ.refusing x) (k : Δ.refusing.KeepsMost) : ∃ R, Δ.refusing.Sound R :=
  have p0 := (mul_pos_iff_of_pos_left (mul_pos (by positivity) h.1.1)).1 (zero_lt_one.trans_le (h.most k))
  ⟨_, fun d hd => s.check d hd.1, mul_inv_cancel₀ p0.ne'⟩
theorem rates_le : ∀ x ∈ rates, x ≤ 2 := by simp only [rates, List.forall_mem_cons]; norm_num
theorem serves {p} (hp : p ∈ rows.zip rates) (Δ : Dealer p.1) : Serves Δ p.2 :=
  ⟨⟨(bounded p hp).1, rates_le _ (List.of_mem_zip hp).2⟩, (bounded p hp).2.2⟩

theorem rateRefusing_of (h : Printed) : RateRefusing := by
  refine fun p hp => ⟨fun L => ?_, fun Δ k => ⟨(serves hp Δ).rate_le k, atRate_of h ((serves hp Δ).rate_le k)⟩⟩
  obtain ⟨r, -, s⟩ := rateDealer p hp L
  have k := refusing_most (List.of_mem_zip hp).1 (rateKept.2.1 p.1 L)
  exact ⟨k, refusing_sound s (serves hp _) k⟩

theorem ownRateRefusing_of (h : Printed) (k : RatePrinted) : OwnRateRefusing := by
  intro p hp
  obtain ⟨R₀, le, s₀⟩ := (k p hp).1
  have x : ∀ x ∈ printedRates, 0 < x ∧ x ≤ 3 := by simp only [printedRates, List.forall_mem_cons]; norm_num
  obtain ⟨x0, x3⟩ := x _ (List.of_mem_zip hp).2
  have most {Δ : Dealer p.1} (m : Δ.KeepsMostPrinted) : 1 ≤ (1 + 2⁻¹ ^ 98) * p.2 * ((deal p.1).toOuterMeasure {d | Δ.pass d}).toReal := by
    obtain ⟨E, hE, keep⟩ := m
    refine but_ge hE x0 x3 (s₀.rate.ge.trans ?_)
    rw [mul_comm]
    refine mul_le_mul le (ENNReal.toReal_mono (by rw [← mean_ind]; exact mean_ind_ne_top _ _) (MeasureTheory.measure_mono fun d hd => ?_))
      ENNReal.toReal_nonneg x0.le
    exact or_iff_not_imp_right.2 fun e => keep d e hd
  have pos {Δ : Dealer p.1} (m : Δ.KeepsMostPrinted) := (mul_pos_iff_of_pos_left (mul_pos (by positivity) x0)).1 (zero_lt_one.trans_le (most m))
  have bound {Δ : Dealer p.1} (m : Δ.KeepsMostPrinted) (R : ℝ) (s : Δ.Sound R) : R ≤ (1 + 2⁻¹ ^ 98) * p.2 :=
    le_of_mul_le_mul_left (by linarith [most m, s.rate]) (pos m)
  have m : (p.1.trier []).refusing.KeepsMostPrinted :=
    ⟨_, faultsRare p.1 (List.mem_of_mem_drop (List.of_mem_zip hp).1) (p.1.trier []) rfl, fun d e g => ⟨g, e⟩⟩
  exact ⟨⟨m, _, fun d hd => s₀.check d hd.1, mul_inv_cancel₀ (pos m).ne'⟩, fun Δ m => ⟨bound m, atRate_of h (bound m)⟩⟩

/-- No weight reads `u₀`. -/
theorem cut_centre (d : Deal ρ) (u : Pair) (S i) : ρ.cut S i ((Deal.mk d.piece (update d.estimate ∅ u)).heldBy i).estimate =
    ρ.cut S i (d.heldBy i).estimate := by
  have (wt : ℕ → ℕ → ℤ) : ∑ G with i ∈ G, wt #G #(G ∩ S) • ((Deal.mk d.piece (update d.estimate ∅ u)).heldBy i).estimate G =
      ∑ G with i ∈ G, wt #G #(G ∩ S) • (d.heldBy i).estimate G :=
    sum_congr rfl fun G hG => by simp [Deal.heldBy, update_of_ne (ne_empty_of_mem (mem_filter.1 hG).2)]
  simp only [Row.cut, this]
theorem has_rate (h : ρ ∈ rows) : ∃ x, (ρ, x) ∈ rows.zip rates := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem h
  have hn' : n < rates.length := hn
  exact ⟨rates[n], List.mem_iff_getElem.2 ⟨n, by simpa using ⟨hn, hn'⟩, List.getElem_zip⟩⟩
theorem Serves.exists (s : Serves Δ x) : ∃ d, Good ρ d := by
  by_contra e
  have := s.2 (fun _ => False) fun d hd => e ⟨d, hd⟩
  simp at this
  linarith
theorem keepsExcludes : KeepsExcludes := by
  intro ρ h a Δ k
  obtain ⟨x, hx⟩ := has_rate h
  obtain ⟨d, hd⟩ := (serves hx Δ).exists
  refine (k.2 ⟨d.piece, update d.estimate ∅ (fun _ => 2 ^ 36, 0)⟩ fun S hS i hi => ?_).2 (.inl ⟨a, .inl ⟨⟨0, by norm_num⟩, ?_⟩⟩)
  · rw [Dealer.rest, k.1, cut_centre]; exact hd S hS i hi
  · simp
end Glaze.Game.Rate
