import Ml87.Glaze.Game.Rate.Proof.Faults
import Ml87.Glaze.Game.Rate.Proof.Joined
-- A copy of `Glaze.Game.Rate.Proof.Refusing` at the constants of ML-DSA-87.
/-! # The rate of a dealer that keeps most of the served deals -/
noncomputable section
namespace Glaze.Game.Rate
open Common hiding Vec
open Classical Finset Function
open scoped ENNReal
variable {ρ : Row} {Δ : Dealer ρ} {x : ℝ}

theorem but_ge {pass : Deal ρ → Prop} {E : Set (Deal ρ)} (hE : (deal ρ).toOuterMeasure E ≤ 2⁻¹ ^ 100) (x0 : 0 < x) (x2 : x ≤ 2)
    (k : 1 ≤ x * ((deal ρ).toOuterMeasure {d | pass d ∨ d ∈ E}).toReal) :
    1 ≤ (1 + 2⁻¹ ^ 98) * x * ((deal ρ).toOuterMeasure {d | pass d}).toReal := by
  have a : (deal ρ).toOuterMeasure {d | pass d ∨ d ∈ E} ≤ (deal ρ).toOuterMeasure {d | pass d} + .ofReal (2⁻¹ ^ 100) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    exact (MeasureTheory.measure_union_le {d | pass d} E).trans (add_le_add le_rfl hE)
  have b := toReal_le_add_ofReal (by rw [← mean_ind]; exact mean_ind_ne_top _ _) (by positivity) a
  generalize ((deal ρ).toOuterMeasure {d | pass d}).toReal = y at b ⊢
  have c : 1 - 2 * 2⁻¹ ^ 100 ≤ x * y := by
    have := k.trans (mul_le_mul_of_nonneg_left b x0.le)
    have := mul_le_mul_of_nonneg_right x2 (show (0 : ℝ) ≤ 2⁻¹ ^ 100 by positivity)
    linarith
  rw [mul_assoc]
  exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left c (by positivity))
/-- A test that keeps the good deals passes with the chance `1/x` at least. -/
def Serves (Δ : Dealer ρ) (x : ℝ) : Prop := (0 < x ∧ x ≤ 2) ∧ ∀ pass : Deal ρ → Prop, (∀ d, (∀ t, Good ρ (Δ.size t) d) → pass d) →
  1 ≤ x * ((deal ρ).toOuterMeasure {d | pass d}).toReal
theorem Serves.most (h : Serves Δ x) (k : Δ.KeepsMost) : 1 ≤ (1 + 2⁻¹ ^ 98) * x * ((deal ρ).toOuterMeasure {d | Δ.pass d}).toReal := by
  obtain ⟨cut, E, hE, keep⟩ := k
  refine but_ge hE h.1.1 h.1.2 (h.2 _ fun d hd => or_iff_not_imp_right.2 fun e => keep d e fun S hS i hi => ?_)
  rw [Dealer.rest, cut]; exact hd _ S hS i hi
theorem Serves.rate_le (h : Serves Δ x) (k : Δ.KeepsMost) (R : ℝ) (s : Δ.Sound R) : R ≤ (1 + 2⁻¹ ^ 98) * x := by
  have m := h.most k
  have e := s.rate
  have p0 := (mul_pos_iff_of_pos_left (mul_pos (by positivity) h.1.1)).1 (zero_lt_one.trans_le m)
  exact le_of_mul_le_mul_left (by linarith) p0
theorem refusing_most (h : ρ ∈ rows) (k : Δ.Keeps) (ro : Δ.OnRows) : Δ.refusing.KeepsMost :=
  ⟨k.1, _, faultsRare ρ h Δ k.1 ro, fun d e g => ⟨k.2 d g, e⟩⟩
theorem refusing_sound {r : ℝ} (s : Δ.Sound r) (h : Serves Δ.refusing x) (k : Δ.refusing.KeepsMost) : ∃ R, Δ.refusing.Sound R :=
  have p0 := (mul_pos_iff_of_pos_left (mul_pos (by positivity) h.1.1)).1 (zero_lt_one.trans_le (h.most k))
  ⟨_, fun d hd => s.check d hd.1, mul_inv_cancel₀ p0.ne'⟩
theorem rates_le : ∀ x ∈ rates, x ≤ 2 := by simp only [rates, List.forall_mem_cons]; norm_num
theorem keyRates_le : ∀ x ∈ keyRates, x ≤ 2 := by simp only [keyRates, List.forall_mem_cons]; norm_num
theorem serves_one {p} (hp : p ∈ rows.zip rates) {Δ : Dealer p.1} (one : Δ.OneSize) : Serves Δ p.2 :=
  ⟨⟨(bounded p hp).1, rates_le _ (List.of_mem_zip hp).2⟩, fun pass keep => (bounded p hp).2.2 pass fun d hd => keep d fun t => by
    rw [show Δ.size t = p.1.size from congrArg Row.size (one t)]; exact hd⟩
theorem serves_all {p} (hp : p ∈ rows.zip keyRates) {Δ : Dealer p.1} (ro : Δ.OnRows) : Serves Δ p.2 :=
  ⟨⟨(family_ge p hp).1, keyRates_le _ (List.of_mem_zip hp).2⟩, fun pass keep => (family_ge p hp).2 pass fun d hd => keep d fun t => hd _ (ro t)⟩

theorem rateRefusing_of (h : Printed) : RateRefusing := by
  refine ⟨fun p hp => ⟨fun L => ?_, fun Δ k one => ?_⟩, fun p hp => ⟨fun L => ?_, fun Δ k ro => ?_⟩⟩
  · obtain ⟨r, -, s⟩ := rateDealer p hp L
    have k := refusing_most (List.of_mem_zip hp).1 (Δ := p.1.dealer L) (keeps ..) fun _ => (List.of_mem_zip hp).1
    exact ⟨k, fun _ => rfl, refusing_sound s (serves_one hp fun _ => rfl) k⟩
  · exact ⟨(serves_one hp one).rate_le k, atRate_of h fun R s _ => (serves_one hp one).rate_le k R s⟩
  · obtain ⟨r, -, s⟩ := rateFamily p hp L
    have ro := onRows (List.of_mem_zip hp).1 L
    have k := refusing_most (List.of_mem_zip hp).1 (Δ := p.1.familyDealer L) (keeps ..) ro
    exact ⟨k, ro, refusing_sound s (serves_all hp ro) k⟩
  · exact ⟨(serves_all hp ro).rate_le k, atRate_of h fun R s _ => (serves_all hp ro).rate_le k R s⟩

/-- No weight reads `u₀`. -/
theorem cut_centre (z : Size) (d : Deal ρ) (u : Pair) (S i) : (ρ.sized z).cut S i ((Deal.mk d.piece (update d.estimate ∅ u)).heldBy i).estimate =
    (ρ.sized z).cut S i (d.heldBy i).estimate := by
  have (wt : ℕ → ℕ → ℤ) : ∑ G with i ∈ G, wt #G #(G ∩ S) • ((Deal.mk d.piece (update d.estimate ∅ u)).heldBy i).estimate G =
      ∑ G with i ∈ G, wt #G #(G ∩ S) • (d.heldBy i).estimate G :=
    sum_congr rfl fun G hG => by simp [Deal.heldBy, update_of_ne (ne_empty_of_mem (mem_filter.1 hG).2)]
  simp only [Row.cut, this]
theorem has_rate (h : ρ ∈ rows) : ∃ x, (ρ, x) ∈ rows.zip keyRates := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem h
  have hn' : n < keyRates.length := hn
  exact ⟨keyRates[n], List.mem_iff_getElem.2 ⟨n, by simpa using ⟨hn, hn'⟩, List.getElem_zip⟩⟩
theorem Serves.exists (s : Serves Δ x) : ∃ d, ∀ t, Good ρ (Δ.size t) d := by
  by_contra e
  have := s.2 (fun _ => False) fun d hd => e ⟨d, hd⟩
  simp at this
  linarith
theorem keepsExcludes : KeepsExcludes := by
  intro ρ h a Δ ro k
  obtain ⟨x, hx⟩ := has_rate h
  obtain ⟨d, hd⟩ := (serves_all hx (Δ := Δ) ro).exists
  refine (k.2 ⟨d.piece, update d.estimate ∅ (fun _ => 2 ^ 36, 0)⟩ fun S hS i hi => ?_).2 (.inl ⟨a, .inl ⟨⟨0, by norm_num⟩, ?_⟩⟩)
  · rw [Dealer.rest, k.1, cut_centre]; exact hd _ S hS i hi
  · simp
end Glaze.Game.Rate
