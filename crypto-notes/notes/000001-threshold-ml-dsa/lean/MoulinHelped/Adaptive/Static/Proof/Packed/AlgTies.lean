-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.AlgTies`.
import MoulinHelped.Adaptive.Static.Proof.Packed.AlgPoints
open Moulin MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed
open Classical Finset Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G} {H : Finset (Party G)} {S : SessionView G}

def unmixL (q : ℕ) : (ℕ → Fp) →ₗ[Fp] Fp where
  toFun x := unmix x q
  map_add' x y := by unfold unmix mix; split_ifs <;> simp [mul_add, sum_add_distrib]
  map_smul' a x := by unfold unmix mix; split_ifs <;> simp [mul_sum, mul_left_comm]
theorem unmixL_apply (q : ℕ) (x : ℕ → Fp) : unmixL q x = unmix x q := rfl
theorem unmix_congr {x y : ℕ → Fp} {q : ℕ} (h : ∀ v, v < 256 ∨ v = q → x v = y v) : unmix x q = unmix y q := by
  by_cases hq : q < 256
  · have hm : mix x q = mix y q := by
      unfold mix; rw [if_pos hq, if_pos hq]
      exact sum_congr rfl fun v hv => by rw [h v (.inl (mem_range.1 hv))]
    unfold unmix; rw [if_pos hq, if_pos hq, hm]
  · unfold unmix; rw [if_neg hq, if_neg hq]; exact h q (.inr rfl)
theorem unmix_add' (x y : ℕ → Fp) (q : ℕ) : unmix (fun p => x p + y p) q = unmix x q + unmix y q := map_add (unmixL q) x y
theorem unmix_sum' {ι : Type} (u : Finset ι) (a : ι → Fp) (Y : ι → ℕ → Fp) (q : ℕ) :
    unmix (fun p => ∑ r ∈ u, a r * Y r p) q = ∑ r ∈ u, a r * unmix (Y r) q := by
  have := map_sum (unmixL q) (fun r => a r • Y r) u
  simp only [map_smul, unmixL_apply, smul_eq_mul] at this
  rw [← this]; congr 1; funext p; simp [Finset.sum_apply]

def coverCurve (t : Task G) (H : Finset (Party G)) (D : ℕ → Vals) (i : Party G) (g e : ℕ) : Twin :=
  if i ∈ H then cut (2 ^ 21, 2 ^ 21) (coverMove t H D i e) g else 0
theorem both_streams (st : Setting t H S) (δ : Bool → Vals) {D : ℕ → Vals} (hD : ∀ c ∈ t.parties ∩ G.corrupt, D (G.point c) = 0)
    (i : Party G) (h : ℕ) : ∀ c ∈ t.parties, c ≠ i →
      (c ∈ G.corrupt → (shiftP t H δ + veilP t H D) i c = 0 ∧ (shiftP t H δ + veilP t H D) c i = 0) ∧
      (∀ b, nth ((shiftP t H δ + veilP t H D) i c (.point b)) h = shiftCurve t H δ b i h (G.point c)) ∧
      nth ((shiftP t H δ + veilP t H D) i c (.deal false)) h = coverCurve t H D i h (G.point c) := by
  intro c hc hci
  refine ⟨fun hcC => moves_quiet st.ok.setup st.ok st.honest δ hD i (mem_inter.2 ⟨hc, hcC⟩), fun b => ?_, ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, nth_add_fun, nth_veil_point, add_zero, nth_shift_point]
    unfold shiftCurve; by_cases hiH : i ∈ H <;> simp [hiH, hci]
  · rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, nth_add_fun, nth_shift_deal, zero_add, nth_veil_deal]
    unfold coverCurve; by_cases hiH : i ∈ H <;> simp [hiH, hci]
theorem poly_both (st : Setting t H S) (T : Table G) (δ : Bool → Vals) {D : ℕ → Vals}
    (hD : ∀ c ∈ t.parties ∩ G.corrupt, D (G.point c) = 0) {i : Party G} (hi : i ∈ t.parties \ G.corrupt) (b : Bool) (e h : ℕ) :
    poly t i (S.holds (T + shiftP t H δ + veilP t H D) i) b e h = poly t i (S.holds T i) b e h + shiftCurve t H δ b i h e := by
  rw [add_assoc]
  exact poly_move st.ok.setup st.ok st.keyed T _ hi b h (shiftCurve_deg st.ok.setup st.ok δ b i h)
    (fun c hc hci => ⟨(both_streams st δ hD i h c hc hci).1, (both_streams st δ hD i h c hc hci).2.1 b⟩) e

def tieShift (t : Task G) (H : Finset (Party G)) (δ : Bool → Vals) (i : Party G) (g s : ℕ) : Fp :=
  ∑ r ∈ range (width t), (coefW G.point H r i).1 * tieMove t δ s (width t * g + r)
theorem tieMove_at (ht : Ok t) (δ : Bool → Vals) {g r : ℕ} (hr : r < width t) (s : ℕ) : tieMove t δ s (width t * g + r) =
    if g < mixing t then
      unmix (fun p => (δ false (t.slots * (width t * (g - g % polysPerUnit t + p % polysPerUnit t) + r) + p / polysPerUnit t)).1) (polysPerUnit t * s + g % polysPerUnit t)
    else if g < mixing t + tied t then (δ true (width t * (t.slots * (g - mixing t) + s) + r)).1 else 0 := by
  have hw := width_two ht
  have e1 : (width t * g + r) / width t = g := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
  have e2 : (width t * g + r) % width t = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  unfold tieMove
  simp only [e1, e2]
  split_ifs with h1 h2
  · rfl
  · congr 3
    have e3 : width t * g + r - width t * mixing t = width t * (g - mixing t) + r := by
      rw [Nat.mul_sub]; have := Nat.mul_le_mul_left (width t) (not_lt.1 h1); omega
    rw [tieAt, e3, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · rfl
theorem shiftCurve_fst (δ : Bool → Vals) (b : Bool) {i : Party G} (hiH : i ∈ H) {h : ℕ}
    (hh : h < 2 ^ 21) (e : ℕ) : (shiftCurve t H δ b i h e).1 =
      ∑ r ∈ range (width t), (coefW G.point H r i).1 * (raw t δ b e (width t * h + r)).1 := by
  unfold shiftCurve dealMove
  rw [if_pos hiH, cut_pair, if_pos hh]
  simp [leadL, lead, Prod.fst_sum]
theorem tie_move (st : Setting t H S) (T : Table G) (δ : Bool → Vals) {D : ℕ → Vals}
    (hD : ∀ c ∈ t.parties ∩ G.corrupt, D (G.point c) = 0) {i : Party G} (hi : i ∈ t.parties \ G.corrupt) (g : ℕ) {s : ℕ}
    (hs : s < t.slots) : tie t i (S.holds (T + shiftP t H δ + veilP t H D) i) g s =
      tie t i (S.holds T i) g s + if i ∈ H then tieShift t H δ i g s else 0 := by
  have hG := st.ok.setup
  have ht := st.ok
  have hpoly := poly_both st T δ hD hi
  by_cases hiH : i ∈ H
  swap
  · have : poly t i (S.holds (T + shiftP t H δ + veilP t H D) i) = poly t i (S.holds T i) := by
      funext b e h; rw [hpoly]; simp [shiftCurve, hiH]
    simp only [tie, this, hiH, if_false, add_zero]
  rw [if_pos hiH]
  have hw := width_two ht
  obtain ⟨hck, -⟩ := st.sized.units
  have hcov : coverDealings t ≤ 2 ^ 21 := st.sized.counts.2.2.2.2.2.1
  have hc0 : 0 < polysPerUnit t := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hck; omega
  have hmc : mixing t ≤ coverDealings t := by unfold coverDealings; omega
  unfold tieShift
  rw [sum_congr rfl fun r hr => by rw [tieMove_at ht δ (mem_range.1 hr) s]]
  unfold tie
  split_ifs with h1 h2
  · simp only [hpoly, Prod.fst_add]
    rw [unmix_add', add_right_inj]
    refine Eq.trans ?_ (unmix_sum' (range (width t)) (fun r => (coefW G.point H r i).1)
      (fun r p => (δ false (t.slots * (width t * (g - g % polysPerUnit t + p % polysPerUnit t) + r) + p / polysPerUnit t)).1) _)
    refine unmix_congr fun v hv => ?_
    have hvk : v / polysPerUnit t < t.slots := by
      rcases hv with hv | rfl
      · exact (Nat.div_lt_iff_lt_mul hc0).2 (by rw [mul_comm]; omega)
      · rw [Nat.mul_add_div hc0, Nat.div_eq_of_lt (Nat.mod_lt _ hc0), add_zero]; exact hs
    have hh : g - g % polysPerUnit t + v % polysPerUnit t < mixing t := by
      have hm : mixing t = polysPerUnit t * ceilDiv (11 * t.attempts) (width t) := rfl
      have := Nat.mod_lt v hc0
      have hdiv : g / polysPerUnit t < ceilDiv (11 * t.attempts) (width t) := (Nat.div_lt_iff_lt_mul hc0).2 (by rw [mul_comm, ← hm]; exact h1)
      have := Nat.div_add_mod g (polysPerUnit t)
      have := Nat.mul_le_mul_left (polysPerUnit t) (Nat.succ_le_of_lt hdiv)
      rw [hm]; rw [Nat.mul_succ] at this; omega
    rw [shiftCurve_fst δ false hiH (by omega)]
    exact sum_congr rfl fun r _ => by rw [raw_slot hG ht δ hvk]
  · simp only [hpoly, Prod.fst_add, add_right_inj]
    have hkt : t.slots * tied t ≤ 2 ^ 21 := by
      have h3 := st.sized.counts.2.1
      have : rest t true ≤ (count t true).1 := by simp only [count, ↓reduceIte]; omega
      have : t.slots * tied t ≤ rest t true := by unfold rest; simp only [if_true]; exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hh : t.slots * (g - mixing t) + s < 2 ^ 21 := by
      have : g - mixing t + 1 ≤ tied t := by omega
      have := Nat.mul_le_mul_left t.slots this
      rw [Nat.mul_succ] at this; omega
    rw [shiftCurve_fst δ true hiH hh, raw_zero]
  · simp
end MoulinHelped.Adaptive.Packed
