import Refine.FrazilLarge.Statement.Model
import Refine.FrazilLarge.Proof.Profile.Seats
import Refine.Frazil.Proof.Commit.Chains
import Refine.SeedEngine.Proof.Fields.Gen
import MoulinTables.Proof.Honest.Point
/-! # The chains and the profile of a row -/
noncomputable section
namespace Refine.FrazilLarge.Model
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open Refine.Frazil (squares ceilDiv)
open Refine.Frazil.Proof (picked place_of ceilDiv_le chainTo_eq)
open _root_.MoulinTables (ChainsFit)
open _root_.MoulinCores (Picked width)
open Finset

theorem chain_picked {a h m : ℕ} {x : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ 100) (hm : m ≤ 11) (lo : 17424 * 100 < spreadOf a) (hi : spreadOf a ≤ 17424 * squares (m + 1))
    (e : (2 ^ 17) ^ 2 * x * 100 = spreadOf a) :
    1 ≤ (noiseChain a h).1 ∧ (noiseChain a h).1 ≤ m ∧ Picked (2 ^ 17 * √(x / h)) (noiseChain a h) := by
  obtain ⟨i, i1, i2, i3, i4⟩ := place_of (n := ceilDiv (spreadOf a) (17424 * h)) (m := m)
    (not_le.1 fun c => by rw [ceilDiv_le (by omega)] at c; omega)
    ((ceilDiv_le (by omega)).2 (hi.trans (Nat.mul_le_mul_right _ (by omega))))
  have e0 : (noiseChain a h).1 = i := congrArg Prod.fst (chainTo_eq (by omega) i3 i4)
  refine ⟨e0 ▸ i1, e0 ▸ i2, picked (V := (2 ^ 17) ^ 2 * (x / h)) (by omega) ?_ ?_ (by omega) i3 i4⟩
  · rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  · have : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← e]; field_simp
theorem chains_fit {h₀ h₁ : ℕ} (a : 1 ≤ h₀ ∧ h₀ ≤ 100) (b : 1 ≤ h₁ ∧ h₁ ≤ 100) : ChainsFit ⟨noiseChain 0 h₀, noiseChain 1 h₁⟩ ∧
    Picked (2 ^ 17 * √((MoulinTables.Row.three.smooth₁ + 32 * 1183 ^ 2) / h₀)) (noiseChain 0 h₀) ∧
    Picked (2 ^ 17 * √((MoulinTables.Row.three.smooth₂ + 1200 ^ 2) / h₁)) (noiseChain 1 h₁) := by
  have s : squares 11 = 40743991791337111 ∧ squares 12 = 1914100327957715672 := by decide +kernel
  obtain ⟨a1, a2, a3⟩ := chain_picked (a := 0) (m := 11) (x := MoulinTables.Row.three.smooth₁ + 32 * 1183 ^ 2) a.1 a.2 le_rfl
    (by simp [spreadOf, q]) (by rw [s.2]; simp [spreadOf, q]) (by
      simp [spreadOf, MoulinTables.Row.k₁, MoulinTables.Row.k₂, MoulinTables.Row.n, MoulinTables.Row.smooth₁,
        MoulinTables.Row.step₁, q]
      norm_num)
  obtain ⟨b1, b2, b3⟩ := chain_picked (a := 1) (m := 10) (x := MoulinTables.Row.three.smooth₂ + 1200 ^ 2) b.1 b.2 (by omega)
    (by simp [spreadOf, q]) (by rw [s.1]; simp [spreadOf, q]) (by
      simp [spreadOf, MoulinTables.Row.k₂, MoulinTables.Row.n, MoulinTables.Row.smooth₂, MoulinTables.Row.step₂, q]
      norm_num)
  exact ⟨⟨⟨a1, a2, (MoulinCores.ChainRows.Picked.le a3).1⟩, b1, b2, (MoulinCores.ChainRows.Picked.le b3).1⟩, a3, b3⟩
theorem wide_enough {x : ℝ} {d : ℕ × ℕ} {k : ℕ} (hx : 0 ≤ x) (hk : 0 < k) (h : Picked (2 ^ 17 * √(x / k)) d) :
    0 ≤ width d / 2 ^ 17 ∧ x ≤ k * (width d / 2 ^ 17) ^ 2 := by
  have a : √(x / k) ≤ width d / 2 ^ 17 := by rw [le_div_iff₀ (by positivity), mul_comm]; exact h.2.2.1
  refine ⟨(Real.sqrt_nonneg _).trans a, ?_⟩
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) a 2
  rwa [Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity), mul_comm] at this

variable {p : Profile}
/-- The ranks that send place i of part a. -/
def senders (p : Profile) (a x i : ℕ) : Finset (Fin p.terms.n.val) := univ.filter fun j => i ∈ sentPlaces p a x j.val
theorem mem_senders {a x i : ℕ} {j : Fin p.terms.n.val} : j ∈ senders p a x i ↔ i ∈ sentPlaces p a x j.val := by simp [senders]
/-- Each place lies in one piece, and its senders are the panel of that piece. -/
theorem card_senders (h : Seated p) {a : ℕ} (ha : a < 2) (x : ℕ) {i : ℕ} (hi : i < places a) : #(senders p a x i) = panelSize p a := by
  have n := h.sizes
  have ex : ∃ k, i < cut p a (k + 1) := ⟨p.terms.n.val - 1, by rw [Nat.sub_add_cancel (by omega), h.cut_last]; exact hi⟩
  have up := Nat.find_spec ex
  have lt : Nat.find ex < p.terms.n.val := by
    have := Nat.find_min' ex (m := p.terms.n.val - 1) (by rw [Nat.sub_add_cancel (by omega), h.cut_last]; exact hi)
    omega
  have down : cut p a (Nat.find ex) ≤ i := by
    rcases e : Nat.find ex with _ | k
    · simp [cut]
    · exact not_lt.1 (Nat.find_min ex (by omega))
  generalize Nat.find ex = k at *
  have mem (j : ℕ) : i ∈ sentPlaces p a x j ↔ j ∈ panel p a (x + k) := by
    simp only [sentPlaces, sentPieces, placesOf, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_range'_1, decide_eq_true_eq]
    refine ⟨fun ⟨l, ⟨_, hl⟩, b, c⟩ => ?_, fun hj => ⟨k, ⟨lt, hj⟩, down, by omega⟩⟩
    rcases lt_trichotomy l k with o | rfl | o
    · have := cut_mono p a (show l + 1 ≤ k from o); have := cut_mono p a (Nat.le_succ l); omega
    · exact hl
    · have := cut_mono p a (show k + 1 ≤ l from o); omega
  refine (card_map Fin.valEmbedding).symm.trans (Eq.trans (congrArg _ ?_)
    ((List.toFinset_card_of_nodup (h.panel_nodup ha (x + k))).trans (by simp [panel])))
  ext j
  simp only [mem_map, mem_senders, mem, Fin.valEmbedding_apply, List.mem_toFinset]
  exact ⟨fun ⟨b, hb, e⟩ => e ▸ hb, fun hj => ⟨⟨j, h.panel_lt hj⟩, hj, rfl⟩⟩

instance finK : Fintype K :=
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [SeedEngine.Proof.Rings.card_K]; positivity)
  .ofFinite K
/-- The profile of a row. -/
@[reducible] def profileOf (p : Profile) (at' : ℕ → ℕ) : LargeTables.Profile where
  N := p.terms.n.val
  f := p.terms.f.val
  T := p.t.val
  T₁ := panelSize p 0
  T₂ := panelSize p 1
  chain := p.chain
  wide a i := senders p 0 (at' a) i
  narrow a i := senders p 1 (at' a) i
  dev := LargeTables.devs ⟨noiseChain 0 (panelSize p 0 - p.terms.f.val), noiseChain 1 (panelSize p 1 - p.terms.f.val)⟩
  rank := Moulin.ranked
  Toss := K
  toss := ⟨0⟩
theorem honest (h : Listed p) {a : ℕ} (ha : a < 2) : 1 ≤ panelSize p a - p.terms.f.val ∧ panelSize p a - p.terms.f.val ≤ 100 := by
  have := h.panels ha; have := h.sizes; omega
theorem profile_ok (h : Listed p) (c : p.few = false) (at') : (profileOf p at').Ok := by
  obtain ⟨-, c0, c1⟩ := chains_fit (honest h (a := 0) (by omega)) (honest h (a := 1) (by omega))
  have s1 : 0 ≤ MoulinTables.Row.three.smooth₁ := by unfold MoulinTables.Row.smooth₁; positivity
  have s2 : 0 ≤ MoulinTables.Row.three.smooth₂ := by unfold MoulinTables.Row.smooth₂; positivity
  have w0 := wide_enough (by positivity) (honest h (a := 0) (by omega)).1 c0
  have w1 := wide_enough (by positivity) (honest h (a := 1) (by omega)).1 c1
  have r := h.rows
  simp only [FrazilLarge.Row, c, true_implies] at r
  exact ⟨show p.terms.n.val + p.terms.f.val < 2 * p.t.val by omega,
    show p.terms.n.val ≤ 256 ∧ p.terms.f.val + 1 ≤ panelSize p 0 ∧ p.terms.f.val + 1 ≤ panelSize p 1 by omega,
    fun _ => ⟨fun i => card_senders h.seated (by omega) _ i.isLt, fun i => card_senders h.seated (by omega) _ i.isLt⟩,
    ⟨w0.1, w1.1, w0.2, w1.2⟩, MoulinTables.Honest.ranked_injective⟩

end Refine.FrazilLarge.Model
