import RimeCapped.Statement.Counts
import RimeCapped.Proof.Books
/-! # The ledger under the steps, with room for any number of slots -/
noncomputable section
namespace RimeCapped
open Classical Finset Function Common Row
variable {ρ : Row} {b : Books ρ} {n k ℓ : ℕ} {c : Challenge} {l l' : List (Places ρ.m × Challenge)}

theorem charge1_cons (I : Places ρ.m) (c l) (v : Vec 5 ℝ) :
    charge1 ((I, c) :: l) v = ρ.υ1 ^ 2 * energy (scale c v) / ρ.V1 + charge1 l v := List.sum_cons
theorem charge2_cons (I : Places ρ.m) (c l) (v : Vec 6 ℝ) :
    charge2 ((I, c) :: l) v = ρ.υ2 ^ 2 * ∑ p, scale c v p ^ 2 / var I p + charge2 l v := List.sum_cons
theorem charge1_append (l l' : List (Places ρ.m × Challenge)) (v) : charge1 (l ++ l') v = charge1 l v + charge1 l' v := by
  simp [charge1]
theorem charge2_append (l l' : List (Places ρ.m × Challenge)) (v) : charge2 (l ++ l') v = charge2 l v + charge2 l' v := by
  simp [charge2]
theorem Books.holds_iff_charge : b.Holds n ↔
    (∀ v, charge1 b.charged v + (#b.slots + n) * Books.reserve1 ρ * energy v ≤ ρ.pool1 * energy v) ∧
    ∀ v, charge2 b.charged v + (#b.slots + n) * Books.reserve2 ρ * energy v ≤ ρ.pool2 * energy v := Iff.rfl

namespace Row.Ledgered
variable (L : ρ.Ledgered)
include L
theorem le_var (I : Places ρ.m) (p : Place) : ρ.VB ≤ var I p := by
  unfold var; split_ifs; exacts [le_rfl, L.2.2.1]
theorem reserve1_nonneg : 0 ≤ Books.reserve1 ρ := by
  obtain ⟨a, -, -, e, -, -, p, -⟩ := L; unfold Books.reserve1; positivity
theorem reserve2_nonneg : 0 ≤ Books.reserve2 ρ := by
  obtain ⟨-, a, -, e, -, -, p, -⟩ := L; unfold Books.reserve2; positivity
theorem charge1_nonneg (l : List (Places ρ.m × Challenge)) (v) : 0 ≤ charge1 l v :=
  List.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact div_nonneg (mul_nonneg (sq_nonneg _) (energy_nonneg _)) L.1.le
theorem charge2_nonneg (l : List (Places ρ.m × Challenge)) (v) : 0 ≤ charge2 l v :=
  List.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun p _ => div_nonneg (sq_nonneg _) (L.2.1.le.trans (L.le_var _ p)))
theorem charge1_suffix (h : l <:+ l') (v) : charge1 l v ≤ charge1 l' v := by
  obtain ⟨t, rfl⟩ := h; rw [charge1_append]; linarith [L.charge1_nonneg t v]
theorem charge2_suffix (h : l <:+ l') (v) : charge2 l v ≤ charge2 l' v := by
  obtain ⟨t, rfl⟩ := h; rw [charge2_append]; linarith [L.charge2_nonneg t v]
omit L in
theorem one_le {υ η V P x E : ℝ} (hV : 0 < V) (h0 : 0 ≤ η) (h1 : η ≤ 1) (hz : η = 0 → υ = 0) (hP : 0 ≤ P) (hE : 0 ≤ E) (hx : x ≤ P * E / V) :
    υ ^ 2 * x ≤ υ ^ 2 * P / (η * V) * E := by
  rcases h0.eq_or_lt with e | e
  · simp [hz e.symm]
  · rw [mul_div_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hx.trans ?_) (sq_nonneg _)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
/-- A response uses no more than the reserve of its slot. -/
theorem charge1_le (h : Peak ρ.P c) (v : Vec 5 ℝ) : ρ.υ1 ^ 2 * energy (scale c v) / ρ.V1 ≤ Books.reserve1 ρ * energy v := by
  obtain ⟨a, -, -, e, e', z, p, -⟩ := L
  rw [mul_div_assoc]
  exact one_le a e e' (fun h => (z h).1) p (energy_nonneg v) (div_le_div_of_nonneg_right (h.lift v) a.le)
theorem charge2_le (h : Peak ρ.P c) (I : Places ρ.m) (v : Vec 6 ℝ) :
    ρ.υ2 ^ 2 * ∑ p, scale c v p ^ 2 / var I p ≤ Books.reserve2 ρ * energy v := by
  have hv := L.le_var I
  obtain ⟨-, a, -, e, e', z, p, -⟩ := L
  refine one_le a e e' (fun h => (z h).2) p (energy_nonneg v) (le_trans ?_ (div_le_div_of_nonneg_right (h.lift v) a.le))
  rw [energy, sum_div]
  exact sum_le_sum fun p _ => div_le_div_of_nonneg_left (sq_nonneg _) a (hv p)
end Row.Ledgered

namespace Books
variable (L : ρ.Ledgered)
include L
/-- The same charges with no more slots in all. -/
theorem Holds.of_card {b' : Books ρ} {n' : ℕ} (h : b.Holds n) (e : b'.charged = b.charged) (s : #b'.slots + n' ≤ #b.slots + n) :
    b'.Holds n' := by
  have s : (#b'.slots + n' : ℝ) ≤ #b.slots + n := by exact_mod_cast s
  rw [holds_iff_charge] at h ⊢
  rw [e]
  refine ⟨fun v => le_trans ?_ (h.1 v), fun v => le_trans ?_ (h.2 v)⟩
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s L.reserve1_nonneg) (energy_nonneg v))
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s L.reserve2_nonneg) (energy_nonneg v))
theorem Holds.fewer (h : b.Holds n) (s : k ≤ n) : b.Holds k := h.of_card L rfl (by omega)
theorem Holds.close (h : b.Holds n) (s : Finset ℕ) : (b.closed s).Holds n :=
  h.of_card L rfl (Nat.add_le_add_right (card_le_card sdiff_subset) n)
theorem Holds.open (h : b.Holds (k + n)) : (b.opened k).Holds n := h.of_card L rfl <| by
  have := card_union_le b.slots (Ico b.next (b.next + k))
  rw [Nat.card_Ico] at this
  show #(b.slots ∪ Ico b.next (b.next + k)) + n ≤ _
  omega
theorem Holds.answer (h : b.Holds n) (hℓ : ℓ ∈ b.slots) (I : Places ρ.m) (hc : Peak ρ.P c) : (b.answered ℓ I c).Holds n := by
  have s : (#(b.answered ℓ I c).slots : ℝ) = #b.slots - 1 := by rw [← card_answered hℓ I c]; simp
  rw [holds_iff_charge] at h ⊢
  rw [s]
  refine ⟨fun v => le_trans ?_ (h.1 v), fun v => le_trans ?_ (h.2 v)⟩
  · have := L.charge1_le hc v
    rw [show (b.answered ℓ I c).charged = (I, c) :: b.charged from rfl, charge1_cons]; linarith
  · have := L.charge2_le hc I v
    rw [show (b.answered ℓ I c).charged = (I, c) :: b.charged from rfl, charge2_cons]; linarith
theorem empty_holds : (empty : Books ρ).Holds 0 := by
  obtain ⟨-, -, -, -, -, -, -, a, a'⟩ := L
  exact ⟨fun v => le_of_eq_of_le (by simp [empty]) (mul_nonneg a (energy_nonneg v)),
    fun v => le_of_eq_of_le (by simp [empty]) (mul_nonneg a' (energy_nonneg v))⟩
/-- Each step keeps the premise on counts. -/
theorem Within.step {b' : Books ρ} (h : b.Within) (s : Step b b') : b'.Within := by
  cases s with
  | «open» a r => exact ⟨a, h.2.1, (Holds.open L (k := ρ.ns) (n := 0) r).drawn _⟩
  | answer ℓ I c a p => exact ⟨h.1, a.1, h.2.2.answer L a.2 I p⟩
  | close s => exact ⟨h.1, h.2.1, h.2.2.close L s⟩
theorem within_of_reach (h : Relation.ReflTransGen Step empty b) : b.Within := by
  induction h with
  | refl => exact ⟨Nat.zero_le _, Nat.zero_le _, empty_holds L⟩
  | tail _ s ih => exact ih.step L s
end Books
theorem Fit.ledgered {κ : Choice} (F : Fit ρ κ) : ρ.Ledgered := by
  obtain ⟨-, -, e, z, p, a, a'⟩ := F.shares
  obtain ⟨v, w, u⟩ := F.variances
  exact ⟨v, w, u.le, e, F.eta_lt_one.le, z, p.le, a, a'⟩
end RimeCapped
