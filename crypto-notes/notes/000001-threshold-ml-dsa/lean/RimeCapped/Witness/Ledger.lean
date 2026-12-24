import RimeCapped.Witness.ControlClaims
import RimeCapped.Proof.Counts.Keep
/-! # The ledger is needed, and both ways of keeping counts reach their bound -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row Relation
variable {ρ : Row} {c : Challenge} {I : Places ρ.m}

/-- The first unit vector. -/
def unit : Vec 5 ℝ := Pi.single (finProdFinEquiv (0, 0)) 1
theorem energy_unit : energy unit = 1 := by
  rw [energy, sum_eq_single (finProdFinEquiv (0, 0))] <;> simp +contextual [unit, Pi.single_apply]
theorem scale_unit (c : Challenge) (k : Fin 256) : scale c unit (finProdFinEquiv (0, k)) = c k := by
  simp only [scale, ringMul, Negacyclic.divNat_pair, Negacyclic.modNat_pair]
  rw [sum_eq_single 0] <;> simp +contextual [unit, Pi.single_apply]
set_option maxRecDepth 8000 in
theorem energy_scale_unit (hc : c ∈ Ball) : 49 ≤ energy (scale c unit) := by
  obtain ⟨t, n⟩ := mem_filter.1 hc
  rw [energy_pairs]
  refine le_trans ?_ (single_le_sum (f := fun j => ∑ k, scale c unit (finProdFinEquiv (j, k)) ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ 0))
  have e (k : Fin 256) : scale c unit (finProdFinEquiv (0, k)) ^ 2 = if c k ≠ 0 then 1 else 0 := by
    have := Fintype.mem_piFinset.1 t k
    rw [scale_unit]
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h <;> simp [h]
  simp only [e]
  rw [sum_boole, n]; norm_num

theorem next_mem (h : 1 ≤ ρ.ns) (s : Finset ℕ) (k : ℕ) : k ∈ s ∪ Ico k (k + ρ.ns) := mem_union_right _ (mem_Ico.2 ⟨le_rfl, by omega⟩)
theorem unledgered_run (p : Peak ρ.P c) (h : 1 ≤ ρ.ns) (n : ℕ) (a : n * ρ.K ≤ ρ.Qa) (r : n ≤ ρ.Q) :
    ∃ b : Books ρ, ReflTransGen Unledgered .empty b ∧ b.att = n * ρ.K ∧ b.res = n ∧ b.charged = List.replicate n (I, c) := by
  induction n with
  | zero => exact ⟨.empty, .refl, by simp [Books.empty], rfl, rfl⟩
  | succ n ih =>
    rw [add_one_mul] at a ⊢
    obtain ⟨b, s, e1, e2, e3⟩ := ih (by omega) (by omega)
    refine ⟨((b.opened ρ.ns).drawn ρ.K).answered b.next I c, (s.tail (.open b (by omega))).tail
      (.step (.answer _ _ _ _ ⟨?_, next_mem h _ _⟩ p)), congrArg (· + ρ.K) e1, congrArg (· + 1) e2, congrArg ((I, c) :: ·) e3⟩
    exact e2.trans_lt r
theorem overdrawn : Overdrawn := fun ρ n I c v p L h a r big => by
  obtain ⟨b, s, -, -, e⟩ := unledgered_run (I := I) p h n a r
  refine ⟨b.closed b.slots, s.tail (.step (.close _ _)), e, Finset.sdiff_self _, fun H => ?_⟩
  have := H.1 v
  rw [show (b.closed b.slots).charged = _ from e, show (b.closed b.slots).slots = ∅ from Finset.sdiff_self _, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul] at this
  generalize energy (scale c v) = E at this big
  simp only [card_empty, Nat.cast_zero, add_zero, zero_mul] at this
  rw [← mul_div_assoc, div_le_iff₀ L.1] at this
  exact big.not_ge (by linarith)

section Runs
open Counts
variable {way : Way}
/-- The process has full amounts, equal counts n and sums at zero. -/
def Full (way : Way) (w : Counts.World ρ) (n : ℕ) : Prop :=
  (∀ m, way.amount w.ticks m = m) ∧ way.share w.ticks = 1 ∧ ∃ s l, w.own = some ⟨n, n, s, l, 0, 0⟩
variable (p : Peak ρ.P c) (L : ρ.Ledgered) (u1 : ρ.υ1 = 0) (u2 : ρ.υ2 = 0) (hK : ρ.K = 1) (hn : ρ.ns = 1) (hQ : ρ.Q ≤ ρ.Qa)
include p L u1 u2 hK hn hQ
/-- One session with one response. -/
theorem one_more (I : Places ρ.m) {w : Counts.World ρ} {n : ℕ} (h : Full way w n) (r : n < ρ.Q) :
    ∃ w', ReflTransGen (Counts.Step way) w w' ∧ Full way w' (n + 1) ∧ w'.books.res = w.books.res + 1 := by
  obtain ⟨a, sh, s, l, e⟩ := h
  have room : Own.Room (⟨n, n, s, l, 0, 0⟩ : Own ρ) (way.share w.ticks) :=
    ⟨0, 0, 0, 0, by simp [Books.reserve1, u1], by simp [Books.reserve2, u2], by rw [sh, one_mul]; exact L.2.2.2.2.2.2.2.1,
      by rw [sh, one_mul]; exact L.2.2.2.2.2.2.2.2, fun _ => by simp, fun _ => by simp⟩
  have s1 := Counts.Step.open way w _ e (by rw [a, hK]; exact r.trans_le hQ) room
  have s2 := Counts.Step.answer way _ _ w.books.next I c 0 0 (show World.own { w with
      books := (w.books.opened ρ.ns).drawn ρ.K, own := some ⟨n + ρ.K, n, s ∪ Ico w.books.next (w.books.next + ρ.ns), l, 0, 0⟩ } = _ from rfl)
    (by rw [a]; exact r) (next_mem hn.ge _ _) p ⟨fun _ => by simp [charge1, u1], fun _ => by simp [charge2, u2]⟩
  exact ⟨_, (ReflTransGen.single s1).tail s2, ⟨a, sh, _, _, by rw [hK]⟩, rfl⟩
theorem many (I : Places ρ.m) {w : Counts.World ρ} (h : Full way w 0) (n : ℕ) (r : n ≤ ρ.Q) :
    ∃ w', ReflTransGen (Counts.Step way) w w' ∧ Full way w' n ∧ w'.books.res = w.books.res + n := by
  induction n with
  | zero => exact ⟨w, .refl, h, rfl⟩
  | succ n ih =>
    obtain ⟨w1, s1, f1, e1⟩ := ih (by omega)
    obtain ⟨w2, s2, f2, e2⟩ := one_more p L u1 u2 hK hn hQ I f1 r
    exact ⟨w2, s1.trans s2, f2, by omega⟩
end Runs
theorem waits (way : Counts.Way) (n : ℕ) : ReflTransGen (Counts.Step way) (.start : Counts.World ρ) ⟨.empty, some .zero, n, 0, 0⟩ := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.tail (.wait way _)
/-- A first process can reach full amounts. -/
theorem full_start {way : Counts.Way} (h : way ∈ ({.disk} ∪ {.clock n | n ≥ 1} : Set Counts.Way)) :
    ∃ w : Counts.World ρ, ReflTransGen (Counts.Step way) .start w ∧ Full way w 0 ∧ w.books.res = 0 := by
  rcases h with rfl | ⟨n, hn, rfl⟩
  · exact ⟨_, .refl, ⟨fun _ => rfl, rfl, _, _, rfl⟩, rfl⟩
  · refine ⟨_, (waits _ n).tail (.read n _ n n (by simp) le_rfl le_rfl), ⟨fun m => ?_, ?_, _, _, rfl⟩, rfl⟩
    · simpa [Counts.Way.amount] using Nat.mul_div_cancel m hn
    · simpa [Counts.Way.share] using by omega
theorem reached' : Reached := fun ρ I c p L u1 u2 hK hn h1 hQ way hw => by
  obtain ⟨w0, s0, f0, e0⟩ := full_start (ρ := ρ) hw
  obtain ⟨w1, s1, f1, e1⟩ := many p L u1 u2 hK hn hQ I f0 ρ.Q le_rfl
  obtain ⟨w2, s2, -, e2⟩ := one_more p L u1 u2 hK hn hQ I
    (w := { w1 with books := w1.books.closed w1.books.slots, own := some .zero }) (n := 0) ⟨f1.1, f1.2.1, _, _, rfl⟩ h1
  have lift {w w' : Counts.World ρ} (s : ReflTransGen (Counts.Step way) w w') : ReflTransGen (Reborn way) w w' := by
    induction s with
    | refl => exact .refl
    | tail _ t ih => exact ih.tail (.step t)
  have e : w1.books.res = ρ.Q := by omega
  exact ⟨⟨w1, s0.trans s1, e⟩, w2, ((lift (s0.trans s1)).tail (.zero w1)).trans (lift s2), e2.trans (congrArg (· + 1) e)⟩
end RimeCapped.Wit
