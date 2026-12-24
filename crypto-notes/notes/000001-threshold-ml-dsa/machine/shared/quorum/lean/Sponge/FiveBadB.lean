import Sponge.ShortBadB
import Sponge.FiveGraph
import Sponge.FiveBlocks
/-! The potential, and one new value of the oracle on blocks. -/
namespace Threshold.Sponge.Five
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)

attribute [local irreducible] front mid wide inner
def _root_.Threshold.Sponge.Sim.labels5 (s : Sim) : List XQ := s.nodes.filterMap (parse ·.2)
def _root_.Threshold.Sponge.Sim.fronts5 (s : Sim) : List Bytes := (s.nodes.filter (is128 ·.2)).map (front 168 ·.1)
/-- The states whose first 168 bytes are those of no node of SHAKE128. -/
noncomputable def _root_.Threshold.Sponge.Sim.free5 (s : Sim) : Rat := lsum s.states fun x => if front 168 x ∈ s.fronts5 then 0 else 1
/-- The nodes of the other kind that agree with v in bytes 136 to 167. -/
noncomputable def _root_.Threshold.Sponge.Sim.twins5 (s : Sim) (v : St) : Rat := lsum s.nodes fun n => if is128 n.2 = false ∧ mid v = mid n.1 then 1 else 0
noncomputable def _root_.Threshold.Sponge.Sim.waits5 (s : Sim) (τ : Tab) : Rat := lsum τ fun e => if e.1 ∈ s.labels5 then 0 else s.twins5 e.2
noncomputable def pot (N : Nat) (s : Sim) (τ : Tab) (n : Nat) : Rat :=
  (3 * n + s.free5 + s.waits5 τ) * e32 + (n * (n + 1 + 2 * s.pairs.length) + 2 * N * n) * (e32 * e32) + (2 * N - τ.length) * newCost N

theorem twins_nonneg (s : Sim) (v : St) : 0 ≤ s.twins5 v := lsum_nonneg fun _ _ => bit_nonneg _
theorem waits_nonneg (s : Sim) (τ : Tab) : 0 ≤ s.waits5 τ := lsum_nonneg fun e _ => by split; exact Rat.le_refl; exact twins_nonneg s _
theorem free_nonneg (s : Sim) : 0 ≤ s.free5 := lsum_nonneg fun _ _ => bit_nonneg' _
theorem pot_nonneg {N : Nat} (s : Sim) {τ : Tab} (h : τ.length ≤ 2 * N) (n : Nat) : 0 ≤ pot N s τ n := by
  have a := cast_le h
  have := free_nonneg s
  have := waits_nonneg s τ
  have n0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have N0 : (0 : Rat) ≤ N := Rat.natCast_nonneg
  have l0 : (0 : Rat) ≤ s.pairs.length := Rat.natCast_nonneg
  rw [two_cast] at a
  exact Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg (by grind) e32_nonneg) (Rat.mul_nonneg
    (Rat.add_nonneg (Rat.mul_nonneg n0 (by grind)) (Rat.mul_nonneg (by grind) n0)) (Rat.mul_nonneg e32_nonneg e32_nonneg)))
    (Rat.mul_nonneg (by grind) (newCost_nonneg N))

theorem twins_e (s : Sim) : (unifT St).E s.twins5 ≤ s.nodes.length * e32 := by
  unfold Sim.twins5
  rw [E_lsum]
  refine lsum_le_length _ fun n _ => Rat.le_trans (E_mono _ fun u => ?_) (mid_e (mid n.1))
  split
  · rename_i k; rw [if_pos k.2]
  · exact bit_nonneg _
/-- One query to the oracle on blocks keeps the potential, in the mean. -/
theorem sample {N n : Nat} {s : Sim} {τ : Tab} (hτ : Apart τ) (hs : s.nodes.length ≤ N + 2) (x : XQ)
    (hx : x ∉ τ.map (·.1) → τ.length < 2 * N) {F : St × Tab → Rat} (h1 : ∀ r, F r ≤ 1)
    (hF : ∀ v τ', Grown τ x v τ' → F (v, τ') ≤ pot N s τ' n) : (lazy (MM.univ St) τ x).E F ≤ pot N s τ n := by
  cases e : look τ x with
  | some v => rw [E_lazy_some e]; exact hF v τ ⟨hτ, look_mem e, fun _ h => h, fun _ h => .inl h⟩
  | none =>
    have nk := look_none e
    have hl := hx nk
    rw [E_lazy_none e]
    have a : ∀ v, F (v, (x, v) :: τ) ≤ (if front 168 v ∈ τ.map (front 168 ·.2) then 1 else 0) + pot N s ((x, v) :: τ) n := fun v => by
      split
      · have := pot_nonneg (N := N) s (τ := (x, v) :: τ) hl n
        have := h1 (v, (x, v) :: τ)
        grind
      · rename_i k
        rw [Rat.zero_add]
        exact hF v _ ⟨⟨List.nodup_cons.2 ⟨nk, hτ.keys⟩, List.nodup_cons.2 ⟨k, hτ.vals⟩⟩, List.mem_cons_self, fun _ => List.mem_cons_of_mem _,
          fun _ h => (List.mem_cons.1 h).elim (fun z => .inr (z ▸ rfl)) .inl⟩
    have b : (unifT St).E (fun v => if front 168 v ∈ τ.map (front 168 ·.2) then 1 else 0) ≤ 2 * N * e168 := by
      refine Rat.le_trans (union_le _ τ _ (fun e v => front 168 v = front 168 e.2) (fun _ => e168) (fun v h => ?_) fun e _ => front_e e.2) ?_
      · obtain ⟨e, he, k⟩ := List.mem_map.1 h; exact ⟨e, he, k.symm⟩
      · rw [lsum_const, ← two_cast]; exact Rat.mul_le_mul_of_nonneg_right (cast_le (by omega)) e168_nonneg
    have c : (unifT St).E s.twins5 ≤ (N + 2) * e32 := Rat.le_trans (twins_e s)
      (Rat.mul_le_mul_of_nonneg_right (by have := cast_le hs; rwa [Rat.natCast_add] at this) e32_nonneg)
    have w : ∀ v, s.waits5 ((x, v) :: τ) ≤ s.waits5 τ + s.twins5 v := fun v => by
      have := twins_nonneg s v
      unfold Sim.waits5
      rw [lsum_cons]
      split <;> grind
    have w' : (unifT St).E (fun v => s.waits5 ((x, v) :: τ)) ≤ s.waits5 τ + (unifT St).E s.twins5 := by
      refine Rat.le_trans (E_mono _ w) ?_
      rw [E_add]
      exact Rat.add_le_add_right.2 (E_le_const _ (waits_nonneg s τ) fun _ _ => Rat.le_refl)
    have m : (unifT St).mass = 1 := mass_unif E2E.PF.univ_ne
    have p : (unifT St).E (fun v => pot N s ((x, v) :: τ) n) = (3 * n + s.free5 + (unifT St).E fun v => s.waits5 ((x, v) :: τ)) * e32 +
        (n * (n + 1 + 2 * s.pairs.length) + 2 * N * n) * (e32 * e32) + (2 * N - (τ.length + 1)) * newCost N := by
      simp only [pot, E_add, E_mul_right, E_const, m, Rat.one_mul, List.length_cons, Rat.natCast_add]; rfl
    refine Rat.le_trans (E_mono (unifT St) a) ?_
    rw [E_add, p]
    exact num_new e32_nonneg w' c b rfl
end Threshold.Sponge.Five
