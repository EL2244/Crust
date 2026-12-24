import Common.Hops.Proof.HiddenRelay
import Rime.Estimates.Repair.Proof.ToolManyLate
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.ManyPf
open Classical Function Shared.Games Common
open Common.Hop.Key (lv avg_mono avg_const avg_sum avg_name ind_le)
open scoped ENNReal
variable {N P H X : Type} {Y : X → Type} (places : X → List P) (pos : H → P)

theorem sum_places (L : List P) (c : P → ℕ) : ∑ k ∈ Finset.range L.length, L[k]?.elim 0 c = (L.map c).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.elim_some, ih, List.map_cons, List.sum_cons]
    omega
theorem card_at [Fintype H] (L : List P) (k : ℕ) : (Finset.univ.filter fun h => L[k]? = some (pos h)).card =
    L[k]?.elim 0 fun p => (Finset.univ.filter (pos · = p)).card := by
  cases L[k]? with
  | none => simp
  | some p => simp only [Option.elim_some, Option.some.injEq]; rw [Finset.filter_congr (fun h _ => eq_comm)]
variable [Fintype N] [Nonempty N] [Fintype H] (ν : (x : X) → PMF (Y x))
theorem hidden (b : ℕ) (few : ∀ x, ((places x).map fun p => (Finset.univ.filter (pos · = p)).card).sum ≤ b) :
    Hide.Hidden (host (N := N) (Y := Y) places pos ν) (b / Fintype.card N) := fun Pl => by
  let out (o : Option (X × List N)) (s : (H → N) × List (H × N)) : Bool :=
    o.any fun p => decide (∃ k n, p.2[k]? = some n ∧ Waits places pos s.1 s.2 p.1 k n)
  have e : (fun (o : Option (X × List N)) s => o.elim (pure false) ((host places pos ν).hit s)) =
      fun o s => .ret (out o s) := by
    funext o s; cases o <;> rfl
  unfold Hide.names
  rw [e, chance_eq, late_eq places pos ν _ ?_ Pl [] _ (fun f => f) fun _ _ _ => rfl]
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((avg_mono _ fun r => ?_).trans_eq (Key.avg_const _ _))
    rcases r with ⟨_ | p, l⟩
    · simp [out, indB, Key.avg_const]
    · let F (f : H → N) (k : ℕ) : ℝ≥0∞ := ∑ h ∈ Finset.univ.filter (fun h => (places p.1)[k]? = some (pos h)),
        indB (decide (p.2[k]? = some (f h)))
      have hN : ∑ k ∈ Finset.range (places p.1).length,
          (Finset.univ.filter (fun h => (places p.1)[k]? = some (pos h))).card ≤ b :=
        (Finset.sum_congr rfl fun k _ => card_at pos (places p.1) k).trans_le ((sum_places _ _).trans_le (few p.1))
      calc _ ≤ avg (unif (H → N)) fun f => ∑ k ∈ Finset.range (places p.1).length, F f k := by
            refine avg_mono _ fun f => ?_
            by_cases w : ∃ k n, p.2[k]? = some n ∧ Waits places pos f l p.1 k n
            · obtain ⟨k, n, e1, h, -, e2, hp⟩ := w
              have hk : k < (places p.1).length := by
                by_contra c; rw [List.getElem?_eq_none (not_lt.1 c)] at hp; cases hp
              refine le_trans ?_ (Finset.single_le_sum (f := F f) (fun _ _ => zero_le) (Finset.mem_range.2 hk))
              refine le_trans ?_ (Finset.single_le_sum (f := fun h => indB (decide (p.2[k]? = some (f h))))
                (fun _ _ => zero_le) (Finset.mem_filter.2 ⟨Finset.mem_univ h, hp⟩))
              rw [show indB (decide (p.2[k]? = some (f h))) = 1 by simp [indB, e1, e2]]; exact ind_le _
            · simp [out, indB, w]
        _ ≤ ∑ k ∈ Finset.range (places p.1).length,
              ((Finset.univ.filter (fun h => (places p.1)[k]? = some (pos h))).card : ℝ≥0∞) *
                (Fintype.card N : ℝ≥0∞)⁻¹ := by
            rw [avg_sum]
            refine Finset.sum_le_sum fun k _ => ?_
            rw [avg_sum, ← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_le_sum fun h _ => ?_
            cases e : p.2[k]? with
            | none => simp [indB, Key.avg_const]
            | some n =>
              have t : ∀ f : H → N, decide (some n = some (f h)) = decide (f h = n) := fun f => by simp [eq_comm]
              simp only [t]; exact (avg_name h n).le
        _ ≤ _ := by
            rw [← Finset.sum_mul, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
              ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]
            exact mul_le_mul' (by exact_mod_cast hN) le_rfl
  · intro a f f' l u
    have : ∀ x k n, Waits places pos f l x k n ↔ Waits places pos f' l x k n := fun x k n =>
      exists_congr fun h => and_congr_right fun m => by rw [u h m]
    simp only [out, this]
end Rime.Estimates.Repair.ManyPf
