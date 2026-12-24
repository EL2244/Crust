import Common.Hops.Proof.On
import Graupel.Flat.Proof.Floods.Value
import Graupel.Proof.UpTool
/-! # Flat Graupel: smudging over a whole run -/
noncomputable section
namespace Graupel.Flat.Floods
open Classical Finset Function Common Real
open Common.Hop
open Graupel.Proof.Hops.Tool
open scoped ENNReal
variable {Z σ : Type} {V : Z → Type}

/-- The box as a host over the host g of the other calls. -/
def box (g : (z : Z) → σ → PMF (V z × σ)) (law : (x : Flood) → PMF x.Value) :
    (x : Z ⊕ Flood) → σ × (Masked → ℕ) → PMF (FloodReply V x × σ × (Masked → ℕ))
  | .inl z, s => (g z s.1).map fun r => (r.1, r.2, s.2)
  | .inr x, s => if x.Fits ∧ s.2 x.m < 2 ^ 60 then (law x).map fun v => (some v, s.1, update s.2 x.m (s.2 x.m + 1))
      else .pure (none, s)
theorem floods_val (ν : (z : Z) → PMF (V z)) (law : (x : Flood) → PMF x.Value) (B) :
    ENNReal.ofReal ((floods ν law).chance B) =
      Hop.val (box (Hyb.tab ν) law) (fun b _ => indB b) (B ()) (fun _ => none, 0) := by
  rw [floods, Hyb.chance_on fixes, ENNReal.ofReal_toReal ((Hyb.val_le_one _ _ (fun _ _ => Hyb.ind_le _) _ _).trans_lt
    ENNReal.one_lt_top).ne, play, Hyb.val_bind, Hyb.val_pure, Hyb.val_bind]
  simp only [Hyb.val_pure]
  refine Hyb.val_project (fun s t => (t, s)) (fun x s t G => ?_) (fun b _ => indB b) (B ()) 0 fun _ => none
  rcases x with z | x
  · rw [Hyb.val_map, Proof.Up.val_call]; exact (Hyb.avg_map ..).symm
  · simp only [box]
    split_ifs
    · rw [Hyb.val_map, Hyb.val_sample]; exact (Hyb.avg_map ..).symm
    · rw [Hyb.val_pure]; exact (avg_pure ..).symm
def charge (n : Masked → ℕ) : ℝ :=
  n .w * cost .w + n .key * cost .key + n .value * cost .value + n .lock * cost .lock + n .response * cost .response
theorem charge_update (n : Masked → ℕ) (m : Masked) : charge (update n m (n m + 1)) = charge n + cost m := by
  cases m <;> simp [charge] <;> ring
theorem charge_le {n : Masked → ℕ} (h : ∀ m, n m ≤ 2 ^ 60) : charge n ≤ 0.0044 := by
  have l (m : Masked) : n m * cost m ≤ (2 : ℝ) ^ 60 * cost m :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h m) (cost_nonneg m)
  have := l .w; have := l .key; have := l .value; have := l .lock; have := l .response; have := total
  unfold charge; linarith
theorem box_le {α : Type} {bits : ℕ} (hb : 10 ≤ bits) (g : (z : Z) → σ → PMF (V z × σ)) (p : Prog (Z ⊕ Flood) (FloodReply V) α)
    (fin : α → σ × (Masked → ℕ) → ℝ≥0∞) (le : ∀ b t, fin b t ≤ 1) (s : σ) : Hop.val (box g Flood.real) fin p (s, 0) ≤
      (.ofReal (exp 0.0044) * Hop.val (box g (Flood.ideal · bits)) fin p (s, 0)) ^ (1 - 1 / 4096 : ℝ) := by
  have a1 : (1 : ℝ) < 4096 := by norm_num
  refine Proof.Flood.chain _ _ _ _ _ _ 4096 _ (fun x t => match x with
      | .inl _ => 0
      | .inr x => if x.Fits ∧ t.2 x.m < 2 ^ 60 then cost x.m else 0)
    (fun t => charge t.2) (fun t => ∀ m, t.2 m ≤ 2 ^ 60) fin p (s, 0) a1 ?_ ?_
    (fun t i => (sub_le_self _ (by simp [charge])).trans (charge_le i)) le fun _ => Nat.zero_le _
  · rintro (x | x) t -
    · exact Proof.Flood.Div.self a1 _
    · simp only [box]; split_ifs with c
      · exact (ask_div hb x c.1).map a1 _
      · exact Proof.Flood.Div.self a1 _
  · rintro (x | x) t i r hr
    · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ⟨i, by simp⟩
    · simp only [box] at hr ⊢; split_ifs at hr ⊢ with c
      · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        refine ⟨fun k => ?_, (charge_update _ _).ge⟩
        by_cases e : k = x.m
        · subst e; show update t.2 x.m (t.2 x.m + 1) x.m ≤ _; rw [update_self]; exact c.2
        · show update t.2 x.m (t.2 x.m + 1) k ≤ _; rw [update_of_ne e]; exact i k
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        exact ⟨i, by simp⟩
theorem holds : Floods := fun Z V ν bits B hb => by
  have := box_le hb (Hyb.tab ν) (B ()) (fun b _ => indB b) (fun _ _ => Hyb.ind_le _) fun _ => none
  have p := Hop.chance_nonneg (floods ν (Flood.ideal · bits)) B
  have x : exp 0.0044 ≤ 1.0045 := by
    have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := 0.0044) (by rw [abs_of_pos] <;> norm_num))).2
    linarith
  rw [← floods_val, ← floods_val, ← ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_rpow_of_nonneg
    (mul_nonneg (exp_pos _).le p) (by norm_num), show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num] at this
  exact ((ENNReal.ofReal_le_ofReal_iff (rpow_nonneg (mul_nonneg (exp_pos _).le p) _)).1 this).trans
    (rpow_le_rpow (mul_nonneg (exp_pos _).le p) (mul_le_mul_of_nonneg_right x p) (by norm_num))
end Graupel.Flat.Floods
