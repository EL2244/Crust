import MoulinMajority.Proof.KemApart
import MoulinMajority.Proof.KemFailTop
open Common.Hop
noncomputable section
namespace MoulinMajority.KemHyb
open Classical Finset Function Shared.Games Common Shared.Gauss.Tool.Hyb
open Common (Game Nothing Layer)
open scoped ENNReal
variable {G : Setup} {k : Kit G}

theorem apart_le (own : ℕ → Bool) (p : Prog (KemCall G) KemCall.Reply Bool) (s : KemState G) (hs : Apart s) :
    Hop.val (law k true own) (fun b _ => indB b) p s ≤
      Hop.val (law k true own) (fun b s => indB (b && decide ((s.2.map fun y => (y.1, y.2.1)).Nodup))) p s + pot2 k s := by
  induction p generalizing s with
  | ret a =>
    simp only [Shared.Gauss.Tool.Hyb.val_ret]
    rw [decide_eq_true (show (s.2.map fun y => (y.1, y.2.1)).Nodup from hs), Bool.and_true]
    exact le_self_add
  | draw q f ih =>
    simp only [Shared.Gauss.Tool.Hyb.val_draw]
    exact (avg_mono _ fun b => ih b s hs).trans (le_of_eq (by rw [avg_add, Shared.Gauss.Tool.Hyb.avg_const]))
  | ask y f ih =>
    rcases y with h | ⟨h, ct⟩ <;> simp only [Shared.Gauss.Tool.Hyb.val_ask]
    · by_cases c : s.2.length < k.m ∧ k.host h = h
      · simp only [law, if_pos c, Shared.Gauss.Tool.Hyb.avg_map]
        let a : ℝ≥0∞ := ((k.m - (s.2.length + 1) : ℕ) : ℝ≥0∞)
        let C := cols k s
        have hC : col k (s.1 h) ≤ C :=
          Finset.single_le_sum (f := fun h => col k (s.1 h)) (fun _ _ => zero_le) (by simp [c.2])
        have ps : pot2 k s = (a + 1) * phi k s + (a + 1) ^ 2 * C := by
          simp only [pot2, a, C]
          rw [show k.m - s.2.length = (k.m - (s.2.length + 1)) + 1 by omega]
          push_cast; ring
        let ct := fun m : Coins × Coins => (k.K.enc (k.K.gen (s.1 h)).1 m.1).1
        let K := fun m : Coins × Coins => List.ofFn (if own s.2.length = true then (k.K.enc (k.K.gen (s.1 h)).1 m.1).2 else m.2)
        let t := fun m : Coins × Coins => ((s.1, s.2 ++ [(h, ct m, K m)]) : KemState G)
        let Va := fun m : Coins × Coins => Hop.val (law k true own)
          (fun b s => indB (b && decide ((s.2.map fun y => (y.1, y.2.1)).Nodup))) (f (some (ct m, K m))) (t m)
        show avg (unif (Coins × Coins)) (fun m => Hop.val (law k true own) (fun b _ => indB b) (f (some (ct m, K m))) (t m)) ≤
          avg (unif (Coins × Coins)) Va + pot2 k s
        have pt (m : Coins × Coins) : pot2 k (t m) = a * (phi k s + hit k (s.1 h) (ct m)) + a ^ 2 * C := by
          simp only [pot2, t, phi, cols, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
            List.sum_nil, add_zero, List.length_append, List.length_cons, List.length_nil, zero_add, a, C]
        have pw (m : Coins × Coins) : Hop.val (law k true own) (fun b _ => indB b) (f (some (ct m, K m))) (t m) ≤
            Va m + (a * (phi k s + hit k (s.1 h) (ct m)) + a ^ 2 * C) + indB (decide ¬ Apart (t m)) := by
          by_cases g : Apart (t m)
          · exact ((ih _ _ g).trans_eq (by rw [pt])).trans le_self_add
          · simp only [g, not_false_eq_true, decide_true]
            exact (val_le_one _ _ (fun _ _ => ind_le _) _ _).trans (by simp [indB])
        have e1 : avg (unif (Coins × Coins)) (fun m => a * (phi k s + hit k (s.1 h) (ct m)) + a ^ 2 * C) =
            a * (phi k s + col k (s.1 h)) + a ^ 2 * C := by
          have hcol : avg (unif (Coins × Coins)) (fun m => hit k (s.1 h) (ct m)) = col k (s.1 h) :=
            avg_fst (β := Coins) (fun c => hit k (s.1 h) (k.K.enc (k.K.gen (s.1 h)).1 c).1)
          rw [avg_add, Shared.Gauss.Tool.Hyb.avg_const, avg_mul_left', avg_add, Shared.Gauss.Tool.Hyb.avg_const, hcol]
        have e2 : avg (unif (Coins × Coins)) (fun m => indB (decide ¬ Apart (t m))) ≤ phi k s := meet_le hs K
        refine (avg_mono _ pw).trans ?_
        rw [avg_add, avg_add, e1, ps, add_assoc]
        refine add_le_add le_rfl ?_
        calc a * (phi k s + col k (s.1 h)) + a ^ 2 * C + avg (unif (Coins × Coins)) (fun m => indB (decide ¬ Apart (t m)))
            ≤ a * (phi k s + C) + a ^ 2 * C + phi k s := add_le_add (add_le_add (mul_le_mul' le_rfl (add_le_add le_rfl hC)) le_rfl) e2
          _ = (a + 1) * phi k s + (a ^ 2 * C + a * C) := by ring
          _ ≤ (a + 1) * phi k s + (a + 1) ^ 2 * C := by
            refine add_le_add le_rfl ?_
            have : (a + 1) ^ 2 * C = (a ^ 2 * C + a * C) + (a * C + C) := by ring
            rw [this]; exact le_self_add
      · simp only [law, if_neg c, avg_pure]
        exact ih _ _ hs
    · simp only [law, avg_pure]
      exact ih _ _ hs
end MoulinMajority.KemHyb
