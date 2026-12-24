import Freshet.Proof.Views.Consist
/-! # Two locks: a move in two parts

A move whose game side is a program of the game followed by a tail, and whose reduction runs the same program through
its oracles followed by a tail of its own, has its step when each pair of tails does, from each outcome of the program
(`obl_split`). The program must make no call at a pending pad point of the target. -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- The reduction's tail run from a state: its calls of `G` on its table, of the core on the core's state, of `H` on its
table, with the results in the reduction's state. -/
def runC (a : Rho × Mat) {α : Type} (q : Prog (Call St) Call.Reply α) (TG : GTab St) (cs : Core.State St.S)
    (TH : HTab) : PMF ((α × GTab St) × Core.State St.S × HTab) :=
  (lawWith (ro fun _ : Bytes => unif Out) ((q.serve (tabHost St) TG).serve (Core.step St.S a) cs) TH).map
    fun r => (r.1.1, r.1.2, r.2)

/-- **A move in two parts.** -/
theorem obl_split (a : Rho × Mat) (κ : ℕ) (b : Pair) (x : Move St) (j : J1 St) (hb : ¬ j.2.2) {γ : Type}
    (pre : O St γ) (sufJ : γ → O St (x.Reply × State St))
    (sufC : γ → Prog (Call St) Call.Reply (x.Reply × (State St × Extra St)))
    (hJ : step1Pre St a κ b x j.1 = pre >>= sufJ)
    (hC : redStep St a κ x (eraseK κ j.1, extraOf St a κ b j.1 j.2.1) = pre.via ofPoint >>= sufC)
    (hpre : pre.Calls (protCall {z | TargetPending St κ j.1 j.2.1 z}) 0)
    (hsuf : ∀ y ∈ (lawWith (ro Point.law) pre j.2.1).support, ∀ (F : x.Reply × RAll St → ℝ≥0∞),
      mean (lawWith (ro Point.law) (sufJ y.1) y.2) (fun r =>
          ind (¬ badStep x j.1 j.2.1 r.1.2 r.2) * F (r.1.1, absR St a κ b (r.1.2, r.2, False))) ≤
        mean (runC a (sufC y.1) (splitOut {z | TargetPending St κ j.1 j.2.1 z} y.2).1 (coreOf St a κ b j.1 j.2.1)
          (splitOut {z | TargetPending St κ j.1 j.2.1 z} y.2).2)
          (fun r => F (r.1.1.1, ((((r.1.1.2.1, r.1.1.2.2), r.1.2), r.2.1), r.2.2))))
    (F : x.Reply × RAll St → ℝ≥0∞) :
    mean (hostPre St a κ b x j) (fun r' => ind (¬ r'.2.2.2) * F (r'.1, absR St a κ b r'.2)) ≤
      mean (hostC St a κ x (absR St a κ b j)) F := by
  obtain ⟨s, T, bad⟩ := j
  simp only at hb hJ hC hpre hsuf
  set prot : Set (GIn St) := {z | TargetPending St κ s T z} with hprot
  -- the reduction's side as the program's run under hostP, then the tail
  have hR : mean (hostC St a κ x (absR St a κ b (s, T, bad))) F =
      mean (lawWith hostP pre (gtabOf St κ s T, fun y => T (.h y))) (fun y =>
        mean (runC a (sufC y.1) y.2.1 (coreOf St a κ b s T) y.2.2)
          (fun r => F (r.1.1.1, ((((r.1.1.2.1, r.1.1.2.2), r.1.2), r.2.1), r.2.2)))) := by
    simp only [hostC, under, redCore, redTab, absR, mean_map]
    rw [hC]
    simp only [serve_map, serve_seq, lawWith_map, mean_map]
    rw [mean_lawWith_seq, plumb a pre _ _ _, mean_map]
    simp only [runC, mean_map]
  rw [hR]
  -- the game's side
  have hL : mean (hostPre St a κ b x (s, T, bad)) (fun r' => ind (¬ r'.2.2.2) * F (r'.1, absR St a κ b r'.2)) =
      mean (lawWith (ro Point.law) pre T) (fun y => mean (lawWith (ro Point.law) (sufJ y.1) y.2) (fun r =>
        ind (¬ badStep x s T r.1.2 r.2) * F (r.1.1, absR St a κ b (r.1.2, r.2, False)))) := by
    simp only [hostPre, hJ, mean_map]
    rw [mean_lawWith_seq]
    simp only [hb, false_or]
    rfl
  rw [hL, ← lawWith_hostR_proj prot pre T, mean_map]
  refine le_trans ?_ (plumb_follow prot pre T (fun y => mean (runC a (sufC y.1) y.2.1 (coreOf St a κ b s T) y.2.2)
    (fun r => F (r.1.1.1, ((((r.1.1.2.1, r.1.1.2.2), r.1.2), r.2.1), r.2.2)))))
  refine mean_mono _ fun r hr => ?_
  have hfl : ¬ r.2.2 := fun h => (hostR_noflag prot pre hpre T False r hr).1 h
  have hr' : (r.1, r.2.1) ∈ (lawWith (ro Point.law) pre T).support := by
    rw [← lawWith_hostR_proj prot pre T, PMF.mem_support_map_iff]; exact ⟨r, hr, rfl⟩
  simp only [hfl, not_false_eq_true, ind_pos, one_mul]
  exact hsuf _ hr' F
end Freshet.Views
