import Freshet.Proof.Views.Settle
import Common.Tools.Calls
/-! # Two locks: the step of a move that the reduction answers with the game's own step

For a move whose reduction runs the game's step on its copy of the state, the flagged game and the reduction's run
agree until a call meets a pending pad point of the target, as long as the move keeps the target's records
(`AgreeK`) and a call at such a point raises the flag (`obl_plain`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- A call of `G` at a point set aside. -/
def protCall (prot : Set (GIn St)) (z : Point St) : Bool := decide (∃ w, z = .g w ∧ w ∈ prot)

theorem hostR_noflag (prot : Set (GIn St)) {β : Type} (p : O St β) (hp : p.Calls (protCall prot) 0) (T : PTab St)
    (fl : Prop) : ∀ r ∈ (lawWith (hostR prot) p (T, fl)).support, (r.2.2 ↔ fl) := by
  intro r hr
  obtain ⟨m, -, hm⟩ := lawWith_inv_calls (h := hostR prot) (o := protCall prot) (α := β)
    (Inv := fun m (u : PTab St × Prop) => m = 0 ∧ (u.2 ↔ fl)) (fun z u m hz hu y hy => by
      obtain ⟨rfl, hu⟩ := hu
      have ho : protCall prot z = false := by simpa using hz
      refine ⟨by simp [ho], ?_⟩
      simp only [hostR, PMF.mem_support_map_iff] at hy
      obtain ⟨y', -, rfl⟩ := hy
      have hn : ¬ ∃ w, z = .g w ∧ w ∈ prot := by simpa [protCall] using ho
      simp only [hn, or_false]; exact hu) (Prog.Calls.law hp) ⟨rfl, Iff.rfl⟩ r hr
  exact hm

/-- The reduction's table of `G` is the merged table with the target's pending pads set aside. -/
theorem splitOut_gtab (κ : ℕ) (s : State St) (T : PTab St) :
    splitOut {z | TargetPending St κ s T z} T = (gtabOf St κ s T, fun x => T (.h x)) := rfl

theorem lawWith_hostR_proj (prot : Set (GIn St)) {β : Type} (p : O St β) (T : PTab St) :
    (lawWith (hostR prot) p (T, False)).map (fun r => (r.1, r.2.1)) = lawWith (ro Point.law) p T :=
  lawWith_abs (h := hostR prot) (h' := ro Point.law) Prod.fst (fun z u => hostR_abs prot z u) p (T, False)

/-- **The step of a move whose reduction runs a program of the game through its oracles.** The program `p` is the game's
step with the early reads; the reduction's host runs it under `hostP`; on outcomes that raise no flag the notes stay as
they were. -/
theorem obl_gen (a : Rho × Mat) (κ : ℕ) (b : Pair) (x : Move St) (j : J1 St) (hb : ¬ j.2.2)
    (p : O St (x.Reply × State St)) (hstep : step1Pre St a κ b x j.1 = p)
    (hC : hostC St a κ x (absR St a κ b j) = (lawWith hostP p (gtabOf St κ j.1 j.2.1, fun y => j.2.1 (.h y))).map
      (fun r => (r.1.1, ((((eraseK κ r.1.2, extraOf St a κ b j.1 j.2.1), r.2.1), coreOf St a κ b j.1 j.2.1), r.2.2))))
    (hparts : ∀ r ∈ (lawWith (ro Point.law) p j.2.1).support, ¬ badStep x j.1 j.2.1 r.1.2 r.2 →
      extraOf St a κ b r.1.2 r.2 = extraOf St a κ b j.1 j.2.1 ∧ coreOf St a κ b r.1.2 r.2 = coreOf St a κ b j.1 j.2.1 ∧
        ∀ z, TargetPending St κ r.1.2 r.2 z ↔ TargetPending St κ j.1 j.2.1 z)
    (hflag : ∀ r ∈ (lawWith (hostR {z | TargetPending St κ j.1 j.2.1 z}) p (j.2.1, False)).support,
      r.2.2 → badStep x j.1 j.2.1 r.1.2 r.2.1)
    (F : x.Reply × RAll St → ℝ≥0∞) :
    mean (hostPre St a κ b x j) (fun r' => ind (¬ r'.2.2.2) * F (r'.1, absR St a κ b r'.2)) ≤
      mean (hostC St a κ x (absR St a κ b j)) F := by
  obtain ⟨s, T, bad⟩ := j
  simp only at hb hstep hC hparts hflag
  set prot : Set (GIn St) := {z | TargetPending St κ s T z} with hprot
  rw [hC, mean_map]
  simp only [hostPre, hstep, mean_map]
  rw [← lawWith_hostR_proj prot p T, mean_map]
  refine le_trans ?_ (plumb_follow prot p T
    (fun y => F (y.1.1, ((((eraseK κ y.1.2, extraOf St a κ b s T), y.2.1), coreOf St a κ b s T), y.2.2))))
  refine mean_mono _ fun r hr => ?_
  have hr' : (r.1, r.2.1) ∈ (lawWith (ro Point.law) p T).support := by
    rw [← lawWith_hostR_proj prot p T, PMF.mem_support_map_iff]; exact ⟨r, hr, rfl⟩
  by_cases hbs : badStep x s T r.1.2 r.2.1
  · simp [hbs]
  · have hfl : ¬ r.2.2 := fun h => hbs (hflag r hr h)
    obtain ⟨he, hc, hp⟩ := hparts _ hr' hbs
    simp only [hb, hbs, or_self, not_false_eq_true, ind_pos, one_mul, hfl]
    refine le_of_eq (congrArg _ ?_)
    simp only [absR]
    rw [he, hc]
    congr 3
    refine Prod.ext rfl (funext fun z => ?_)
    simp only [gtabOf, splitOut, hprot]
    by_cases hz : TargetPending St κ s T z <;> simp [hz, hp z]

/-- **The step of a move that the reduction answers with the game's step.** -/
theorem obl_plain (a : Rho × Mat) (κ : ℕ) (b : Pair) (x : Move St) (j : J1 St) (hb : ¬ j.2.2)
    (hS : Settled a κ j.1 j.2.1)
    (hred : redStep St a κ x (eraseK κ j.1, extraOf St a κ b j.1 j.2.1) =
      lift (step St a x (eraseK κ j.1)) (extraOf St a κ b j.1 j.2.1))
    (herase : step St a x (eraseK κ j.1) = (fun r => (r.1, eraseK κ r.2)) <$> step St a x j.1)
    (hstep : step1Pre St a κ b x j.1 = step St a x j.1)
    (hagree : ∀ r ∈ (lawWith (ro Point.law) (step St a x j.1) j.2.1).support, AgreeK κ j.1 r.1.2)
    (hflag : ∀ r ∈ (lawWith (hostR {z | TargetPending St κ j.1 j.2.1 z}) (step St a x j.1) (j.2.1, False)).support,
      r.2.2 → badStep x j.1 j.2.1 r.1.2 r.2.1)
    (F : x.Reply × RAll St → ℝ≥0∞) :
    mean (hostPre St a κ b x j) (fun r' => ind (¬ r'.2.2.2) * F (r'.1, absR St a κ b r'.2)) ≤
      mean (hostC St a κ x (absR St a κ b j)) F := by
  obtain ⟨s, T, bad⟩ := j
  simp only at hb hS hred herase hstep hagree hflag
  set prot : Set (GIn St) := {z | TargetPending St κ s T z} with hprot
  -- the reduction's side
  have hC : hostC St a κ x (absR St a κ b (s, T, bad)) = (lawWith hostP (step St a x s) (gtabOf St κ s T, fun y => T (.h y))).map
      (fun r => (r.1.1, ((((eraseK κ r.1.2, extraOf St a κ b s T), r.2.1), coreOf St a κ b s T), r.2.2))) := by
    rw [hostC_lift St a κ x _ hred]
    simp only [absR]
    rw [herase, lawWith_map, PMF.map_comp]; rfl
  rw [hC, mean_map]
  -- the game's side
  simp only [hostPre, hstep, mean_map]
  rw [← lawWith_hostR_proj prot (step St a x s) T, mean_map]
  refine le_trans ?_ (plumb_follow prot (step St a x s) T
    (fun y => F (y.1.1, ((((eraseK κ y.1.2, extraOf St a κ b s T), y.2.1), coreOf St a κ b s T), y.2.2))))
  refine mean_mono _ fun r hr => ?_
  have hr' : (r.1, r.2.1) ∈ (lawWith (ro Point.law) (step St a x s) T).support := by
    rw [← lawWith_hostR_proj prot (step St a x s) T, PMF.mem_support_map_iff]; exact ⟨r, hr, rfl⟩
  have hA := hagree _ hr'
  have hE := ro_extends Point.law (step St a x s) T _ hr'
  by_cases hbs : badStep x s T r.1.2 r.2.1
  · simp [hbs]
  · have hfl : ¬ r.2.2 := fun h => hbs (hflag r hr h)
    simp only [hb, hbs, or_self, not_false_eq_true, ind_pos, one_mul, hfl]
    obtain ⟨he, hc, hp⟩ := absParts_stable a κ b hS hE
    obtain ⟨he', hc', hg'⟩ := absParts_congr a b hA r.2.1
    refine le_of_eq (congrArg _ ?_)
    simp only [absR, ← he', ← hc', he, hc]
    congr 3
    refine Prod.ext rfl (funext fun z => ?_)
    simp only [gtabOf, splitOut, hprot]
    have h1 : TargetPending St κ r.1.2 r.2.1 z ↔ TargetPending St κ s T z := (targetPending_congr hA r.2.1 z).symm.trans (hp z)
    by_cases hz : TargetPending St κ s T z <;> simp [hz, h1]
end Freshet.Views
