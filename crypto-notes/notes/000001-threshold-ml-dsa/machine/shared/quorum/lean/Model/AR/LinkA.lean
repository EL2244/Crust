import Model.AR.FaceX
import Model.AR.FrC
/-! Lazy runs with adaptive corruption. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist Prog E2E.AD E2E.AR.Fr
attribute [local irreducible] unifT

noncomputable def stLA : Step LSt NQ EA := fun s q => match q with
  | .init R _ => (stepL s (.init R)).map fun r => (.out r.1, r.2)
  | .act x => (stepL s (.act x)).map fun r => (.out r.1, r.2)
  | .corruption i => (expoL i s).map fun r => (.opened r.1, r.2)
noncomputable def engLA : Sys NQ EA := ⟨LSt, .pure none, stLA⟩

namespace Lk
theorem mix_at {F : Type} [Field F] (C lk : Id → Bool) (alt : Id → Alt) (j : Id) (t t' : Ix → F) (kn l a b n)
    (h : ∀ k m, t (k, l, a, b, m) = t' (k, l, a, b, m)) : mix C lk alt j t kn l a b n = mix C lk alt j t' kn l a b n := by
  unfold mix rdS; simp only [h]
variable (p : Pin) (i : Id) (a d : Om)
theorem add_s {y : Kx × Lab × Id × Id} (h : y.2.2.1 = i ∨ y.2.2.2 = i) : (p.add i).s y = true := by simp [Pin.add, h]
theorem slice_local (C : Id → Bool) : slice C i ((p.add i).merge a d) = slice C i a := by
  have k : ∀ x : Ix, touches C i x = true → (p.add i).s (x.1, x.2.1, x.2.2.1, x.2.2.2.1) = true := fun x h => add_s p i (by
    simp only [touches, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h; exact h.imp (·.1) (·.1))
  refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (funext fun x => ?_)) <;> simp only [slice, Pin.merge] <;> split
  · rw [if_pos (k x ‹_›)]
  · rfl
  · rw [if_pos (k x ‹_›)]
  · rfl
  · rename_i e; rw [if_pos (by simp [Pin.add, e])]
  · rfl
theorem freeze_local (C : Id → Bool) (j : Id) : freeze C ((p.add i).merge a d) i j = freeze C a i j := by
  funext J
  unfold freeze; congr 2 <;> funext l u v n <;> split
  · exact mix_at _ _ _ _ _ _ _ _ _ _ _ fun k m => if_pos (add_s p i ‹_›)
  · rfl
  · exact mix_at _ _ _ _ _ _ _ _ _ _ _ fun k m => if_pos (add_s p i ‹_›)
  · rfl
theorem corruption_local (R : Par) (t : RunSt) : shows R i ((p.add i).merge a d) = shows R i a ∧
    release R.C ((p.add i).merge a d) t i = release R.C a t i :=
  ⟨by unfold shows; rw [slice_local], by unfold release; simp only [freeze_local]⟩

theorem stA_init (s : ESt) (R N) (G : EA × ESt → Rat) : (stA s (.init R N)).E G = (stepE s (.init R)).E fun r => G (.out r.1, r.2) := by
  match s with
  | none =>
    have e2 : stepE none (.init R) = if R.Ok then (unifT Om).map fun ω => (.quiet, some (R, ω, .init)) else .zero := rfl
    rw [e2, stA]; split <;> simp only [E_map, E_zero_dist]
  | some (R', ω, t) => exact (E_zero_dist _).trans (E_zero_dist _).symm
theorem stA_act (s : ESt) (x) (G : EA × ESt → Rat) : (stA s (.act x)).E G = (stepE s (.act x)).E fun r => G (.out r.1, r.2) := by
  match s with
  | none => exact (E_zero_dist _).trans (E_zero_dist _).symm
  | some (R', ω, t) =>
    have e2 : stepE (some (R', ω, t)) (.act x) = .pure ((R'.step ω t x).1, some (R', ω, (R'.step ω t x).2)) := rfl
    rw [e2, E_pure]; exact E_pure _ _
theorem kstepA (s : LSt) (q : NQ) (G : EA × ESt → Rat) :
    (stLA s q).E (fun r => (cmpL r.2).E fun s' => G (r.1, s')) = (cmpL s).E fun s' => (stA s' q).E G := by
  cases q with
  | init R N => simp only [stLA, E_map, stA_init]; exact kstep s (.init R) fun r => G (.out r.1, r.2)
  | act x => simp only [stLA, E_map, stA_act]; exact kstep s (.act x) fun r => G (.out r.1, r.2)
  | corruption i =>
    match s with
    | none => simp only [stLA, expoL, cmpL, E_map, E_pure, E_zero_dist]; exact (E_zero_dist _).symm
    | some (R, ω, p, t) =>
      have e2 : ∀ ω, stA (some (R, ω, t)) (.corruption i) = .pure (.opened (shows R i ω), some (R.addC i, ω, release R.C ω t i)) := fun _ => rfl
      simp only [stLA, expoL, cmpL, E_map, e2, E_pure]
      rw [merge_resample (p.add i) fun c => G (.opened (shows R i (p.merge ω c)), some (R.addC i, p.merge ω c, release R.C (p.merge ω c) t i))]
      refine E_congr _ fun c => E_congr _ fun d => ?_
      rw [merge_sub (q := p.add i) (fun y h => by simp [Pin.add, h]) fun y h => by simp [Pin.add, h],
        (corruption_local p i _ d R t).1, (corruption_local p i _ d R t).2]
theorem ksimA : KSim engLA engA cmpL := ⟨cmp_mass, cmp_init, kstepA⟩
end Lk

theorem engLA_close : SysClose 0 engLA engA := fun _ T => Close.of_eqv (Lk.ksimA.out T)
theorem lowA_close (n : Nat) : SysClose 0 (AL.lowA engLA n) (AL.lowA engA n) := by
  have := SysClose.par (PG.sysClose_refl (oracleH EA)) (PG.sysClose_ansR (engLA_close.vec n))
  rwa [Rat.zero_add, Rat.mul_zero] at this

end E2E.AR
