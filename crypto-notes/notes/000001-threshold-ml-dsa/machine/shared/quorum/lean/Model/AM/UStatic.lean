import Model.AM.Guard
import Model.PE.SoundMain
import Model.PP.SoundMain
import Model.PR.Main
set_option exponentiation.threshold 700
namespace E2E.AD.UB
open MM Skel Skel.Dist Classical
attribute [local irreducible] unifT Par.step

noncomputable def gstep (R : Par) : Step (Om × RunSt) RunIn RunOut := fun s x =>
  if BadAt (R, s.1, s.2) x then .zero else .pure ((R.step s.1 s.2 x).1, (s.1, (R.step s.1 s.2 x).2))
noncomputable def gsys (R : Par) : Sys RunIn RunOut := ⟨Om × RunSt, (unifT Om).map fun ω => (ω, .init), gstep R⟩
def dl (R : Par) : Rat := if R.kind = .reshare then 1 / 2 ^ 530 else 1 / 2 ^ 384

theorem out_congr {σ : Type} (d : Dist σ) {st st' : Step σ RunIn RunOut} (h : ∀ s q, Eqv (st s q) (st' s q)) {α : Type}
    (T : Prog RunIn RunOut α) : Eqv (T.out ⟨σ, d, st⟩) (T.out ⟨σ, d, st'⟩) := fun g => by
  unfold Prog.out
  rw [E_map, E_map, E_bind, E_bind]
  exact E_congr _ fun s => Prog.run_congr h T s _
theorem of_pe {R : Par} {bad : Om → RunSt → RunIn → Prop} (e : ∀ ω t x, BadAt (R, ω, t) x ↔ bad ω t x)
    (h : ∀ adv N, PrLe ((PE.mach R).Hits bad adv N) 1 (2 ^ 384)) : SysClose (1 / 2 ^ 384) (engAt R) (gsys R) := fun α T => by
  have a := (PE.mach R).guard_close bad (Nat.two_pow_pos 384) h α T
  have c : Eqv (T.out ((PE.mach R).guard bad).sys) (T.out (gsys R)) := out_congr _ (fun s q g => by
    unfold PE.PMach.stepD gstep
    rw [PE.Mach.guard_step]
    by_cases b : bad s.1 s.2 q
    · rw [if_pos b, if_pos ((e _ _ _).2 b)]
    · rw [if_neg b, if_neg fun z => b ((e _ _ _).1 z)]; rfl) T
  refine (a.congr (Eqv.refl _) c).mono (le_of_eq' ?_)
  rw [Rat.natCast_pow]; rfl

theorem static {R : Par} (h : R.Ok) : SysClose (dl R) (engAt R) (gsys R) := by
  unfold dl; split
  · rename_i k
    intro α T
    have a := (PR.mR R).close_guard (PR.badR R) (a := 1) (b := 2 ^ 530) (Nat.pow_pos (by decide)) (PR.sound h k) α T
    have c : Eqv (T.out ((PR.mR R).guard (PR.badR R))) (T.out (gsys R)) := out_congr _ (fun s q g => by
      unfold gstep BadAt
      simp only [if_pos k]; rfl) T
    refine (a.congr (Eqv.refl _) c).mono (le_of_eq' ?_)
    rw [Rat.natCast_pow]; rfl
  · rename_i k
    by_cases p : R.pk
    · exact of_pe (fun _ _ _ => by unfold BadAt; simp only [if_neg k, if_pos p]) (PP.sound h p)
    · haveI : PE.Plain R := .of_ok h p
      exact of_pe (fun _ _ _ => by unfold BadAt; simp only [if_neg k, if_neg p]) (PE.sound h k)

end E2E.AD.UB
