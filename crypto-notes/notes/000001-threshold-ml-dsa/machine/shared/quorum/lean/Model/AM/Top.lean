import Model.AM.SMain
import Model.AM.ZMain
set_option exponentiation.threshold 400
/-! Hop E for one run. -/
namespace E2E.AD
open MM Fields Skel Skel.Dist Classical
open E2E.PE (PMach)
attribute [local irreducible] Par.step unifT BadNow drawS drawZ

variable {α : Type} {g : α → Rat} {X : Explain}
def hide (R : Par) (i : Id) (a : EA) : EA := if far R i then .opened Om.zero else a
def toR (R : Par) : Skel.Prog NQ EA α → Skel.Prog RQ EA α
  | .ret x => .ret x
  | .coin d k => .coin d fun b => toR R (k b)
  | .ask (.init ..) _ => Prog.fail
  | .ask (.act x) k => .ask (.inl x) fun a => toR R (k a)
  | .ask (.corruption i) k => .ask (.inr i) fun a => toR R (k (hide R i a))
theorem hide_slice {R₀ R : Par} (e : R.kind = R₀.kind) (i ω) : hide R₀ i (.opened (slice R.C i ω)) = .opened (shows R i ω) := by
  have : far R i = far R₀ i := by simp only [far, e]
  rw [hide, shows, this, apply_ite EA.opened]
theorem real_le (hg : ∀ x, 0 ≤ g x) (nC N R₀ ω) (T : Skel.Prog NQ EA α) (R t) (kd : R.kind = R₀.kind) :
    (T.run (stH nC) (some (N, R, ω, t))).E (fun r => g r.1) ≤ ((toR R₀ T).run (realM R₀).stepD (ω, R, t)).E fun r => g r.1 := by
  induction T generalizing R t with
  | ret x => simp only [toR, Prog.run, E_pure]; exact Rat.le_refl
  | coin d k ih => simp only [toR, Prog.run, E_bind]; exact E_mono _ fun b => ih b R t kd
  | ask q k ih =>
    have z : stH nC (some (N, R, ω, t)) q = .zero → (Prog.run (stH nC) (.ask q k) (some (N, R, ω, t))).E (fun r => g r.1) ≤
        ((toR R₀ (.ask q k)).run (realM R₀).stepD (ω, R, t)).E fun r => g r.1 := fun e => by
      rw [Prog.run, e, E_bind, E_zero_dist]; exact E_nonneg _ fun _ => hg _
    cases q with
    | init R' N' => exact z (by simp [stH, stN])
    | act x =>
      by_cases b : BadNow (R, ω, t) x
      · exact z (if_pos ⟨_, _, _, rfl, rfl, b⟩)
      · have e : (realM R₀).stepD (ω, R, t) (.inl x) = .pure (.out (R.step ω t x).1, ω, R, (R.step ω t x).2) := by
          simp only [PMach.stepD, realM, if_neg b]
        rw [toR, Prog.run, Prog.run, e, stepH (by rintro ⟨_, _, _, a, c, d⟩; cases a; cases c; exact b d), stepN_act, E_bind, E_bind,
          E_pure, E_pure]
        exact ih _ _ _ kd
    | corruption i =>
      have s := (stepH (nC := nC) (s := some (N, R, ω, t)) (q := .corruption i) (by rintro ⟨_, _, _, _, c, _⟩; cases c)).trans (stepN_corruption ..)
      by_cases c : Can N R i
      · have e : (realM R₀).stepD (ω, R, t) (.inr i) = .pure (.opened (slice R.C i ω), ω, R.addC i, release R.C ω t i) := by
          simp only [PMach.stepD, realM, if_pos c.1]
        rw [toR, Prog.run, Prog.run, e, s, if_pos c, E_bind, E_bind, E_pure, E_pure]
        dsimp only
        rw [hide_slice kd]
        exact ih _ _ _ kd
      · exact z (s.trans (if_neg c))
theorem actS_par {s : SS} {x new r} (e : actS s x new = some r) : r.2.1 = s.1 := by
  simp only [actS] at e
  split at e
  · split at e <;> cases e; rfl
  · split at e <;> cases e; rfl
  · cases e; rfl
theorem actZ_par {s : ZS} {y u r} (e : actZ s y u = some r) : r.2.R = s.R := by
  unfold actZ at e; split at e
  · cases e
  split at e <;> dsimp only at e <;> split at e
  · rename_i H _ _ _ _ _ _
    generalize (if s.O.isSome then H else hidN s.R s.t u H) = H' at e
    split at e <;> cases e; rfl
  all_goals cases e <;> rfl
theorem corruptionZ_par (s : ZS) (i : Id) : (corruptionZ s i).2.R = s.R.addC i := by
  unfold corruptionZ; split
  · split <;> rfl
  · rfl
attribute [local irreducible] actS actZ corruptionS corruptionZ
theorem embS (hg : ∀ x, 0 ≤ g x) (R₀ : Par) (T : Skel.Prog NQ EA α) (s : SS) (kd : s.1.kind = R₀.kind) :
    ((toR R₀ T).run (stS X) s).E (fun r => g r.1) ≤ (T.run (stT X) (some (.inl s))).E fun r => g r.1 := by
  induction T generalizing s with
  | ret x => simp only [toR, Prog.run, E_pure]; exact Rat.le_refl
  | coin d k ih => simp only [toR, Prog.run, E_bind]; exact E_mono _ fun b => ih b s kd
  | ask q k ih =>
    cases q with
    | init R' N' => simp only [toR, Prog.fail, Prog.run, E_bind, E_zero_dist]; exact E_nonneg _ fun _ => E_nonneg _ fun _ => hg _
    | act x =>
      rw [toR, Prog.run, Prog.run, stS_act, stT]
      simp only [E_bind]
      refine E_mono _ fun y => ?_
      cases e : actS s x fun _ c0 a => fixS s.1 c0 a y.1 y.2 with
      | none => simp only [E_zero_dist]; exact Rat.le_refl
      | some r => simp only [E_pure]; exact ih _ _ (actS_par e ▸ kd)
    | corruption i =>
      rw [toR, Prog.run, Prog.run, stS_corruption, stT]
      split <;> simp only [E_bind, E_pure, E_zero_dist, hide_slice kd]
      · obtain ⟨v', t', e⟩ := corruption_shape (X := X) s.1 s.2.1 s.2.2.1 s.2.2.2 i
        exact ih _ _ (by rw [show (corruptionS X s i).2 = _ from e]; exact kd)
      · exact Rat.le_refl
theorem embZ (hg : ∀ x, 0 ≤ g x) (R₀ : Par) (T : Skel.Prog NQ EA α) (s : ZS) (kd : s.R.kind = R₀.kind) :
    ((toR R₀ T).run stZ s).E (fun r => g r.1) ≤ (T.run (stT X) (some (.inr s))).E fun r => g r.1 := by
  induction T generalizing s with
  | ret x => simp only [toR, Prog.run, E_pure]; exact Rat.le_refl
  | coin d k ih => simp only [toR, Prog.run, E_bind]; exact E_mono _ fun b => ih b s kd
  | ask q k ih =>
    cases q with
    | init R' N' => simp only [toR, Prog.fail, Prog.run, E_bind, E_zero_dist]; exact E_nonneg _ fun _ => E_nonneg _ fun _ => hg _
    | act x =>
      rw [toR, Prog.run, Prog.run, stZ_eq, stT]
      simp only [E_bind]
      refine E_mono _ fun u => ?_
      cases e : actZ s x u with
      | none => simp only [E_zero_dist]; exact Rat.le_refl
      | some r => simp only [E_pure]; exact ih _ _ (actZ_par e ▸ kd)
    | corruption i =>
      rw [toR, Prog.run, Prog.run, stZ_eq, stT]
      dsimp only
      split <;> simp only [E_bind, E_pure, E_zero_dist, hide_slice kd]
      · exact ih _ _ (by rw [corruptionZ_par]; exact kd)
      · exact Rat.le_refl
theorem hopE2 (nC : Nat) : SysDom 1 (engH nC) engS := by
  intro α T g hg
  have top : ∀ T : Skel.Prog NQ EA α, (T.run (stH nC) none).E (fun r => g r.1) ≤ (T.run (stT moves) none).E fun r => g r.1 := fun T => by
    induction T with
    | ret x => simp only [Prog.run, E_pure]; exact Rat.le_refl
    | coin d k ih => simp only [Prog.run, E_bind]; exact E_mono _ ih
    | ask q k _ =>
      have z : stN nC none q = .zero → (Prog.run (stH nC) (.ask q k) none).E (fun r => g r.1) ≤
          (Prog.run (stT moves) (.ask q k) none).E fun r => g r.1 := fun e => by
        rw [Prog.run, stepH (by rintro ⟨_, _, _, c, _⟩; cases c), e, E_bind, E_zero_dist]; exact E_nonneg _ fun _ => hg _
      cases q with
      | act x => exact z rfl
      | corruption i => exact z rfl
      | init R N =>
        by_cases ok : R.Ok ∧ Start nC N R
        case neg => exact z (if_neg ok)
        rw [Prog.run, Prog.run, stepH (by rintro ⟨_, _, _, c, _⟩; cases c), stepN_init, if_pos ok, E_bind, E_bind, E_map,
          show stT _ none (.init R N) = _ from if_pos ok.1, E_map]
        refine Rat.le_trans (E_mono _ fun ω => real_le hg nC N R ω _ R .init rfl) ?_
        by_cases k' : R.kind = .reshare
        · have a := hopE2Z ok.1 k' (toR R (k (.out .quiet))) hg
          simp only [Prog.out, PMach.sys, E_map, E_bind] at a
          simp only [if_pos k']
          exact Rat.le_trans a (E_mono _ fun w => embZ hg R _ _ rfl)
        · have a := hopE2KB R ok.1 k' α (toR R (k (.out .quiet))) g hg
          simp only [Prog.out, PMach.sys, E_map, E_bind, Rat.one_mul] at a
          simp only [if_neg k']
          exact Rat.le_trans a (Rat.le_trans (le_of_eq' (E_map (fun ω : Om => ((R, ω, RunSt.init, none) : SS)) (unifT Om) _))
            (E_mono _ fun w => embS hg R _ _ rfl))
  have := top T
  simp only [Prog.out, E_map, E_bind, Rat.one_mul]
  show (Dist.pure none).E (fun s => (T.run (stH nC) s).E fun r => g r.1) ≤ (Dist.pure none).E fun s => (T.run (stT _) s).E fun r => g r.1
  rw [E_pure, E_pure]; exact this
theorem hopEA (nC : Nat) : SysClose (((nC + 2 ^ 110 : Nat) : Rat) / 2 ^ 384) (engN nC) engS := fun α T => by
  have := PE.SysClose.trans' (hopE1 nC) (PE.SysDom.close (hopE2 nC)) α T
  rwa [Rat.add_zero] at this

end E2E.AD
