import Model.Stmt
set_option exponentiation.threshold 400
namespace E2E.PG
open MM Fields Classical Skel Skel.Dist Skel.Prog
attribute [local irreducible] unifT

section Generic
variable {Q A Q' A' τ α B : Type}

theorem out_over (impl : τ → Q → Prog Q' A' (A × τ)) (t : τ) (S : Sys Q' A') (T : Prog Q A α) :
    Eqv (T.out (over impl t S)) (((T.via impl t).map Prod.fst).out S) := by
  intro g
  simp only [Prog.out, over, E_map, E_bind, E_run_map]
  exact E_congr _ fun s => (E_run_via impl S.step T t s fun r => g r.1).symm

theorem sysClose_over {δ : Rat} {S S' : Sys Q' A'} (h : SysClose δ S S') (impl : τ → Q → Prog Q' A' (A × τ)) (t : τ) :
    SysClose δ (over impl t S) (over impl t S') := fun _ T =>
  (h _ _).congr (out_over impl t S T).symm (out_over impl t S' T).symm

def mapA (e : A → B) : Prog Q B α → Prog Q A α
  | .ret x => .ret x
  | .ask q k => .ask q fun a => mapA e (k (e a))
  | .coin d k => .coin d fun b => mapA e (k b)

theorem out_ansR (S : Sys Q A) (T : Prog Q (Y ⊕ A) α) : Eqv (T.out (ansR S)) ((mapA Sum.inr T).out S) := by
  have : ∀ (T : Prog Q (Y ⊕ A) α) (s : S.σ) (g : α → Rat),
      (T.run (ansR S).step s).E (fun r => g r.1) = ((mapA Sum.inr T).run S.step s).E (fun r => g r.1) := by
    intro T
    induction T with
    | ret x => intro s g; simp [Prog.run, mapA]
    | ask q k ih => intro s g; simp only [Prog.run, mapA, ansR, E_bind, E_map]; exact E_congr _ fun r => ih _ _ g
    | coin d k ih => intro s g; simp only [Prog.run, mapA, E_bind]; exact E_congr _ fun b => ih b s g
  intro g
  simp only [Prog.out, E_map, E_bind]
  exact E_congr _ fun s => this T s g

theorem sysClose_ansR {δ : Rat} {S S' : Sys Q A} (h : SysClose δ S S') : SysClose δ (ansR S) (ansR S') := fun _ T =>
  (h _ _).congr (out_ansR S T).symm (out_ansR S' T).symm

theorem sysClose_refl (S : Sys Q A) : SysClose 0 S S := fun _ _ => Close.refl _
end Generic

def strip {α : Type} : Prog EngQ RunOut α → Prog RunIn RunOut α
  | .ret x => .ret x
  | .ask (.init _) _ => Prog.fail
  | .ask (.act x) k => .ask x fun a => strip (k a)
  | .coin d k => .coin d fun b => strip (k b)

theorem run_eng {α : Type} (R : Par) (T : Prog EngQ RunOut α) (ω : Om) (t : RunSt) (g : α → Rat) :
    (T.run eng.step (some (R, ω, t))).E (fun r => g r.1) = ((strip T).run (engAt R).step (ω, t)).E (fun r => g r.1) := by
  induction T generalizing t with
  | ret x => simp [Prog.run, strip]
  | ask q k ih =>
    cases q with
    | init R' => simp [Prog.run, strip, eng, Prog.fail]
    | act x => simp only [Prog.run, strip, E_bind]; simp only [eng, engAt, E_pure]; exact ih _ _
  | coin d k ih => simp only [Prog.run, strip, E_bind]; exact E_congr _ fun b => ih b t

theorem run_engKB {α : Type} (R : Par) (hk : R.kind ≠ .reshare) (T : Prog EngQ RunOut α) (ω : Om) (t : RunSt)
    (fx : Option Fix) (g : α → Rat) :
    (T.run engI.step (some (R, ω, t, fx))).E (fun r => g r.1)
      = ((strip T).run (engKB R).step (ω, t, fx)).E (fun r => g r.1) := by
  induction T generalizing t fx with
  | ret x => simp [Prog.run, strip]
  | ask q k ih =>
    cases q with
    | init R' => simp [Prog.run, strip, engI, Prog.fail]
    | act x =>
      simp only [Prog.run, strip, E_bind]; simp only [engI, engKB, if_neg hk, E_map]
      exact E_congr _ fun r => ih _ _ _
  | coin d k ih => simp only [Prog.run, strip, E_bind]; exact E_congr _ fun b => ih b t fx

theorem run_engR {α : Type} (R : Par) (hk : R.kind = .reshare) (T : Prog EngQ RunOut α) (ω : Om) (t : RunSt)
    (fx : Option Fix) (g : α → Rat) :
    (T.run engI.step (some (R, ω, t, fx))).E (fun r => g r.1)
      = ((strip T).run (engR R).step (ω, t)).E (fun r => g r.1) := by
  induction T generalizing t with
  | ret x => simp [Prog.run, strip]
  | ask q k ih =>
    cases q with
    | init R' => simp [Prog.run, strip, engI, Prog.fail]
    | act x =>
      simp only [Prog.run, strip, E_bind]; simp only [engI, engR, if_pos hk, E_map]
      exact E_congr _ fun r => ih _ _
  | coin d k ih => simp only [Prog.run, strip, E_bind]; exact E_congr _ fun b => ih b t

theorem eng_close {δ : Rat} (hδ : 0 ≤ δ)
    (hKB : ∀ R : Par, R.Ok → R.kind ≠ .reshare → SysClose δ (engAt R) (engKB R))
    (hR : ∀ R : Par, R.Ok → R.kind = .reshare → SysClose δ (engAt R) (engR R)) : SysClose δ eng engI := by
  intro α T g hg
  have key : (T.run eng.step none).E (fun r => g r.1) ≤ (T.run engI.step none).E (fun r => g r.1) + δ := by
    have nn : ∀ (T : Prog EngQ RunOut α) s, 0 ≤ (T.run engI.step s).E (fun r => g r.1) :=
      fun T s => E_nonneg _ fun r => (hg _).1
    induction T with
    | ret x => simp only [Prog.run, E_pure]; grind
    | coin d k ih =>
      simp only [Prog.run, E_bind]
      refine Rat.le_trans (E_mono d ih) ?_
      rw [E_add, E_const]
      have := Rat.mul_le_mul_of_nonneg_right d.mass_le_one hδ
      grind
    | ask q k _ =>
      cases q with
      | act x => simp only [Prog.run, E_bind]; simp only [eng, engI, E_zero_dist]; grind
      | init R =>
        by_cases ok : R.Ok
        · have e1 : ((Prog.ask (.init R) k).run eng.step none).E (fun r => g r.1)
              = ((strip (k .quiet)).out (engAt R)).E g := by
            simp only [Prog.run, E_bind, Prog.out, E_map]
            simp only [eng, engAt, if_pos ok, E_map]
            exact E_congr _ fun ω => run_eng R _ ω _ g
          by_cases hk : R.kind = .reshare
          · have e2 : ((Prog.ask (.init R) k).run engI.step none).E (fun r => g r.1)
                = ((strip (k .quiet)).out (engR R)).E g := by
              simp only [Prog.run, E_bind, Prog.out, E_map]
              simp only [engI, engR, if_pos ok, E_map]
              exact E_congr _ fun ω => run_engR R hk _ ω _ none g
            rw [e1, e2]; exact hR R ok hk _ _ g hg
          · have e2 : ((Prog.ask (.init R) k).run engI.step none).E (fun r => g r.1)
                = ((strip (k .quiet)).out (engKB R)).E g := by
              simp only [Prog.run, E_bind, Prog.out, E_map]
              simp only [engI, engKB, if_pos ok, E_map]
              exact E_congr _ fun ω => run_engKB R hk _ ω _ none g
            rw [e1, e2]; exact hKB R ok hk _ _ g hg
        · have := nn (Prog.ask (.init R) k) none
          have e1 : ((Prog.ask (.init R) k).run eng.step none).E (fun r => g r.1) = 0 := by
            simp only [Prog.run, E_bind]; simp only [eng, if_neg ok, E_zero_dist]
          grind
  simpa only [Prog.out, E_map, E_bind, eng, engI, E_pure] using key

theorem vault_close {δ : Rat} {S S' : Sys EngQ RunOut} (h : SysClose δ S S') (E : Env) (n : Nat) :
    SysClose (n * δ) (vaultSys E S n) (vaultSys E S' n) := by
  have := sysClose_over (SysClose.par (sysClose_refl (oracleH RunOut)) (sysClose_ansR (h.vec n))) (vault E) .init
  rw [Rat.zero_add] at this
  exact this

theorem play_close {δ : Rat} (hδ : 0 ≤ δ) {S S' : Sys EngQ RunOut} (h : SysClose δ S S') (U : Setup) (cap : Caps)
    (named : Bool) {α : Type} (A : Adv α) (fin : Env → α → World → Prog VQ VA Bool) :
    play U cap named A fin S ≤ play U cap named A fin S' + cap.run * δ := by
  unfold play
  refine Rat.le_trans (E_mono _ fun E => vault_close h E cap.run _ _ _ (test_ind id)) ?_
  rw [E_add, E_const]
  have := Rat.mul_le_mul_of_nonneg_right envLaw.mass_le_one (Rat.mul_nonneg (Rat.natCast_nonneg (a := cap.run)) hδ)
  unfold Dist.Pr
  grind

theorem inv_pow_nonneg (n : Nat) : (0 : Rat) ≤ 1 / 2 ^ n := div_nonneg' zero_le_one' (Rat.pow_nonneg (by decide))

theorem _root_.E2E.hopE : StmtE := fun hB hP hK hR U cap named _ A fin =>
  play_close (inv_pow_nonneg 384) (eng_close (inv_pow_nonneg 384)
    (fun R ok hk => by
      cases h : R.kind with
      | batch => exact if p : R.pk then hP R ok p else hB R ok h p
      | keygen => exact hK R ok h
      | reshare => exact absurd h hk) hR) U cap named A fin

end E2E.PG
