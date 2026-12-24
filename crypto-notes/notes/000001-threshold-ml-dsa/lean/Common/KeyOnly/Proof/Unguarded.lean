import Common.KeyOnly.Statement.Unguarded
import Common.KeyOnly.Proof.Join
/-! # The game with no test on the signer's attempts: proof -/
noncomputable section
namespace Common.KeyOnly
open Classical Function
open scoped ENNReal
variable {F : Signer} {C : Caps} {good : Key → Prop} {S α : Type} (g : Bytes → Out)
theorem step_same (pk : PK) (p : Prog (Ask S) Ask.Ans α)
    (h : Only C.Fit p) (l : List Bytes) :
    fixed (V := fun _ => Out) g (p.serve (answerAll C pk) l) = fixed (V := fun _ => Out) g (p.serve (answer C pk) l) := by
  induction p generalizing l with
  | ret a => rfl
  | draw p k ih => exact bind_congr_support p fun b hb => ih b (h b hb) l
  | ask y k ih =>
    have e : fixed (V := fun _ => Out) g (answerAll C pk y l) = fixed (V := fun _ => Out) g (answer C pk y l) := by
      rcases y with ct | ⟨msg, p⟩
      · rfl
      · rw [answerAll, answer]
        by_cases a : l.length < C.Q
        · rw [if_pos a, if_pos (h.1 _ a)]
          simp only [fixed_bind, fixed_sample]
          exact congrArg _ (funext fun mu => bind_congr_support p fun z hz => by
            rw [List.take_of_length_le ((h.1 _ a).2.1 z hz).2])
        · rw [if_neg a, if_neg fun b => a b.1]
    rw [Prog.serve, Prog.serve, ← bind_eq, ← bind_eq, fixed_bind, fixed_bind, e]
    exact congrArg _ (funext fun r => ih r.1 (h.2 r.1) r.2)
theorem run_same (fresh : Fresh F C good) {k : Key} (hk : good k) (A : Prog (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) α) (s) :
    fixed (V := fun _ => Out) g (A.serve (hostAll F C k) s) = fixed (V := fun _ => Out) g (A.serve (host F C k) s) := by
  induction A generalizing s with
  | ret a => rfl
  | draw p f ih => exact congrArg p.bind (funext fun b => ih b s)
  | ask x f ih =>
    rw [Prog.serve, Prog.serve, ← bind_eq, ← bind_eq, fixed_bind, fixed_bind]
    refine congrArg₂ _ ?_ (funext fun r => ih r.1 r.2)
    rcases x with x | c
    · rfl
    · rw [hostAll, host, fixed_map, fixed_map, step_same g _ _ (fresh k c s.1 hk)]
theorem off_good (μ : PMF Key) {f f' : Key → P Prop}
    (h : ∀ g k, good k → fixed (V := fun _ => Out) g (f k) = fixed (V := fun _ => Out) g (f' k)) :
    Pr (sample μ >>= f) ≤ Pr (sample μ >>= f') + (μ.toOuterMeasure {k | ¬ good k}).toReal := by
  have := Whole.lift (fun _ : Bytes => unif Out) (sample μ >>= f) (sample μ >>= f') (pure False) (pure False) 1
    (μ.toOuterMeasure {k | ¬ good k}) fun g => by
      simp only [fixed_false, add_zero, one_mul, fixed_bind, fixed_sample, bind_true, ← mean_ind]
      exact mean_le_add_bad _ (fun _ => PMF.coe_le_one ..) fun k _ hk => by rw [h g k (not_not.1 hk)]
  rw [one_mul, show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero] at this
  simp only [← Ladder.law_eq_lazy] at this
  exact toReal_le_add (law_top _) (ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one ..)) this
theorem forge_eq (χ : PMF Pair) (B : Public → P (Bytes × Sig)) : Pr (sample (ideal χ) >>= fun k => B k.pub >>= fun a =>
    accepts call 55 k.pub.pk a.1 a.2) = World.rom.nma true χ 55 B := by
  refine Eq.trans ?_ (Ladder.nma_eq (W := World.rom) true χ 55 B).symm
  rw [← Ladder.rom_pr]
  refine Ladder.Same.pr ?_ _
  refine Ladder.Same.trans (Ladder.Same.sample_bind _ _ _) (Ladder.Same.right _ fun a => ?_)
  exact Ladder.Same.trans (Ladder.Same.sample_bind _ _ _) (Ladder.Same.right _ fun s => Ladder.Same.sample_pure _ _)
theorem sparse_same (X : Sparing F) (pk : PK) (p : Prog (Ask X.Side) Ask.Ans α) (h : Only C.Fit p) (l) :
    fixed (V := fun _ => Out) g (p.serve (sparseG C X pk) l) = fixed (V := fun _ => Out) g (p.serve (sparse C X pk) l) := by
  induction p generalizing l with
  | ret a => rfl
  | draw p k ih => exact bind_congr_support p fun b hb => ih b (h b hb) l
  | ask y k ih =>
    have e : fixed (V := fun _ => Out) g (sparseG C X pk y l) = fixed (V := fun _ => Out) g (sparse C X pk y l) := by
      rcases y with ct | ⟨msg, p⟩
      · rfl
      · rw [sparseG, sparse]
        by_cases a : l.1.length < C.Q
        · rw [if_pos a, if_pos (h.1 _ a)]
          simp only [fixed_bind, fixed_sample]
          exact congrArg _ (funext fun mu => bind_congr_support p fun z hz => by
            rw [List.take_of_length_le ((h.1 _ a).2.1 z hz).2])
        · rw [if_neg a, if_neg fun b => a b.1]
    rw [Prog.serve, Prog.serve, ← bind_eq, ← bind_eq, fixed_bind, fixed_bind, e]
    exact congrArg _ (funext fun r => ih r.1 (h.2 r.1) r.2)
theorem sparseRun_same (X : Sparing F) {k : Public} (fit : ∀ x s, Only C.Fit (X.step k x s))
    (A : Prog (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) α) (s) :
    fixed (V := fun _ => Out) g (A.serve (sparseHostG C X k) s) = fixed (V := fun _ => Out) g (A.serve (sparseHost C X k) s) := by
  induction A generalizing s with
  | ret a => rfl
  | draw p f ih => exact congrArg p.bind (funext fun b => ih b s)
  | ask x f ih =>
    rw [Prog.serve, Prog.serve, ← bind_eq, ← bind_eq, fixed_bind, fixed_bind]
    refine congrArg₂ _ ?_ (funext fun r => ih r.1 r.2)
    rcases x with x | c
    · rfl
    · rw [sparseHostG, sparseHost, fixed_map, fixed_map, sparse_same g X _ _ (fit c s.1)]
theorem nma_unguard (X : Sparing F) (χ : PMF Pair) (fit : ∀ k x s, good k → Only C.Fit (X.step k.pub x s)) (A : Forger F) :
    World.rom.nma true χ 55 (toNmaG C X A) ≤
      World.rom.nma true χ 55 (toNmaStrict C X A) + ((ideal χ).toOuterMeasure {k | ¬ good k}).toReal := by
  rw [← forge_eq, ← forge_eq]
  exact off_good _ fun g k hk => by
    rw [fixed_bind, fixed_bind, toNmaG, toNmaStrict, fixed_map, fixed_map, sparseRun_same g X fun x s => fit k x s hk]
theorem unguarded : Unguarded := fun _ _ _ A fresh =>
  ⟨off_good _ fun g k hk => by rw [fixed_bind, fixed_bind, run_same g fresh hk],
    fun _ => off_good _ fun g k hk => by rw [fixed_bind, fixed_bind, run_same g fresh hk]⟩
end Common.KeyOnly
