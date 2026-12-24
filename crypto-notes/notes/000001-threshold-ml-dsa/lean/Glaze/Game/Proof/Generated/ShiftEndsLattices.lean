import Glaze.Game.Proof.Generated.ShiftCore
import Glaze.Game.Proof.Continuous
import Glaze.Game.Proof.Sessions.Filled
import JointTest.Proof.Ends
/-! # Under a shifted key, forgery beside the simulator ends at lattice problems -/
noncomputable section
namespace Glaze.Game.Generated.Ending
open Common hiding Vec
open Common.KeyOnly Function Classical JointTest Glaze.Game.Sess Phases NormalForm
variable {T : JointTest.Test} {α β K : Type}

/-- The forgery is valid under the key that the forger names. -/
def judge (r : Option Public × Bytes × Sig) : P Prop := r.1.elim (pure False) fun k => accepts call 55 k.pk r.2.1 r.2.2
theorem pr_below {p p' : P Prop} (e : p.Below p') : Pr p ≤ Pr p' := by
  rw [← World.rom_pr, ← World.rom_pr]; exact e.pr _
/-- The key is read once, so a uniform vector hides what the shift adds to it. -/
theorem phase_uniform (a : Rho × Mat) (f : Pair → Common.Vec 6 Fq) (idle : P β) (go : Common.Vec 6 Fq → Pair → After T α → P β)
    (A : OnLate T α) : (sample (Common.unif _) >>= fun t => phase call (fun w => (a, t + f w)) idle (fun w => go (t + f w) w) A).Same
      (sample (Common.unif _) >>= fun t => phase call (fun _ => (a, t)) idle (go t) A) := by
  induction A with
  | ret _ => exact .refl _
  | draw p k ih => exact (Prog.Same.sample_swap _ p _).trans ((Prog.Same.right _ ih).trans (Prog.Same.sample_swap _ p _).symm)
  | ask x k ih =>
    rcases x with x | c | w
    · exact (Prog.Same.sample_comm _ (call x) _).trans ((Prog.Same.right _ ih).trans (Prog.Same.sample_comm _ (call x) _).symm)
    · exact ih _
    · exact Prog.Same.sample_unif_equiv (Equiv.addRight (f w)) fun t => go t w ((k (some (a, t))).via drop)
variable {move' : T.Open → Pair → T.Open} {N : JointTest.Test.Counts} {A : Mover T (Bytes × Sig)}
/-- The forger names no key but the one that it was given. -/
theorem names (o a t) : Runs (fun _ => True) (fun r => ∀ k ∈ r.1, k = (a, t)) (forgerLate T move' N A o a fun _ => t) := by
  refine Runs.map ((Runs.serve (J := fun s => ∀ y ∈ s.1, y.1 = (a, t)) (fun x s _ h => ?_) (Runs.all _) (by simp)).mono
    (fun _ => id) fun r h k hk => ?_)
  · obtain ⟨y, s⟩ := s
    rcases x with x | c | w
    · exact Runs.map ((Runs.all _).mono (fun _ => id) fun _ _ => h)
    · cases y
      · exact h
      · exact Runs.map ((Runs.all _).mono (fun _ => id) fun _ _ => h)
    · cases y
      · rintro _ ⟨⟩; rfl
      · exact h
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hk
    exact h.2 y hy
variable {B : T.Open → Rho × Mat → (Pair → Common.Vec 6 Fq) → P (Option Public × Bytes × Sig)}
  (same : ∀ o a key, (B o a key).Same (forgerLate T move' N A o a key))
include same
theorem uniform_below (o a) (f : Pair → Common.Vec 6 Fq) : (sample (Common.unif _) >>= fun t => B o a (fun w => t + f w) >>= judge).Below
    (sample (Common.unif _) >>= accepting (fun o k => (·.2) <$> B o k.1 fun _ => k.2) o a) := by
  have e : (sample (Common.unif _) >>= fun t => forgerLate T move' N A o a (fun w => t + f w) >>= judge).Same
      (sample (Common.unif _) >>= fun t => forgerLate T move' N A o a (fun _ => t) >>= judge) := by
    unfold judge
    simp only [sim_phase]
    exact phase_uniform a f _ (fun t w B => T.forger N (fun _ => B) (move' o w) (a, t) >>= fun r =>
      accepts call 55 (Public.pk (a, t)) r.1 r.2) _
  refine (Prog.Below.of_same ((Prog.Same.right _ fun t => (same o a _).left _).trans e)).trans (Prog.Below.right _ fun t => ?_)
  refine .trans (below_runs (names o a t) fun r h => ?_) (.of_same (p := forgerLate T move' N A o a (fun _ => t) >>= fun r =>
    accepts call 55 (.of a t) r.2.1 r.2.2) ?_)
  · obtain ⟨_ | k, r⟩ := r
    · exact below_never (Runs.pure not_false)
    · rw [h k rfl]; exact .refl _
  · exact ((same o a _).symm.left _).trans (.of_eq (bind_map_left (fun r : Option Public × Bytes × Sig => r.2) (B o a fun _ => t)
      fun r => accepts call 55 (.of a t) r.1 r.2).symm)
/-- On a uniform vector, a forgery solves SelfTargetMSIS. -/
theorem ideal_le (δ : PMF K) (f : K → PMF (T.Open × Pair)) : Pr (do
      let a ← sample (Common.unif (Rho × Mat)); let r ← sample δ; let b ← sample (Common.unif _); let o ← sample (f r)
      B o.1 a (fun w => b + image a.2 (o.2 - w)) >>= judge) ≤
    World.rom.stmsis65 (solving (δ.bind fun r => (f r).map (·.1)) fun o k => (·.2) <$> B o k.1 fun _ => k.2) := by
  have h := (Proof.ends _ fun o k => (·.2) <$> B o k.1 fun _ => k.2).1 (δ.bind f)
  rw [PMF.map_bind, decides] at h
  have cut {x y z : ℝ} (h : x ≤ x - y + z) : y ≤ z := by linarith
  refine le_trans (pr_below (.right _ fun a => .trans ?_ (.of_same (Prog.Same.sample_bind _ _ _).symm))) (cut h)
  exact .right _ fun r => .trans (.of_same (Prog.Same.sample_swap _ _ _)) (.right _ fun o => uniform_below same o.1 a _)
omit same in
theorem late_le {δ δ' : PMF (K × Pair)} {F : ℝ} (hF : 0 ≤ F) (h : RatioLe (.ofReal F) δ δ') (B) :
    keyOnlyLate δ B ≤ F * keyOnlyLate δ' B :=
  (RatioLe.bind_right _ fun _ _ => h.bind_left _).apply_toReal_le hF True
omit same in
theorem late_mapped {K' : Type} (δ : PMF (K' × Pair)) (f : K' → PMF (K × Pair)) (B) :
    keyOnlyLate (δ.bind fun x => (f x.1).map fun o => (o.1, x.2 + o.2)) B = Pr (do
      let a ← sample (Common.unif (Rho × Mat)); let x ← sample δ; let o ← sample (f x.1)
      B o.1 a (fun w => image a.2 x.2 + image a.2 (o.2 - w)) >>= judge) := by
  refine Proof.pr_same (.right _ fun a => (Prog.Same.sample_bind _ _ _).trans (.right _ fun x => (Prog.Same.sample_map _ _ _).trans (.of_eq ?_)))
  simp only [add_sub_assoc, image_add]; rfl
omit same in
theorem ends : EndsLate := by
  intro Γ U Z N A B row lt same
  refine (late_le (by positivity) (covers U row lt) B).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have i := ideal_le (T := Γ.test U Z) same (onGrid (Γ.ρ.grid.1, Γ.ρ.grid.2)) fun x => toOpen U x.1
  rw [mappedDeal, late_mapped, gridMlwe, decides]
  exact le_add_of_sub_left_le (le_of_eq_of_le (sub_sub_cancel ..) i)
omit same in
theorem endsContinuous {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {A : Mover (Γ.test U Z) (Bytes × Sig)} {B : Forger Γ} (row : Γ.ρ ∈ rows) (lt : Γ.ρ.T < Γ.ρ.N)
    (same : ∀ o a key, (B o a key).Same (forgerLate (Γ.test U Z) shift N A o a key)) :
    keyOnlyLate (shownDeal U) B ≤ latticesContinuous U B := by
  refine (ends Γ U Z N A B row lt same).trans (mul_le_mul_of_nonneg_left (grid_link _ _ _ (grid_wide row lt).1 (grid_wide row lt).2 ?_) (by positivity))
  exact ideal_le (T := Γ.test U Z) same (onGrid (Γ.ρ.grid.1, Γ.ρ.grid.2)) fun x => toOpen U x.1

end Glaze.Game.Generated.Ending
